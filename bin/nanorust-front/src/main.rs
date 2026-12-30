mod bench;
mod graph;
mod nrx;
mod patch;
mod rlib;
mod sysroot;

use nanorust_front::macros::MacroEnv;
use nanorust_front::program::{
    ColdConfig, ColdProgram, LazyConfig, WorkspaceDep, build, build_crate_with_deps_timed_cached_lazy, expand_file_with_library, parse_file,
};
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
        eprintln!(
            "usage: nanorust-front dump FILE | check FILE [--strict] [-v] | run FILE ENTRY | ir FILE | compile-crate ROOT.rs [--crate NAME] [--deps DIR|NRX]... [--edition 2021|2024] [--emit-ir OUT.ir] [--emit-obj OUT.o] [--emit-rlib OUT.rlib] [--emit-nrx OUT.nrx] [--lazy] [--lazy-root NAME]... [--whole-workspace] [--strict] [-v] | compile-workspace [DIR...] [--jobs N] [--emit-dir DIR] [--emit-obj] [--emit-rlib] [--emit-nrx] [--strict] [-v] | compile-graph [WORKSPACE_DIR|Cargo.toml] [--strict] [--jobs N] [--emit-dir DIR] [--emit-obj] [--deps DIR|NRX]... [-p NAME]... [--bin NAME] [--lazy] [--lazy-root NAME]... [--plan] [-v] | parse-bench [PATH...] [--jobs N] [--rounds R] [--edition auto|2021|2024] [--strict]"
        );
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
            let mut panic_symbols = std::collections::BTreeMap::new();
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
            let mut only = std::collections::BTreeSet::new();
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
            let only: Option<std::collections::BTreeSet<String>> = std::env::var("NANORUST_FRONT_ONLY")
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
                let strict = strict_from_env() || args.iter().any(|arg| arg == "--strict");
                let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
                let mut strict_failures: Vec<String> = Vec::new();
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
                            if verbose || strict {
                                let file = program.items.def_file[&outcome.def];
                                let src = program.items.files[file as usize].src();
                                let node = error.node();
                                let place = if node != u32::MAX && (node as usize) < src.ast.kind.len() {
                                    let (line, col) = src.line_col(src.lo(node));
                                    format!("{}:{line}:{col}", program.items.files[file as usize].path)
                                } else {
                                    String::new()
                                };
                                let detail = format!("{} {place}: {:?}", program.world.path(outcome.def), error);
                                if verbose {
                                    println!("  {detail}");
                                }
                                if strict {
                                    strict_failures.push(detail);
                                }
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
                if strict && !strict_failures.is_empty() {
                    strict_failures.sort();
                    panic!(
                        "nanorust-front check --strict: {} refused bodies:\n{}",
                        strict_failures.len(),
                        strict_failures.join("\n")
                    );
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
        "compile-crate" => cmd_compile_crate(&args[2..]),
        "compile-workspace" => bench::cmd_compile_workspace(&args[2..]),
        "compile-graph" => graph::run_compile_graph(&args[2..]),
        "parse-bench" => bench::cmd_parse_bench(&args[2..]),
        "export-sysroot" => cmd_export_sysroot(&args[2..]),
        _ => ExitCode::from(2),
    }
}

pub(crate) fn strict_from_env() -> bool {
    std::env::var("NANORUST_FRONT_STRICT").is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
}

pub(crate) fn format_strict_cold_diag(crate_name: &str, built: &ColdProgram) -> String {
    let label = if crate_name.is_empty() { "crate" } else { crate_name };
    let loc_of = |def_opt: Option<u32>, node: u32| -> String {
        let file_opt = def_opt.and_then(|d| built.items.def_file.get(&d).copied());
        let Some(file) = file_opt else {
            return String::new();
        };
        let sf = &built.items.files[file as usize];
        let src = sf.src();
        if node != u32::MAX && (node as usize) < src.ast.kind.len() {
            let (line, col) = src.line_col(src.lo(node));
            let lo = src.tokens.start[src.lo(node) as usize] as usize;
            let hi = src.tokens.end[(src.hi(node).saturating_sub(1)) as usize] as usize;
            let snippet: String = sf.source.get(lo..hi).unwrap_or("").chars().take(80).collect();
            let snippet = snippet.replace('\n', " ");
            format!(" ({}:{line}:{col} `{snippet}`)", sf.path)
        } else {
            format!(" ({})", sf.path)
        }
    };
    let mut lines: Vec<String> = Vec::new();
    let mut sig_lines: Vec<String> = built
        .items
        .signature_errors
        .iter()
        .map(|(def, err)| format!("  sig_err {}{}: {err:?}", built.world.path(*def), loc_of(Some(*def), err.node())))
        .collect();
    sig_lines.sort();
    lines.extend(sig_lines);
    let mut path_to_def: std::collections::HashMap<String, u32> = std::collections::HashMap::new();
    for &d in built.items.def_file.keys() {
        path_to_def.insert(built.world.path(d), d);
    }
    let mut refused_lines: Vec<String> = built
        .refused
        .iter()
        .map(|(path, err)| {
            let d = path_to_def.get(path).copied();
            format!("  refused {path}{}: {err:?}", loc_of(d, err.node()))
        })
        .collect();
    refused_lines.sort();
    lines.extend(refused_lines);
    format!(
        "crate={label} sig_err={} refused={} bodies={} checked={} lowered={}\n{}",
        built.signature_errors,
        built.refused.len(),
        built.bodies,
        built.checked,
        built.lowered,
        lines.join("\n")
    )
}

pub(crate) fn enforce_strict_cold(crate_name: &str, built: &ColdProgram) {
    if built.signature_errors > 0 || !built.refused.is_empty() {
        panic!(
            "nanorust-front --strict refused compilation:\n{}",
            format_strict_cold_diag(crate_name, built)
        );
    }
}

pub(crate) fn default_host_cfg() -> Vec<(String, Option<String>)> {
    vec![
        ("unix".to_string(), None),
        ("debug_assertions".to_string(), None),
        ("overflow_checks".to_string(), None),
        ("target_os".to_string(), Some(std::env::consts::OS.to_string())),
        ("target_family".to_string(), Some(std::env::consts::FAMILY.to_string())),
        ("target_arch".to_string(), Some(std::env::consts::ARCH.to_string())),
        ("target_env".to_string(), Some("gnu".to_string())),
        ("target_endian".to_string(), Some("little".to_string())),
        ("target_pointer_width".to_string(), Some("64".to_string())),
    ]
}

pub(crate) fn load_cold_deps(paths: &[std::path::PathBuf], skip_crate: &str) -> Vec<&'static [u8]> {
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    for path in paths {
        if path.is_dir() {
            if let Ok(entries) = std::fs::read_dir(path) {
                for entry in entries.flatten() {
                    let p = entry.path();
                    if p.extension().and_then(|e| e.to_str()) == Some("nrx") {
                        files.push(p);
                    }
                }
            }
        } else if path.is_file() {
            files.push(path.clone());
        }
    }
    files.sort();
    let mut seen_crates: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut out = Vec::new();
    for p in files {
        let Some(leaked) = nanorust_front::import::map_file(&p) else {
            continue;
        };
        let Ok(rec) = nanorust_export::Record::parse(leaked) else {
            continue;
        };
        let krate = rec.krate().to_string();
        if !skip_crate.is_empty() && krate == skip_crate {
            continue;
        }
        if !seen_crates.insert(krate) {
            continue;
        }
        out.push(leaked);
    }
    out
}

fn cmd_export_sysroot(args: &[String]) -> ExitCode {
    let mut explicit_sysroot: Option<std::path::PathBuf> = None;
    let mut out_dir: Option<std::path::PathBuf> = None;
    let mut verbose = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--sysroot" if i + 1 < args.len() => {
                explicit_sysroot = Some(std::path::PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--out" if i + 1 < args.len() => {
                out_dir = Some(std::path::PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "-v" | "--verbose" => {
                verbose = true;
                i += 1;
            }
            _ => {
                eprintln!("unknown option: {}", args[i]);
                return ExitCode::from(2);
            }
        }
    }
    let Some(lib_dir) = sysroot::find_sysroot_lib_dir(explicit_sysroot.as_deref()) else {
        eprintln!("export-sysroot: cannot locate Rust sysroot lib directory");
        return ExitCode::from(1);
    };
    let out = out_dir.unwrap_or_else(|| {
        let base = std::env::var("NANORUST_HOME")
            .ok()
            .filter(|v| !v.is_empty())
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| std::path::PathBuf::from(std::env::var("HOME").unwrap_or_else(|_| ".".to_string())).join(".nanorust"));
        base.join("sysroot-export").join(format!("native-v{}", nanorust_export::VERSION))
    });
    match sysroot::export_sysroot_to_dir(&lib_dir, &out, verbose) {
        Ok(()) => {
            println!("sysroot-export-ok {}", out.display());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("export-sysroot failed: {e}");
            ExitCode::from(1)
        }
    }
}

fn nrx_path_has_current_schema(path: &std::path::Path) -> bool {
    use std::io::Read;
    let Ok(mut file) = std::fs::File::open(path) else {
        return false;
    };
    let mut header = [0u8; 12];
    file.read_exact(&mut header).is_ok() && nanorust_export::schema_header_ok(&header)
}

fn nrx_dir_has_core_std(p: &std::path::Path) -> bool {
    let Ok(entries) = std::fs::read_dir(p) else {
        return false;
    };
    let mut has_core = false;
    let mut has_std = false;
    for f in entries.flatten() {
        if let Some(n) = f.file_name().to_str()
            && n.ends_with(".nrx")
        {
            if !nrx_path_has_current_schema(&f.path()) {
                return false;
            }
            if n.starts_with("core") {
                has_core = true;
            }
            if n.starts_with("std") {
                has_std = true;
            }
        }
    }
    has_core && has_std
}

fn sysroot_std_rlib_hash(lib_dir: &std::path::Path) -> Option<String> {
    let entries = std::fs::read_dir(lib_dir).ok()?;
    let mut matches: Vec<String> = entries
        .flatten()
        .filter_map(|e| e.file_name().into_string().ok())
        .filter(|n| n.starts_with("libstd-") && n.ends_with(".rlib"))
        .map(|n| n["libstd-".len()..n.len() - ".rlib".len()].to_string())
        .collect();
    matches.sort();
    matches.into_iter().next()
}

pub(crate) fn discover_sysroot_export() -> Option<std::path::PathBuf> {
    let has_core_std = nrx_dir_has_core_std;
    let preferred_hash = sysroot::find_sysroot_lib_dir(None).as_deref().and_then(sysroot_std_rlib_hash);
    for var in ["NANORUST_SYSROOT_EXPORT", "NANORUST_SYSROOT_NRX"] {
        if let Ok(env_dir) = std::env::var(var) {
            let p = std::path::PathBuf::from(env_dir);
            if has_core_std(&p) {
                return Some(p);
            }
        }
    }
    let mut bases: Vec<std::path::PathBuf> = Vec::new();
    let custom_home = std::env::var("NANORUST_HOME").is_ok_and(|v| !v.is_empty());
    if let Ok(nh) = std::env::var("NANORUST_HOME")
        && !nh.is_empty()
    {
        bases.push(std::path::PathBuf::from(nh).join("sysroot-export"));
    }
    if !custom_home && let Ok(home) = std::env::var("HOME") {
        let b = std::path::PathBuf::from(home).join(".nanorust").join("sysroot-export");
        if !bases.contains(&b) {
            bases.push(b);
        }
    }
    for base in &bases {
        if let Ok(entries) = std::fs::read_dir(base) {
            let mut dirs: Vec<std::path::PathBuf> = entries.flatten().map(|e| e.path()).filter(|p| has_core_std(p)).collect();
            dirs.sort();
            if let Some(hash) = &preferred_hash
                && let Some(found) = dirs.iter().find(|d| d.join(format!("std-{hash}.nrx")).is_file())
            {
                return Some(found.clone());
            }
            if let Some(found) = dirs.pop() {
                return Some(found);
            }
        }
    }
    let lib_dir = sysroot::find_sysroot_lib_dir(None)?;
    let target_base = bases.into_iter().next()?;
    let target_dir = match &preferred_hash {
        Some(hash) => target_base.join(format!("native-{hash}-v{}", nanorust_export::VERSION)),
        None => target_base.join(format!("native-v{}", nanorust_export::VERSION)),
    };
    if sysroot::export_sysroot_to_dir(&lib_dir, &target_dir, false).is_ok() && has_core_std(&target_dir) {
        return Some(target_dir);
    }
    None
}

fn discover_workspace_dep_paths(start_dir: &std::path::Path) -> BTreeMap<String, std::path::PathBuf> {
    let mut cur = Some(start_dir);
    while let Some(dir) = cur {
        let manifest = dir.join("Cargo.toml");
        if let Ok(text) = std::fs::read_to_string(&manifest)
            && text.contains("[workspace]")
        {
            return graph::parse_workspace_dep_paths(&text, dir);
        }
        cur = dir.parent();
    }
    BTreeMap::new()
}

fn parse_manifest_dep_paths(
    manifest_dir: &std::path::Path,
    ws_dep_paths: &BTreeMap<String, std::path::PathBuf>,
) -> (Option<String>, Vec<std::path::PathBuf>) {
    let manifest = manifest_dir.join("Cargo.toml");
    let Ok(text) = std::fs::read_to_string(&manifest) else {
        return (None, Vec::new());
    };
    graph::parse_member_crate_and_dep_paths(&text, manifest_dir, ws_dep_paths)
}

pub(crate) fn discover_workspace_deps(root_path: &std::path::Path) -> Vec<(String, std::path::PathBuf)> {
    let mut cur = root_path.parent();
    let mut manifest_dir = None;
    while let Some(dir) = cur {
        if dir.join("Cargo.toml").is_file() {
            manifest_dir = std::fs::canonicalize(dir).ok();
            break;
        }
        cur = dir.parent();
    }
    let Some(start_dir) = manifest_dir else {
        return Vec::new();
    };
    let ws_dep_paths = discover_workspace_dep_paths(&start_dir);
    let mut visited: std::collections::HashSet<std::path::PathBuf> = std::collections::HashSet::new();
    let mut order: Vec<(String, std::path::PathBuf)> = Vec::new();
    visited.insert(start_dir.clone());
    fn visit(
        dir: &std::path::Path,
        ws_dep_paths: &BTreeMap<String, std::path::PathBuf>,
        visited: &mut std::collections::HashSet<std::path::PathBuf>,
        order: &mut Vec<(String, std::path::PathBuf)>,
        include_self: bool,
    ) {
        let (name, deps) = parse_manifest_dep_paths(dir, ws_dep_paths);
        for dep in deps {
            if visited.insert(dep.clone()) {
                visit(&dep, ws_dep_paths, visited, order, true);
            }
        }
        if include_self && let Some(crate_name) = name {
            let lib_rs = dir.join("src").join("lib.rs");
            if lib_rs.is_file() {
                order.push((crate_name, lib_rs));
            }
        }
    }
    let root_canon = std::fs::canonicalize(root_path).ok();
    let lib_canon = std::fs::canonicalize(start_dir.join("src").join("lib.rs")).ok();
    let include_self = lib_canon.is_some() && root_canon != lib_canon;
    visit(&start_dir, &ws_dep_paths, &mut visited, &mut order, include_self);
    order
}

pub(crate) fn discover_cargo_env(root_path: &std::path::Path) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    let mut cur = root_path.parent();
    while let Some(dir) = cur {
        let manifest = dir.join("Cargo.toml");
        if let Ok(text) = std::fs::read_to_string(&manifest) {
            let mut in_pkg = false;
            for line in text.lines() {
                let trimmed = line.trim();
                if trimmed.starts_with('[') {
                    in_pkg = trimmed == "[package]";
                    continue;
                }
                if !in_pkg {
                    continue;
                }
                if let Some((k, v)) = trimmed.split_once('=') {
                    let key = k.trim();
                    let val = v.trim().trim_matches('"');
                    match key {
                        "name" => {
                            env.insert("CARGO_PKG_NAME".to_string(), val.to_string());
                        }
                        "version" => {
                            env.insert("CARGO_PKG_VERSION".to_string(), val.to_string());
                        }
                        "description" => {
                            env.insert("CARGO_PKG_DESCRIPTION".to_string(), val.to_string());
                        }
                        "authors" => {
                            env.insert("CARGO_PKG_AUTHORS".to_string(), val.to_string());
                        }
                        _ => {}
                    }
                }
            }
            if let Some(dir_str) = dir.to_str() {
                env.insert("CARGO_MANIFEST_DIR".to_string(), dir_str.to_string());
            }
            break;
        }
        cur = dir.parent();
    }
    env
}

fn cmd_compile_crate(args: &[String]) -> ExitCode {
    let owned_args = args.to_vec();
    std::thread::Builder::new()
        .name("compile-crate".to_string())
        .stack_size(nanorust_front::pool::WORKER_STACK_BYTES_MAX)
        .spawn(move || cmd_compile_crate_inner(&owned_args))
        .expect("spawn compile-crate thread")
        .join()
        .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
}

fn cmd_compile_crate_inner(args: &[String]) -> ExitCode {
    if args.is_empty() {
        eprintln!(
            "usage: nanorust-front compile-crate ROOT.rs [--crate NAME] [--deps DIR|NRX]... [--extern [NAME=]NRX]... [--no-sysroot] [--edition 2021|2024] [--emit-ir OUT.ir] [--emit-obj OUT.o] [--emit-rlib OUT.rlib] [--emit-nrx OUT.nrx] [--lazy] [--lazy-root NAME]... [--whole-workspace] [--strict] [-v]"
        );
        return ExitCode::from(2);
    }
    let root_path = std::path::PathBuf::from(&args[0]);
    let mut crate_name = String::new();
    let mut dep_paths: Vec<std::path::PathBuf> = Vec::new();
    let mut emit_ir: Option<std::path::PathBuf> = None;
    let mut emit_obj: Option<std::path::PathBuf> = None;
    let mut emit_rlib: Option<std::path::PathBuf> = None;
    let mut emit_nrx: Option<std::path::PathBuf> = None;
    let mut verdict_cache_path: Option<std::path::PathBuf> = std::env::var_os("NANORUST_VERDICT_CACHE")
        .filter(|v| !v.is_empty())
        .map(std::path::PathBuf::from);
    let mut use_sysroot = true;
    let mut edition = Edition::E2024;
    let mut strict = strict_from_env();
    let mut lazy = ColdConfig::lazy_bin();
    let mut whole_workspace = false;
    let mut lazy_roots: Vec<String> = Vec::new();
    let mut verbose = false;
    let mut env_vars = discover_cargo_env(&root_path);
    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--crate" if i + 1 < args.len() => {
                crate_name = args[i + 1].clone();
                i += 2;
            }
            "--env" if i + 1 < args.len() => {
                if let Some((k, v)) = args[i + 1].split_once('=') {
                    env_vars.insert(k.to_string(), v.to_string());
                }
                i += 2;
            }
            "--deps" if i + 1 < args.len() => {
                dep_paths.push(std::path::PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--extern" if i + 1 < args.len() => {
                let spec = &args[i + 1];
                let path = match spec.split_once('=') {
                    Some((_, p)) => p,
                    None => spec.as_str(),
                };
                dep_paths.push(std::path::PathBuf::from(path));
                i += 2;
            }
            "--no-sysroot" => {
                use_sysroot = false;
                i += 1;
            }
            "--emit-ir" if i + 1 < args.len() => {
                emit_ir = Some(std::path::PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-obj" if i + 1 < args.len() => {
                emit_obj = Some(std::path::PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-rlib" if i + 1 < args.len() => {
                emit_rlib = Some(std::path::PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-nrx" if i + 1 < args.len() => {
                emit_nrx = Some(std::path::PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--verdict-cache" if i + 1 < args.len() => {
                verdict_cache_path = Some(std::path::PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--edition" if i + 1 < args.len() => {
                edition = match args[i + 1].as_str() {
                    "2015" => Edition::E2015,
                    "2018" => Edition::E2018,
                    "2021" => Edition::E2021,
                    _ => Edition::E2024,
                };
                i += 2;
            }
            "--lazy" => {
                lazy = true;
                i += 1;
            }
            "--lazy-root" if i + 1 < args.len() => {
                lazy = true;
                lazy_roots.push(args[i + 1].clone());
                i += 2;
            }
            "--whole-workspace" => {
                whole_workspace = true;
                i += 1;
            }
            "--strict" => {
                strict = true;
                i += 1;
            }
            "-v" | "--verbose" => {
                verbose = true;
                i += 1;
            }
            _ => {
                eprintln!("unknown option: {}", args[i]);
                return ExitCode::from(2);
            }
        }
    }
    let start = Instant::now();
    if use_sysroot && let Some(sysroot_dir) = discover_sysroot_export() {
        dep_paths.push(sysroot_dir);
    }
    let deps = load_cold_deps(&dep_paths, &crate_name);
    let deps_count = deps.len();
    let load_ms = start.elapsed().as_secs_f64() * 1000.0;
    let cfg = default_host_cfg();
    let source = match std::fs::read_to_string(&root_path) {
        Ok(s) => s,
        Err(e) => {
            if strict {
                panic!("nanorust-front compile-crate --strict: failed to read {}: {e}", root_path.display());
            }
            eprintln!("{}: {e}", root_path.display());
            return ExitCode::from(1);
        }
    };
    let root_str = root_path.to_string_lossy().into_owned();
    let disk_read = |p: &str| std::fs::read(p).ok();
    let menv = MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    let ws_specs = discover_workspace_deps(&root_path);
    let root_canon = std::fs::canonicalize(&root_path).ok();
    let root_dir_canon = root_path.parent().and_then(|d| std::fs::canonicalize(d).ok());
    let shares_dir_with_ws_dep = root_dir_canon.as_ref().is_some_and(|rd| {
        ws_specs
            .iter()
            .any(|(_, dr)| dr.parent().and_then(|d| std::fs::canonicalize(d).ok()).as_ref() == Some(rd))
    });
    let mut raw_sources: Vec<(std::path::PathBuf, String)> = Vec::new();
    if !shares_dir_with_ws_dep && let Some(root_dir) = root_path.parent() {
        let mut stack = vec![root_dir.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else { continue };
            let mut paths: Vec<std::path::PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
            paths.sort();
            for p in paths {
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().and_then(|e| e.to_str()) == Some("rs")
                    && let Ok(text) = std::fs::read_to_string(&p)
                {
                    if text.contains("macro_rules!") {
                        let rel = p.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                        let module = nanorust_syntax::expand::module_of(rel);
                        macro_lib.add_crate_source_edition("crate", &module, &text, edition);
                    }
                    if p != root_path {
                        raw_sources.push((p, text));
                    }
                }
            }
        }
    } else if source.contains("macro_rules!") {
        macro_lib.add_crate_source_edition("crate", "", &source, edition);
    }
    struct RawWsDep {
        name: String,
        root_path: std::path::PathBuf,
        root_src: String,
        files: Vec<(std::path::PathBuf, String)>,
        lib: nanorust_syntax::expand::Library,
    }
    let mut ws_raw: Vec<RawWsDep> = Vec::with_capacity(ws_specs.len());
    let mut exported_macros: Vec<(String, String, String)> = Vec::new();
    for (dep_name, dep_root) in ws_specs {
        let Ok(dep_root_src) = std::fs::read_to_string(&dep_root) else {
            continue;
        };
        let mut dep_files = Vec::new();
        let mut dep_lib = nanorust_syntax::expand::Library::default();
        for (ecrate, emod, etext) in &exported_macros {
            dep_lib.add_crate_source_edition(ecrate, emod, etext, edition);
        }
        if let Some(dep_dir) = dep_root.parent() {
            let mut stack = vec![dep_dir.to_path_buf()];
            while let Some(dir) = stack.pop() {
                let Ok(entries) = std::fs::read_dir(&dir) else { continue };
                let mut paths: Vec<std::path::PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
                paths.sort();
                for p in paths {
                    if p.is_dir() {
                        stack.push(p);
                    } else if p.extension().and_then(|e| e.to_str()) == Some("rs")
                        && root_canon
                            .as_ref()
                            .is_none_or(|rc| std::fs::canonicalize(&p).ok().as_ref() != Some(rc))
                        && let Ok(text) = std::fs::read_to_string(&p)
                    {
                        if text.contains("macro_rules!") {
                            let rel = p.strip_prefix(dep_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                            let module = nanorust_syntax::expand::module_of(rel);
                            dep_lib.add_crate_source_edition("crate", &module, &text, edition);
                            macro_lib.add_crate_source_edition(&dep_name, &module, &text, edition);
                            exported_macros.push((dep_name.clone(), module, text.clone()));
                        }
                        if p != dep_root {
                            dep_files.push((p, text));
                        }
                    }
                }
            }
        }
        ws_raw.push(RawWsDep {
            name: dep_name,
            root_path: dep_root,
            root_src: dep_root_src,
            files: dep_files,
            lib: dep_lib,
        });
    }
    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let root = expand_file_with_library(&root_str, &source, edition, true, Some(&cfg), &menv, lib_ref);
    let compile_start = Instant::now();
    let mut ws_flat: Vec<(usize, bool, std::path::PathBuf, String)> = Vec::new();
    for (idx, dep) in ws_raw.iter().enumerate() {
        ws_flat.push((idx, true, dep.root_path.clone(), dep.root_src.clone()));
        for (p, text) in &dep.files {
            ws_flat.push((idx, false, p.clone(), text.clone()));
        }
    }
    let mut ws_roots: Vec<Option<SourceFile>> = (0..ws_raw.len()).map(|_| None).collect();
    let mut ws_maps: Vec<std::collections::BTreeMap<std::path::PathBuf, SourceFile>> =
        (0..ws_raw.len()).map(|_| std::collections::BTreeMap::new()).collect();
    if !ws_flat.is_empty() {
        let max_workers = nanorust_front::program::max_threads();
        let workers = if ws_flat.len() < 2 || max_workers < 2 {
            1
        } else {
            max_workers.min(ws_flat.len())
        };
        let dep_libs: Vec<&nanorust_syntax::expand::Library> = ws_raw.iter().map(|d| &d.lib).collect();
        if workers <= 1 {
            for (idx, is_root, p, text) in ws_flat {
                let path_str = p.to_string_lossy().into_owned();
                let dl = (!dep_libs[idx].is_empty()).then_some(dep_libs[idx]);
                let sf = if dl.is_none()
                    && !text.contains("include!")
                    && !text.contains("macro_rules!")
                    && let Ok(parsed) = parse_file(&path_str, text.clone())
                {
                    parsed
                } else {
                    expand_file_with_library(&path_str, &text, edition, true, Some(&cfg), &menv, dl)
                };
                if is_root {
                    ws_roots[idx] = Some(sf);
                } else {
                    ws_maps[idx].insert(p, sf);
                }
            }
        } else {
            let pool_workers =
                nanorust_front::pool::workers_for_cap(ws_flat.len(), nanorust_front::pool::MIN_ITEMS_PER_WORKER_PARSE, workers);
            let mut order: Vec<(usize, usize)> = ws_flat.iter().enumerate().map(|(i, (_, _, _, t))| (i, t.len())).collect();
            order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            let next = std::sync::atomic::AtomicUsize::new(0);
            type WsSlot = (usize, bool, std::path::PathBuf, SourceFile);
            type WsBatchItem = (usize, usize, bool, std::path::PathBuf, SourceFile);
            let mut slots: Vec<Option<WsSlot>> = (0..ws_flat.len()).map(|_| None).collect();
            let mut results: Vec<Vec<WsBatchItem>> = (0..pool_workers).map(|_| Vec::new()).collect();
            nanorust_front::pool::run_workers_mut(&mut results, |_, out| {
                let mod_read = |p: &str| std::fs::read(p).ok();
                let mod_env = MacroEnv {
                    env: Some(&env_vars),
                    read_file: Some(&mod_read),
                };
                loop {
                    let pos = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if pos >= order.len() {
                        break;
                    }
                    let slot_idx = order[pos].0;
                    let (idx, is_root, p, text) = &ws_flat[slot_idx];
                    let path_str = p.to_string_lossy().into_owned();
                    let dl = (!dep_libs[*idx].is_empty()).then_some(dep_libs[*idx]);
                    let sf = if dl.is_none()
                        && !text.contains("include!")
                        && !text.contains("macro_rules!")
                        && !text.contains("thread_local!")
                        && let Ok(mut parsed) = parse_file(&path_str, text.clone())
                    {
                        if text.contains("derive")
                            && let Some(derived) = nanorust_front::derive::synthesize(&parsed.source, &parsed.file, Some(&cfg))
                        {
                            let mut reparsed = File::default();
                            if reparsed.parse(&derived, edition).is_none() {
                                parsed.source = derived;
                                parsed.file = reparsed;
                            }
                        }
                        parsed
                    } else {
                        expand_file_with_library(&path_str, text, edition, true, Some(&cfg), &mod_env, dl)
                    };
                    out.push((slot_idx, *idx, *is_root, p.clone(), sf));
                }
            });
            for batch in results {
                for (slot_idx, idx, is_root, p, sf) in batch {
                    slots[slot_idx] = Some((idx, is_root, p, sf));
                }
            }
            for (idx, is_root, p, sf) in slots.into_iter().flatten() {
                if is_root {
                    ws_roots[idx] = Some(sf);
                } else {
                    ws_maps[idx].insert(p, sf);
                }
            }
        }
    }
    let mut workspace_deps: Vec<WorkspaceDep> = Vec::with_capacity(ws_raw.len());
    for (dep, (dep_root_opt, dep_map)) in ws_raw.into_iter().zip(ws_roots.into_iter().zip(ws_maps)) {
        if let Some(dep_root_sf) = dep_root_opt {
            workspace_deps.push(WorkspaceDep {
                name: dep.name,
                root: dep_root_sf,
                files: dep_map,
            });
        }
    }
    let mut preloaded: std::collections::HashMap<std::path::PathBuf, SourceFile> =
        std::collections::HashMap::with_capacity(raw_sources.len());
    if !raw_sources.is_empty() {
        let total_bytes: usize = raw_sources.iter().map(|(_, t)| t.len()).sum();
        let max_workers = nanorust_front::program::max_threads();
        let workers = if raw_sources.len() < 2 || total_bytes < 16 * 1024 || max_workers < 2 {
            1
        } else {
            max_workers.min(raw_sources.len())
        };
        if workers <= 1 {
            for (p, text) in raw_sources {
                let path_str = p.to_string_lossy().into_owned();
                let sf = expand_file_with_library(&path_str, &text, edition, true, Some(&cfg), &menv, lib_ref);
                preloaded.insert(p, sf);
            }
        } else {
            let pool_workers =
                nanorust_front::pool::workers_for_cap(raw_sources.len(), nanorust_front::pool::MIN_ITEMS_PER_WORKER_PARSE, workers);
            let mut order: Vec<(usize, usize)> = raw_sources.iter().enumerate().map(|(i, (_, t))| (i, t.len())).collect();
            order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            let next = std::sync::atomic::AtomicUsize::new(0);
            let mut slots: Vec<Option<(std::path::PathBuf, SourceFile)>> = (0..raw_sources.len()).map(|_| None).collect();
            let mut results: Vec<Vec<(usize, std::path::PathBuf, SourceFile)>> = (0..pool_workers).map(|_| Vec::new()).collect();
            nanorust_front::pool::run_workers_mut(&mut results, |_, out| {
                let mod_read = |p: &str| std::fs::read(p).ok();
                let mod_env = MacroEnv {
                    env: Some(&env_vars),
                    read_file: Some(&mod_read),
                };
                loop {
                    let pos = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if pos >= order.len() {
                        break;
                    }
                    let slot_idx = order[pos].0;
                    let (p, text) = &raw_sources[slot_idx];
                    let path_str = p.to_string_lossy().into_owned();
                    let sf = expand_file_with_library(&path_str, text, edition, true, Some(&cfg), &mod_env, lib_ref);
                    out.push((slot_idx, p.clone(), sf));
                }
            });
            for batch in results {
                for (slot_idx, p, sf) in batch {
                    slots[slot_idx] = Some((p, sf));
                }
            }
            for (p, sf) in slots.into_iter().flatten() {
                preloaded.insert(p, sf);
            }
        }
    }
    let cfg_clone = cfg.clone();
    let env_clone = env_vars.clone();
    let mut load = |parent: &str, name: &str, _: &str| -> Option<SourceFile> {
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
        for candidate in candidates {
            if let Some(sf) = preloaded.remove(&candidate) {
                return Some(sf);
            }
            if let Ok(text) = std::fs::read_to_string(&candidate) {
                let path_str = candidate.to_string_lossy().into_owned();
                let mod_read = |p: &str| std::fs::read(p).ok();
                let mod_env = MacroEnv {
                    env: Some(&env_clone),
                    read_file: Some(&mod_read),
                };
                return Some(expand_file_with_library(
                    &path_str,
                    &text,
                    edition,
                    true,
                    Some(&cfg_clone),
                    &mod_env,
                    lib_ref,
                ));
            }
        }
        None
    };
    let crate_label = crate_name.clone();
    let config = ColdConfig {
        crate_name,
        cfg: Some(cfg),
        overflow_checks: true,
        panic_symbols: std::collections::BTreeMap::new(),
        workspace_deps,
    };
    let mut loaded_verdict_cache = verdict_cache_path.as_ref().map(|p| {
        std::fs::read(p)
            .ok()
            .and_then(|bytes| nanorust_front::verdict::ItemVerdictCache::decode(&bytes))
            .unwrap_or_default()
    });
    let lazy_cfg = lazy.then_some(LazyConfig {
        enabled: true,
        whole_workspace,
        include_pub_roots: false,
        roots: lazy_roots,
    });
    match build_crate_with_deps_timed_cached_lazy(
        root,
        &mut load,
        deps,
        config,
        false,
        loaded_verdict_cache.as_mut(),
        lazy_cfg.as_ref(),
    ) {
        Ok((mut built, timings)) => {
            let compile_ms = compile_start.elapsed().as_secs_f64() * 1000.0;
            if strict {
                enforce_strict_cold(&crate_label, &built);
            }
            if let Some(ir_path) = emit_ir {
                let ir_text = nanorust_ir::print_module(&built.module);
                std::fs::write(&ir_path, ir_text).expect("write ir");
            }
            let mut obj_info = String::new();
            if emit_obj.is_some() || emit_rlib.is_some() {
                let obj_start = Instant::now();
                match nanorust_front::patch::compile_object(&built.module) {
                    Ok(bytes) => {
                        let cg_ms = obj_start.elapsed().as_secs_f64() * 1000.0;
                        if let Some(obj_path) = emit_obj {
                            std::fs::write(&obj_path, &bytes).expect("write object");
                            obj_info.push_str(&format!(" obj={} bytes ({:.2} ms)", bytes.len(), cg_ms));
                        }
                        if let Some(rlib_path) = emit_rlib {
                            let archive = rlib::package_rlib(&crate_label, &bytes);
                            std::fs::write(&rlib_path, &archive).expect("write rlib");
                            obj_info.push_str(&format!(" rlib={} bytes", archive.len()));
                        }
                    }
                    Err(err) => {
                        if strict {
                            panic!("nanorust-front compile-crate --strict: compile_object error for {crate_label}: {err}");
                        }
                        eprintln!("compile_object error: {err}");
                        return ExitCode::from(1);
                    }
                }
            }
            if let (Some(vc_path), Some(vc)) = (&verdict_cache_path, &loaded_verdict_cache) {
                if let Some(parent) = vc_path.parent()
                    && !parent.as_os_str().is_empty()
                {
                    let _ = std::fs::create_dir_all(parent);
                }
                let encoded = vc.encode();
                std::fs::write(vc_path, encoded).expect("write verdict cache");
                obj_info.push_str(&format!(
                    " verdict_hits={} verdict_misses={}",
                    built.verdict_hits, built.verdict_misses
                ));
            }
            if let Some(nrx_path) = emit_nrx {
                let nrx_bytes = nrx::emit_nrx(&crate_label, &mut built);
                std::fs::write(&nrx_path, &nrx_bytes).expect("write nrx");
                obj_info.push_str(&format!(" nrx={} bytes", nrx_bytes.len()));
            }
            println!(
                "cold-crate deps={} bodies={} checked={} lowered={} monomorphized={} unresolved_ext={} sig_err={} refused={} load={:.2}ms compile={:.2}ms total={:.2}ms{}",
                deps_count,
                built.bodies,
                built.checked,
                built.lowered,
                built.monomorphized,
                built.unresolved_extern_calls,
                built.signature_errors,
                built.refused.len(),
                load_ms,
                compile_ms,
                start.elapsed().as_secs_f64() * 1000.0,
                obj_info
            );
            let mut counts: BTreeMap<String, usize> = BTreeMap::new();
            for (_, err) in &built.refused {
                let key = match err {
                    Error::Unsupported(what, _) => format!("unsupported: {what}"),
                    Error::Type(what, _) => format!("type: {what}"),
                    Error::Missing(what) => format!("missing: {what}"),
                };
                *counts.entry(key).or_insert(0) += 1;
            }
            let mut sorted: Vec<(String, usize)> = counts.into_iter().collect();
            sorted.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            for (reason, count) in sorted.iter().take(20) {
                println!("  {:4}  {reason}", count);
            }
            if verbose {
                println!(
                    "  timings: load_rec={:.2}ms collect={:.2}ms sigs={:.2}ms check={:.2}ms decl={:.2}ms lower={:.2}ms mono={:.2}ms verify={:.2}ms",
                    timings.load_records_ns as f64 / 1e6,
                    timings.collect_ns as f64 / 1e6,
                    timings.signatures_ns as f64 / 1e6,
                    timings.check_ns as f64 / 1e6,
                    timings.declare_ns as f64 / 1e6,
                    timings.lower_ns as f64 / 1e6,
                    timings.mono_ns as f64 / 1e6,
                    timings.verify_ns as f64 / 1e6,
                );
                let loc_of = |def_opt: Option<u32>, node: u32| -> String {
                    let file_opt = def_opt.and_then(|d| built.items.def_file.get(&d).copied());
                    let Some(file) = file_opt else {
                        return String::new();
                    };
                    let sf = &built.items.files[file as usize];
                    let src = sf.src();
                    if node != u32::MAX && (node as usize) < src.ast.kind.len() {
                        let (line, col) = src.line_col(src.lo(node));
                        let lo = src.tokens.start[src.lo(node) as usize] as usize;
                        let hi = src.tokens.end[(src.hi(node).saturating_sub(1)) as usize] as usize;
                        let snippet: String = sf.source.get(lo..hi).unwrap_or("").chars().take(60).collect();
                        let snippet = snippet.replace('\n', " ");
                        format!(" ({}:{line}:{col} `{snippet}`)", sf.path)
                    } else {
                        String::new()
                    }
                };
                for (def, err) in &built.items.signature_errors {
                    println!("  sig_err {}{}: {err:?}", built.world.path(*def), loc_of(Some(*def), err.node()));
                }
                let mut path_to_def: std::collections::HashMap<String, u32> = std::collections::HashMap::new();
                for &d in built.items.def_file.keys() {
                    path_to_def.insert(built.world.path(d), d);
                }
                for (path, err) in &built.refused {
                    let d = path_to_def.get(path).copied();
                    println!("  refused {path}{}: {err:?}", loc_of(d, err.node()));
                }
                let mut uext: Vec<(&String, &usize)> = built.unresolved_extern_counts.iter().collect();
                uext.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
                for (path, count) in uext.iter().take(40) {
                    println!("  unresolved_ext {:4}  {path}", count);
                }
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            if strict {
                panic!("nanorust-front compile-crate --strict: build error for {crate_label}: {error:?}");
            }
            eprintln!("{error:?}");
            ExitCode::from(1)
        }
    }
}

fn interp_host<'a, 'm>(interp: &'a mut Interp<'m, TestHost>) -> &'a mut TestHost {
    &mut interp.host
}
