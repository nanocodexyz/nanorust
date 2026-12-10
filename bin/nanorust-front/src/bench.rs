use crate::{
    default_host_cfg, discover_cargo_env, discover_sysroot_export, discover_workspace_deps, enforce_strict_cold, load_cold_deps, nrx, rlib,
    strict_from_env,
};
use nanorust_front::macros::MacroEnv;
use nanorust_front::program::{ColdConfig, WorkspaceDep, build_crate_with_deps_timed, expand_file_with_library, parse_file};
use nanorust_syntax::{BatchScratch, Edition, File, Tokens, lex};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

fn parse_edition_str(s: &str) -> Option<Edition> {
    match s {
        "2015" => Some(Edition::E2015),
        "2018" => Some(Edition::E2018),
        "2021" => Some(Edition::E2021),
        "2024" => Some(Edition::E2024),
        _ => None,
    }
}

fn find_edition_for_file(path: &Path, cache: &mut HashMap<PathBuf, Edition>) -> Edition {
    let mut dir = path.parent().unwrap_or(path).to_path_buf();
    let mut visited = Vec::new();
    loop {
        if let Some(&ed) = cache.get(&dir) {
            for v in visited {
                cache.insert(v, ed);
            }
            return ed;
        }
        visited.push(dir.clone());
        let toml = dir.join("Cargo.toml");
        if toml.is_file()
            && let Ok(text) = std::fs::read_to_string(&toml)
        {
            let mut found = None;
            let mut has_ws_ed = false;
            let mut has_pkg = false;
            let mut has_ws = false;
            for raw in text.lines() {
                let line = raw.trim();
                if line == "[package]" {
                    has_pkg = true;
                } else if line == "[workspace]" {
                    has_ws = true;
                } else if line.starts_with("edition.workspace") && line.contains("true") {
                    has_ws_ed = true;
                } else if let Some(rest) = line.strip_prefix("edition") {
                    let rest = rest.trim_start();
                    if let Some(after_eq) = rest.strip_prefix('=') {
                        let val = after_eq.trim().trim_matches('"');
                        if let Some(ed) = parse_edition_str(val) {
                            found = Some(ed);
                            break;
                        }
                    }
                }
            }
            if let Some(ed) = found {
                for v in visited {
                    cache.insert(v, ed);
                }
                return ed;
            }
            if has_pkg && !has_ws && !has_ws_ed {
                for v in visited {
                    cache.insert(v, Edition::E2015);
                }
                return Edition::E2015;
            }
        }
        if !dir.pop() {
            for v in visited {
                cache.insert(v, Edition::E2021);
            }
            return Edition::E2021;
        }
    }
}

fn collect_rs_files(roots: &[PathBuf], fixed_edition: Option<Edition>) -> Vec<(PathBuf, Edition)> {
    let mut files = Vec::new();
    let mut stack: Vec<PathBuf> = roots.to_vec();
    while let Some(path) = stack.pop() {
        if path.is_file() {
            if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                files.push(path);
            }
            continue;
        }
        let Ok(entries) = std::fs::read_dir(&path) else {
            continue;
        };
        for entry in entries.flatten() {
            let p = entry.path();
            if let Some(name) = p.file_name().and_then(|n| n.to_str())
                && (name == "target" || name == ".git")
            {
                continue;
            }
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().and_then(|e| e.to_str()) == Some("rs") {
                files.push(p);
            }
        }
    }
    files.sort();
    files.dedup();
    let mut cache = HashMap::new();
    files
        .into_iter()
        .map(|p| {
            let ed = fixed_edition.unwrap_or_else(|| find_edition_for_file(&p, &mut cache));
            (p, ed)
        })
        .collect()
}

pub fn cmd_parse_bench(args: &[String]) -> ExitCode {
    let mut roots: Vec<PathBuf> = Vec::new();
    let mut jobs: usize = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let mut rounds: usize = 5;
    let mut fixed_edition: Option<Edition> = None;
    let mut strict = strict_from_env();
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--jobs" | "-j" if i + 1 < args.len() => {
                jobs = args[i + 1].parse().unwrap_or(jobs).max(1);
                i += 2;
            }
            "--rounds" if i + 1 < args.len() => {
                rounds = args[i + 1].parse().unwrap_or(rounds).max(1);
                i += 2;
            }
            "--edition" if i + 1 < args.len() => {
                fixed_edition = if args[i + 1] == "auto" {
                    None
                } else {
                    match parse_edition_str(&args[i + 1]) {
                        Some(ed) => Some(ed),
                        None => {
                            eprintln!("invalid edition: {}", args[i + 1]);
                            return ExitCode::from(2);
                        }
                    }
                };
                i += 2;
            }
            "--strict" => {
                strict = true;
                i += 1;
            }
            other if other.starts_with('-') => {
                eprintln!("unknown option: {other}");
                return ExitCode::from(2);
            }
            path => {
                roots.push(PathBuf::from(path));
                i += 1;
            }
        }
    }
    if roots.is_empty() {
        roots.push(PathBuf::from("."));
    }
    let entries = collect_rs_files(&roots, fixed_edition);
    let mut loaded: Vec<(PathBuf, String, Edition)> = Vec::with_capacity(entries.len());
    for (path, ed) in entries {
        match std::fs::read_to_string(&path) {
            Ok(src) => loaded.push((path, src, ed)),
            Err(err) => {
                if strict {
                    panic!("nanorust-front parse-bench --strict: failed to read {}: {err}", path.display());
                }
                eprintln!("{}: {err}", path.display());
                return ExitCode::from(1);
            }
        }
    }
    let total_bytes: usize = loaded.iter().map(|(_, s, _)| s.len()).sum();
    let refs: Vec<(&str, Edition)> = loaded.iter().map(|(_, s, ed)| (s.as_str(), *ed)).collect();

    let mut scratch = BatchScratch::default();
    let (stats, errs) = scratch.parse_batch(&refs, jobs);
    let mut failure_lines = Vec::new();
    for ((path, src, ed), err_opt) in loaded.iter().zip(errs.iter()) {
        if let Some(err) = err_opt {
            let mut file = File::default();
            let _ = file.parse(src, *ed);
            let off = file.tokens.start.get(err.token as usize).copied().unwrap_or(0) as usize;
            let prefix = &src.as_bytes()[..off.min(src.len())];
            let line = prefix.iter().filter(|&&b| b == b'\n').count() + 1;
            let last_nl = prefix.iter().rposition(|&b| b == b'\n').map(|p| p + 1).unwrap_or(0);
            let col = off.saturating_sub(last_nl) + 1;
            failure_lines.push(format!("{}:{line}:{col}: {}", path.display(), err.what));
        }
    }
    if !failure_lines.is_empty() {
        if strict {
            let preview: Vec<String> = failure_lines.iter().take(20).cloned().collect();
            panic!(
                "nanorust-front parse-bench --strict: {} / {} files failed to parse:\n{}",
                failure_lines.len(),
                loaded.len(),
                preview.join("\n")
            );
        }
        for line in failure_lines.iter().take(20) {
            eprintln!("FAIL {line}");
        }
    }

    let mut best_lex_ns = u128::MAX;
    let mut tokens_buf = Tokens::default();
    for _ in 0..rounds {
        let t0 = Instant::now();
        for &(src, ed) in &refs {
            lex(src, ed, &mut tokens_buf);
        }
        best_lex_ns = best_lex_ns.min(t0.elapsed().as_nanos());
    }

    let mut best_1t_ns = u128::MAX;
    let mut file_buf = File::default();
    for _ in 0..rounds {
        let t0 = Instant::now();
        for &(src, ed) in &refs {
            let _ = file_buf.parse(src, ed);
        }
        best_1t_ns = best_1t_ns.min(t0.elapsed().as_nanos());
    }

    let mut best_par_ns = u128::MAX;
    for _ in 0..rounds {
        let t0 = Instant::now();
        let _ = scratch.parse_batch(&refs, jobs);
        best_par_ns = best_par_ns.min(t0.elapsed().as_nanos());
    }

    let mb = total_bytes as f64 / 1e6;
    let lex_ms = best_lex_ns as f64 / 1e6;
    let t1_ms = best_1t_ns as f64 / 1e6;
    let par_ms = best_par_ns as f64 / 1e6;
    let lex_mbs = total_bytes as f64 / (best_lex_ns as f64 / 1e3);
    let t1_mbs = total_bytes as f64 / (best_1t_ns as f64 / 1e3);
    let par_mbs = total_bytes as f64 / (best_par_ns as f64 / 1e3);
    let parse_only_ns = best_1t_ns.saturating_sub(best_lex_ns).max(1);
    let parse_only_mbs = total_bytes as f64 / (parse_only_ns as f64 / 1e3);
    let speedup = t1_ms / par_ms.max(0.001);
    println!(
        "parse-bench files={}/{} errors={} mb={:.2} tokens={} nodes={} jobs={} rounds={}",
        stats.files - stats.errors,
        stats.files,
        stats.errors,
        mb,
        stats.tokens,
        stats.nodes,
        jobs,
        rounds
    );
    println!(
        "  1T lex={:.2}ms ({:.0} MB/s) parse_only={:.2}ms ({:.0} MB/s) lex+parse={:.2}ms ({:.0} MB/s)",
        lex_ms,
        lex_mbs,
        parse_only_ns as f64 / 1e6,
        parse_only_mbs,
        t1_ms,
        t1_mbs
    );
    println!(
        "  {}T parallel lex+parse={:.2}ms ({:.0} MB/s, {:.2}x vs 1T)",
        jobs, par_ms, par_mbs, speedup
    );
    if stats.errors == 0 { ExitCode::SUCCESS } else { ExitCode::from(1) }
}

struct CrateTarget {
    name: String,
    root: PathBuf,
    edition: Edition,
}

fn parse_crate_manifest(toml_path: &Path) -> Option<CrateTarget> {
    let text = std::fs::read_to_string(toml_path).ok()?;
    let mut in_pkg = false;
    let mut name: Option<String> = None;
    let mut edition: Option<Edition> = None;
    for raw in text.lines() {
        let line = raw.trim();
        if line.starts_with('[') {
            in_pkg = line == "[package]";
            continue;
        }
        if !in_pkg {
            continue;
        }
        if let Some(rest) = line.strip_prefix("name") {
            let rest = rest.trim_start();
            if let Some(after) = rest.strip_prefix('=') {
                let val = after.trim().trim_matches('"');
                if !val.is_empty() {
                    name = Some(val.replace('-', "_"));
                }
            }
        } else if let Some(rest) = line.strip_prefix("edition") {
            let rest = rest.trim_start();
            if let Some(after) = rest.strip_prefix('=') {
                let val = after.trim().trim_matches('"');
                edition = parse_edition_str(val);
            }
        }
    }
    let name = name?;
    let dir = toml_path.parent()?;
    let lib = dir.join("src").join("lib.rs");
    let main = dir.join("src").join("main.rs");
    let root = if lib.is_file() {
        lib
    } else if main.is_file() {
        main
    } else {
        return None;
    };
    let mut cache = HashMap::new();
    let ed = edition.unwrap_or_else(|| find_edition_for_file(&root, &mut cache));
    Some(CrateTarget { name, root, edition: ed })
}

fn discover_crates(roots: &[PathBuf], fixed_edition: Option<Edition>) -> Vec<CrateTarget> {
    let mut manifests = Vec::new();
    let mut stack = roots.to_vec();
    while let Some(path) = stack.pop() {
        if path.is_file() {
            if path.file_name().and_then(|n| n.to_str()) == Some("Cargo.toml") {
                manifests.push(path);
            }
            continue;
        }
        let Ok(entries) = std::fs::read_dir(&path) else {
            continue;
        };
        for entry in entries.flatten() {
            let p = entry.path();
            if let Some(name) = p.file_name().and_then(|n| n.to_str())
                && matches!(name, "target" | ".git" | "vendor")
            {
                continue;
            }
            if p.is_dir() {
                stack.push(p);
            } else if p.file_name().and_then(|n| n.to_str()) == Some("Cargo.toml") {
                manifests.push(p);
            }
        }
    }
    manifests.sort();
    manifests.dedup();
    let mut out = Vec::new();
    for m in manifests {
        if let Some(mut target) = parse_crate_manifest(&m) {
            if let Some(ed) = fixed_edition {
                target.edition = ed;
            }
            out.push(target);
        }
    }
    out.sort_by(|a, b| a.name.cmp(&b.name).then_with(|| a.root.cmp(&b.root)));
    out
}

struct CrateOutcome {
    name: String,
    bodies: usize,
    checked: usize,
    lowered: usize,
    monomorphized: usize,
    sig_err: usize,
    refused: usize,
    obj_bytes: usize,
    rlib_bytes: usize,
    nrx_bytes: usize,
    elapsed_ms: f64,
    error: Option<String>,
    strict_diag: Option<String>,
}

fn compile_one_crate(
    target: &CrateTarget,
    shared_deps: &[&'static [u8]],
    emit_dir: Option<&Path>,
    emit_obj: bool,
    emit_rlib: bool,
    emit_nrx: bool,
    strict: bool,
) -> CrateOutcome {
    let started = Instant::now();
    let cfg = default_host_cfg();
    let env_vars = discover_cargo_env(&target.root);
    let source = match std::fs::read_to_string(&target.root) {
        Ok(s) => s,
        Err(e) => {
            return CrateOutcome {
                name: target.name.clone(),
                bodies: 0,
                checked: 0,
                lowered: 0,
                monomorphized: 0,
                sig_err: 0,
                refused: 0,
                obj_bytes: 0,
                rlib_bytes: 0,
                nrx_bytes: 0,
                elapsed_ms: started.elapsed().as_secs_f64() * 1e3,
                error: Some(format!("read {}: {e}", target.root.display())),
                strict_diag: Some(format!("{}: read {}: {e}", target.name, target.root.display())),
            };
        }
    };
    let root_str = target.root.to_string_lossy().into_owned();
    let disk_read = |p: &str| std::fs::read(p).ok();
    let menv = MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    let ws_specs = discover_workspace_deps(&target.root);
    let root_canon = std::fs::canonicalize(&target.root).ok();
    let root_dir_canon = target.root.parent().and_then(|d| std::fs::canonicalize(d).ok());
    let shares_dir = root_dir_canon.as_ref().is_some_and(|rd| {
        ws_specs
            .iter()
            .any(|(_, dr)| dr.parent().and_then(|d| std::fs::canonicalize(d).ok()).as_ref() == Some(rd))
    });
    let mut preloaded = HashMap::new();
    if !shares_dir && let Some(root_dir) = target.root.parent() {
        let mut stack = vec![root_dir.to_path_buf()];
        let mut raw_files = Vec::new();
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else { continue };
            let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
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
                        macro_lib.add_crate_source_edition("crate", &module, &text, target.edition);
                    }
                    if p != target.root {
                        raw_files.push((p, text));
                    }
                }
            }
        }
        let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
        for (p, text) in raw_files {
            let ps = p.to_string_lossy().into_owned();
            let sf = expand_file_with_library(&ps, &text, target.edition, true, Some(&cfg), &menv, lib_ref);
            preloaded.insert(p, sf);
        }
    } else if source.contains("macro_rules!") {
        macro_lib.add_crate_source_edition("crate", "", &source, target.edition);
    }
    let mut workspace_deps = Vec::new();
    let mut exported_macros: Vec<(String, String, String)> = Vec::new();
    for (dep_name, dep_root) in ws_specs {
        let Ok(dep_root_src) = std::fs::read_to_string(&dep_root) else {
            continue;
        };
        let mut dep_files = Vec::new();
        let mut dep_lib = nanorust_syntax::expand::Library::default();
        for (ec, em, et) in &exported_macros {
            dep_lib.add_crate_source_edition(ec, em, et, target.edition);
        }
        if let Some(dep_dir) = dep_root.parent() {
            let mut stack = vec![dep_dir.to_path_buf()];
            while let Some(dir) = stack.pop() {
                let Ok(entries) = std::fs::read_dir(&dir) else { continue };
                let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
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
                            dep_lib.add_crate_source_edition("crate", &module, &text, target.edition);
                            macro_lib.add_crate_source_edition(&dep_name, &module, &text, target.edition);
                            exported_macros.push((dep_name.clone(), module, text.clone()));
                        }
                        if p != dep_root {
                            dep_files.push((p, text));
                        }
                    }
                }
            }
        }
        let dl = (!dep_lib.is_empty()).then_some(&dep_lib);
        let root_sf = expand_file_with_library(
            &dep_root.to_string_lossy(),
            &dep_root_src,
            target.edition,
            true,
            Some(&cfg),
            &menv,
            dl,
        );
        let mut files_map = std::collections::BTreeMap::new();
        for (p, text) in dep_files {
            let ps = p.to_string_lossy().into_owned();
            let sf = if dl.is_none()
                && !text.contains("include!")
                && !text.contains("macro_rules!")
                && !text.contains("thread_local!")
                && let Ok(parsed) = parse_file(&ps, text.clone())
            {
                parsed
            } else {
                expand_file_with_library(&ps, &text, target.edition, true, Some(&cfg), &menv, dl)
            };
            files_map.insert(p, sf);
        }
        workspace_deps.push(WorkspaceDep {
            name: dep_name,
            root: root_sf,
            files: files_map,
        });
    }
    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let root = expand_file_with_library(&root_str, &source, target.edition, true, Some(&cfg), &menv, lib_ref);
    let cfg_clone = cfg.clone();
    let env_clone = env_vars.clone();
    let mut load = |parent: &str, name: &str, _: &str| {
        let parent_path = Path::new(parent);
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
                let ps = candidate.to_string_lossy().into_owned();
                let mod_read = |p: &str| std::fs::read(p).ok();
                let mod_env = MacroEnv {
                    env: Some(&env_clone),
                    read_file: Some(&mod_read),
                };
                return Some(expand_file_with_library(
                    &ps,
                    &text,
                    target.edition,
                    true,
                    Some(&cfg_clone),
                    &mod_env,
                    lib_ref,
                ));
            }
        }
        None
    };
    let config = ColdConfig {
        crate_name: target.name.clone(),
        cfg: Some(cfg),
        overflow_checks: true,
        panic_symbols: std::collections::BTreeMap::new(),
        workspace_deps,
    };
    match build_crate_with_deps_timed(root, &mut load, shared_deps.to_vec(), config) {
        Ok((mut built, _)) => {
            let strict_diag = if strict && (built.signature_errors > 0 || !built.refused.is_empty()) {
                Some(crate::format_strict_cold_diag(&target.name, &built))
            } else {
                None
            };
            let mut obj_bytes = 0usize;
            let mut rlib_bytes = 0usize;
            let mut nrx_bytes = 0usize;
            if let Some(dir) = emit_dir {
                if emit_obj || emit_rlib {
                    match nanorust_front::patch::compile_object(&built.module) {
                        Ok(bytes) => {
                            obj_bytes = bytes.len();
                            if emit_obj {
                                let out_path = dir.join(format!("{}.o", target.name));
                                std::fs::write(&out_path, &bytes).expect("write object");
                            }
                            if emit_rlib {
                                let archive = rlib::package_rlib(&target.name, &bytes);
                                rlib_bytes = archive.len();
                                let out_path = dir.join(format!("lib{}.rlib", target.name));
                                std::fs::write(&out_path, &archive).expect("write rlib");
                            }
                        }
                        Err(err) => {
                            return CrateOutcome {
                                name: target.name.clone(),
                                bodies: built.bodies,
                                checked: built.checked,
                                lowered: built.lowered,
                                monomorphized: built.monomorphized,
                                sig_err: built.signature_errors,
                                refused: built.refused.len(),
                                obj_bytes: 0,
                                rlib_bytes: 0,
                                nrx_bytes: 0,
                                elapsed_ms: started.elapsed().as_secs_f64() * 1e3,
                                error: Some(format!("compile_object: {err}")),
                                strict_diag: Some(format!("{}: compile_object error: {err}", target.name)),
                            };
                        }
                    }
                }
                if emit_nrx {
                    let record = nrx::emit_nrx(&target.name, &mut built);
                    nrx_bytes = record.len();
                    let out_path = dir.join(format!("{}.nrx", target.name));
                    std::fs::write(&out_path, &record).expect("write nrx");
                }
            }
            if strict && strict_diag.is_none() {
                enforce_strict_cold(&target.name, &built);
            }
            CrateOutcome {
                name: target.name.clone(),
                bodies: built.bodies,
                checked: built.checked,
                lowered: built.lowered,
                monomorphized: built.monomorphized,
                sig_err: built.signature_errors,
                refused: built.refused.len(),
                obj_bytes,
                rlib_bytes,
                nrx_bytes,
                elapsed_ms: started.elapsed().as_secs_f64() * 1e3,
                error: None,
                strict_diag,
            }
        }
        Err(err) => CrateOutcome {
            name: target.name.clone(),
            bodies: 0,
            checked: 0,
            lowered: 0,
            monomorphized: 0,
            sig_err: 0,
            refused: 0,
            obj_bytes: 0,
            rlib_bytes: 0,
            nrx_bytes: 0,
            elapsed_ms: started.elapsed().as_secs_f64() * 1e3,
            error: Some(format!("{err:?}")),
            strict_diag: Some(format!("{}: build error: {err:?}", target.name)),
        },
    }
}

pub fn cmd_compile_workspace(args: &[String]) -> ExitCode {
    let mut roots: Vec<PathBuf> = Vec::new();
    let mut dep_paths: Vec<PathBuf> = Vec::new();
    let mut use_sysroot = true;
    let mut fixed_edition: Option<Edition> = None;
    let mut jobs: usize = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let mut emit_dir: Option<PathBuf> = None;
    let mut emit_obj = false;
    let mut emit_rlib = false;
    let mut emit_nrx = false;
    let mut strict = strict_from_env();
    let mut verbose = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--deps" if i + 1 < args.len() => {
                dep_paths.push(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--no-sysroot" => {
                use_sysroot = false;
                i += 1;
            }
            "--edition" if i + 1 < args.len() => {
                fixed_edition = if args[i + 1] == "auto" {
                    None
                } else {
                    parse_edition_str(&args[i + 1])
                };
                i += 2;
            }
            "--jobs" | "-j" if i + 1 < args.len() => {
                jobs = args[i + 1].parse().unwrap_or(jobs).max(1);
                i += 2;
            }
            "--emit-dir" if i + 1 < args.len() => {
                emit_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-obj" => {
                emit_obj = true;
                i += 1;
            }
            "--emit-rlib" => {
                emit_rlib = true;
                i += 1;
            }
            "--emit-nrx" => {
                emit_nrx = true;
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
            other if other.starts_with('-') => {
                eprintln!("unknown option: {other}");
                return ExitCode::from(2);
            }
            path => {
                roots.push(PathBuf::from(path));
                i += 1;
            }
        }
    }
    if roots.is_empty() {
        roots.push(PathBuf::from("."));
    }
    if let Some(dir) = &emit_dir {
        std::fs::create_dir_all(dir).expect("create emit dir");
    }
    let wall_start = Instant::now();
    if use_sysroot && let Some(sysroot) = discover_sysroot_export() {
        dep_paths.push(sysroot);
    }
    let shared_deps = load_cold_deps(&dep_paths, "");
    let targets = discover_crates(&roots, fixed_edition);
    let count = targets.len();
    let workers = jobs.min(count.max(1));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut outcomes: Vec<Option<CrateOutcome>> = (0..count).map(|_| None).collect();
    let partials: Vec<Vec<(usize, CrateOutcome)>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            let targets_ref = &targets;
            let deps_ref = &shared_deps;
            let emit_ref = emit_dir.as_deref();
            let next_ref = &next;
            handles.push(scope.spawn(move || {
                let mut local = Vec::new();
                loop {
                    let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= count {
                        break;
                    }
                    let outcome = compile_one_crate(&targets_ref[idx], deps_ref, emit_ref, emit_obj, emit_rlib, emit_nrx, strict);
                    local.push((idx, outcome));
                }
                local
            }));
        }
        handles.into_iter().map(|h| h.join().expect("compile worker")).collect()
    });
    for batch in partials {
        for (idx, outcome) in batch {
            outcomes[idx] = Some(outcome);
        }
    }
    let outcomes: Vec<CrateOutcome> = outcomes.into_iter().flatten().collect();
    let wall_ms = wall_start.elapsed().as_secs_f64() * 1e3;
    let mut total_bodies = 0usize;
    let mut total_checked = 0usize;
    let mut total_lowered = 0usize;
    let mut total_mono = 0usize;
    let mut total_sig_err = 0usize;
    let mut total_refused = 0usize;
    let mut failed_crates = 0usize;
    let mut strict_diags = Vec::new();
    for o in &outcomes {
        total_bodies += o.bodies;
        total_checked += o.checked;
        total_lowered += o.lowered;
        total_mono += o.monomorphized;
        total_sig_err += o.sig_err;
        total_refused += o.refused;
        if o.error.is_some() {
            failed_crates += 1;
        }
        if let Some(d) = &o.strict_diag {
            strict_diags.push(d.clone());
        }
        if verbose || o.error.is_some() {
            let status = o.error.as_deref().unwrap_or("ok");
            println!(
                "  crate={} status={} bodies={} checked={} lowered={} mono={} sig_err={} refused={} obj={} rlib={} nrx={} time={:.1}ms",
                o.name,
                status,
                o.bodies,
                o.checked,
                o.lowered,
                o.monomorphized,
                o.sig_err,
                o.refused,
                o.obj_bytes,
                o.rlib_bytes,
                o.nrx_bytes,
                o.elapsed_ms
            );
        }
    }
    println!(
        "compile-workspace crates={} failed={} bodies={} checked={} lowered={} monomorphized={} sig_err={} refused={} jobs={} wall={:.2}ms ({:.1} bodies/s)",
        outcomes.len(),
        failed_crates,
        total_bodies,
        total_checked,
        total_lowered,
        total_mono,
        total_sig_err,
        total_refused,
        workers,
        wall_ms,
        total_bodies as f64 / (wall_ms / 1e3).max(0.001)
    );
    if strict && !strict_diags.is_empty() {
        panic!("nanorust-front compile-workspace --strict failed:\n{}", strict_diags.join("\n"));
    }
    if failed_crates == 0 { ExitCode::SUCCESS } else { ExitCode::from(1) }
}
