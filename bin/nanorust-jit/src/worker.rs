use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, Write};
use std::path::PathBuf;
use std::time::Instant;

use nanorust_jit::archive::is_archive;
use nanorust_jit::index_cache::{DepSource, PersistentDepIndex};
use nanorust_jit::testing::ElfTestSession;
use nanorust_jit::{MappedFile, is_relocatable_object};

use crate::testcmd::{auto_discover_sysroot_libs, expand_input_paths};

pub fn cmd_worker(args: &[String]) -> Result<(), String> {
    let mut raw_paths: Vec<PathBuf> = Vec::new();
    let mut shared_libs: Vec<PathBuf> = Vec::new();
    let mut index_cache: Option<PathBuf> = None;
    let mut auto_sysroot = true;
    let mut strict = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--lib" => {
                i += 1;
                if i >= args.len() {
                    return Err("--lib requires a shared library path".to_string());
                }
                shared_libs.push(PathBuf::from(&args[i]));
            }
            "--index-cache" => {
                i += 1;
                if i >= args.len() {
                    return Err("--index-cache requires a path".to_string());
                }
                index_cache = Some(PathBuf::from(&args[i]));
            }
            "--no-sysroot" => {
                auto_sysroot = false;
            }
            "--strict" => {
                strict = true;
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown flag for worker: {other}"));
            }
            path => {
                raw_paths.push(PathBuf::from(path));
            }
        }
        i += 1;
    }
    if strict {
        nanorust_jit::set_strict_mode(true);
    }
    let started = Instant::now();
    let (file_paths, dir_libs) = expand_input_paths(&raw_paths)?;
    for lib in dir_libs {
        if !shared_libs.contains(&lib) {
            shared_libs.push(lib);
        }
    }
    if auto_sysroot && !shared_libs.iter().any(|p| p.to_string_lossy().contains("libstd")) {
        for lib in auto_discover_sysroot_libs() {
            if !shared_libs.contains(&lib) {
                shared_libs.push(lib);
            }
        }
    }
    let mut mapped: Vec<(PathBuf, MappedFile)> = Vec::with_capacity(file_paths.len());
    for path in file_paths {
        let m = MappedFile::open(&path).map_err(|e| format!("open {}: {e}", path.display()))?;
        mapped.push((path, m));
    }
    let mut labels: Vec<String> = Vec::with_capacity(mapped.len());
    for (p, _) in &mapped {
        labels.push(p.to_string_lossy().into_owned());
    }
    let mut objects: Vec<(&str, &[u8])> = Vec::new();
    let mut archives: Vec<(&str, &[u8])> = Vec::new();
    let mut dep_sources: Vec<DepSource<'_>> = Vec::new();
    for (idx, (path, mf)) in mapped.iter().enumerate() {
        let bytes = mf.as_bytes();
        let label = labels[idx].as_str();
        if is_archive(bytes) {
            archives.push((label, bytes));
            dep_sources.push(DepSource {
                path: path.as_path(),
                bytes,
            });
        } else if is_relocatable_object(bytes) {
            objects.push((label, bytes));
        }
    }
    if objects.is_empty() {
        return Err("worker requires at least one ELF object input".to_string());
    }
    let dep_index = if !dep_sources.is_empty() {
        if let Some(cache_path) = index_cache.as_deref() {
            Some(PersistentDepIndex::open_or_build(cache_path, &dep_sources).map_err(|e| format!("dep index failed: {e}"))?)
        } else {
            None
        }
    } else {
        None
    };
    let (indexed_syms, index_hit) = dep_index.as_ref().map_or((0, false), |idx| {
        let st = idx.stats();
        (st.indexed_symbols, st.cache_hit)
    });
    let mut session = ElfTestSession::new_with_dep_index(&objects, &archives, dep_index.as_ref(), &shared_libs, &BTreeMap::new())
        .map_err(|e| format!("worker session init failed: {e}"))?;
    let startup_ms = started.elapsed().as_secs_f64() * 1e3;

    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    let _ = writeln!(
        out,
        "WORKER_READY tests={} indexed_syms={} index_hit={} startup_ms={:.2}",
        session.suite().tests().len(),
        indexed_syms,
        index_hit,
        startup_ms
    );
    let _ = out.flush();

    let stdin = io::stdin();
    for line in stdin.lock().lines() {
        let line = match line {
            Ok(l) => l,
            Err(_) => break,
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let mut parts = trimmed.split_whitespace();
        let cmd = parts.next().unwrap_or("");
        match cmd {
            "QUIT" | "EXIT" => {
                let _ = writeln!(out, "BYE");
                let _ = out.flush();
                break;
            }
            "STATS" => {
                let st = session.module().stats();
                let _ = writeln!(
                    out,
                    "STATS tests={} eh_frames={} sections={} code_bytes={} relocs={}",
                    session.suite().tests().len(),
                    session.module().eh_frame_count(),
                    st.sections_loaded,
                    st.code_bytes,
                    st.relocs_applied
                );
                let _ = out.flush();
            }
            "RUN" => {
                let filter = parts.next();
                let t0 = Instant::now();
                let outcomes = session.run_all(filter);
                let run_us = t0.elapsed().as_secs_f64() * 1e6;
                let passed = outcomes.iter().filter(|o| o.passed && !o.ignored).count();
                let failed = outcomes.iter().filter(|o| !o.passed && !o.ignored).count();
                let ignored = outcomes.iter().filter(|o| o.ignored).count();
                let tag = if failed == 0 { "RUN_OK" } else { "RUN_FAIL" };
                let _ = writeln!(
                    out,
                    "{tag} total={} passed={} failed={} ignored={} run_us={:.1}",
                    outcomes.len(),
                    passed,
                    failed,
                    ignored,
                    run_us
                );
                for o in &outcomes {
                    if !o.passed && !o.ignored {
                        let _ = writeln!(out, "FAIL {} {}", o.name, o.detail);
                    }
                }
                let _ = out.flush();
            }
            "PATCH" => {
                let Some(obj_path) = parts.next() else {
                    let _ = writeln!(out, "ERR PATCH requires <obj_path> [sym1,sym2,...]");
                    let _ = out.flush();
                    continue;
                };
                let syms_arg = parts.next();
                let filter = parts.next();
                match MappedFile::open(PathBuf::from(obj_path).as_path()) {
                    Ok(mf) => {
                        let mut changed: BTreeSet<String> = BTreeSet::new();
                        if let Some(s) = syms_arg
                            && s != "*"
                        {
                            for name in s.split(',').filter(|x| !x.is_empty()) {
                                changed.insert(name.to_string());
                            }
                        } else if let Ok(all_syms) = nanorust_jit::elf::defined_global_symbols(mf.as_bytes()) {
                            for name in all_syms {
                                changed.insert(name);
                            }
                        }
                        match session.patch_and_run_affected(mf.as_bytes(), &changed, filter) {
                            Ok(rep) => {
                                let passed = rep.outcomes.iter().filter(|o| o.passed && !o.ignored).count();
                                let failed = rep.outcomes.iter().filter(|o| !o.passed && !o.ignored).count();
                                let tag = if failed == 0 { "PATCH_OK" } else { "PATCH_FAIL" };
                                let _ = writeln!(
                                    out,
                                    "{tag} affected={} skipped={} passed={} failed={} patch_us={:.1} run_us={:.1}",
                                    rep.affected, rep.skipped, passed, failed, rep.patch_us, rep.run_us
                                );
                                for o in &rep.outcomes {
                                    if !o.passed && !o.ignored {
                                        let _ = writeln!(out, "FAIL {} {}", o.name, o.detail);
                                    }
                                }
                            }
                            Err(e) => {
                                let _ = writeln!(out, "ERR patch failed: {e}");
                            }
                        }
                    }
                    Err(e) => {
                        let _ = writeln!(out, "ERR open {obj_path}: {e}");
                    }
                }
                let _ = out.flush();
            }
            other => {
                let _ = writeln!(out, "ERR unknown command: {other}");
                let _ = out.flush();
            }
        }
    }
    Ok(())
}
