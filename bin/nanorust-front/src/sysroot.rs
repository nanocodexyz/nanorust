use nanorust_front::collect::SourceFile;
use nanorust_front::macros::MacroEnv;
use nanorust_front::program::{ColdConfig, build_crate_signatures_only, default_sysroot_cfg, emit_sysroot_nrx, expand_file_with_library};
use nanorust_syntax::Edition;
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::time::Instant;

pub fn host_triple() -> &'static str {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        "x86_64-unknown-linux-gnu"
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        "aarch64-unknown-linux-gnu"
    }
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        "aarch64-apple-darwin"
    }
    #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
    {
        "x86_64-apple-darwin"
    }
}

fn active_toolchain_names(host: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut push = |name: &str| {
        let name = name.trim();
        if name.is_empty() {
            return;
        }
        if !out.iter().any(|existing| existing == name) {
            out.push(name.to_string());
        }
        if !name.contains('-') || name.rsplit('-').next().is_some_and(|last| last.parse::<u32>().is_ok()) {
            let host_name = format!("{name}-{host}");
            if !out.iter().any(|existing| existing == &host_name) {
                out.push(host_name);
            }
        }
    };
    if let Ok(value) = std::env::var("RUSTUP_TOOLCHAIN")
        && !value.is_empty()
    {
        push(&value);
    }
    let mut dir = std::env::current_dir().ok();
    while let Some(d) = dir {
        let toml = d.join("rust-toolchain.toml");
        if let Ok(text) = std::fs::read_to_string(&toml) {
            for line in text.lines() {
                let line = line.trim();
                if let Some(rest) = line.strip_prefix("channel")
                    && let Some((_, value)) = rest.split_once('=')
                {
                    let value = value.trim().trim_matches('"').trim_matches('\'');
                    push(value);
                }
            }
            break;
        }
        let plain = d.join("rust-toolchain");
        if let Ok(text) = std::fs::read_to_string(&plain)
            && let Some(line) = text.lines().map(str::trim).find(|l| !l.is_empty() && !l.starts_with('['))
        {
            push(line);
            break;
        }
        dir = d.parent().map(Path::to_path_buf);
    }
    let mut settings = Vec::new();
    if let Ok(rh) = std::env::var("RUSTUP_HOME")
        && !rh.is_empty()
    {
        settings.push(PathBuf::from(rh).join("settings.toml"));
    }
    if let Ok(home) = std::env::var("HOME") {
        let p = PathBuf::from(home).join(".rustup").join("settings.toml");
        if !settings.contains(&p) {
            settings.push(p);
        }
    }
    for path in settings {
        if let Ok(text) = std::fs::read_to_string(path) {
            for line in text.lines() {
                let line = line.trim();
                if let Some(rest) = line.strip_prefix("default_toolchain")
                    && let Some((_, value)) = rest.split_once('=')
                {
                    push(value.trim().trim_matches('"').trim_matches('\''));
                }
            }
        }
    }
    out
}

pub fn find_sysroot_lib_dir(explicit: Option<&Path>) -> Option<PathBuf> {
    let host = host_triple();
    let has_libstd = |dir: &Path| -> bool {
        std::fs::read_dir(dir).ok().is_some_and(|it| {
            it.flatten().any(|e| {
                e.file_name()
                    .to_str()
                    .is_some_and(|n| n.starts_with("libstd-") && n.ends_with(".rlib"))
            })
        })
    };
    let resolve = |p: &Path| -> Option<PathBuf> {
        if has_libstd(p) {
            return Some(p.to_path_buf());
        }
        let nested = p.join("lib").join("rustlib").join(host).join("lib");
        if has_libstd(&nested) {
            return Some(nested);
        }
        None
    };
    if let Some(p) = explicit {
        return resolve(p);
    }
    for var in ["NANORUST_SYSROOT", "NANORUST_CACHED_SYSROOT"] {
        if let Ok(val) = std::env::var(var)
            && !val.is_empty()
            && let Some(found) = resolve(Path::new(&val))
        {
            return Some(found);
        }
    }
    let mut tc_dirs = Vec::new();
    if let Ok(rh) = std::env::var("RUSTUP_HOME")
        && !rh.is_empty()
    {
        tc_dirs.push(PathBuf::from(rh).join("toolchains"));
    }
    if let Ok(home) = std::env::var("HOME") {
        tc_dirs.push(PathBuf::from(home).join(".rustup").join("toolchains"));
    }
    tc_dirs.push(PathBuf::from("/opt/hand-tools/.rustup/toolchains"));
    let preferred = active_toolchain_names(host);
    for tc_dir in &tc_dirs {
        for name in &preferred {
            if let Some(found) = resolve(&tc_dir.join(name)) {
                return Some(found);
            }
        }
    }
    for tc_dir in tc_dirs {
        if let Ok(entries) = std::fs::read_dir(&tc_dir) {
            let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            dirs.sort();
            for d in dirs.into_iter().rev() {
                if let Some(found) = resolve(&d) {
                    return Some(found);
                }
            }
        }
    }
    None
}

pub fn find_rust_src_library_dir(lib_dir: &Path) -> Option<PathBuf> {
    if let Ok(val) = std::env::var("NANORUST_RUST_SRC")
        && !val.is_empty()
    {
        let p = PathBuf::from(val);
        if p.join("core/src/lib.rs").is_file() {
            return Some(p);
        }
        let lib = p.join("library");
        if lib.join("core/src/lib.rs").is_file() {
            return Some(lib);
        }
    }
    for anc in lib_dir.ancestors().take(5) {
        let cand = anc.join("src").join("rust").join("library");
        if cand.join("core/src/lib.rs").is_file() {
            return Some(cand);
        }
    }
    let mut tc_dirs = Vec::new();
    if let Ok(rh) = std::env::var("RUSTUP_HOME")
        && !rh.is_empty()
    {
        tc_dirs.push(PathBuf::from(rh).join("toolchains"));
    }
    if let Ok(home) = std::env::var("HOME") {
        tc_dirs.push(PathBuf::from(home).join(".rustup").join("toolchains"));
    }
    tc_dirs.push(PathBuf::from("/opt/hand-tools/.rustup/toolchains"));
    for tc_dir in tc_dirs {
        if let Ok(entries) = std::fs::read_dir(&tc_dir) {
            let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            dirs.sort();
            for d in dirs.into_iter().rev() {
                let cand = d.join("lib").join("rustlib").join("src").join("rust").join("library");
                if cand.join("core/src/lib.rs").is_file() {
                    return Some(cand);
                }
            }
        }
    }
    None
}

fn find_rlib_in(lib_dir: &Path, krate: &str) -> Option<(PathBuf, String)> {
    let prefix = format!("lib{krate}-");
    let mut matches: Vec<PathBuf> = std::fs::read_dir(lib_dir)
        .ok()?
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with(&prefix) && n.ends_with(".rlib"))
        })
        .collect();
    matches.sort();
    let path = matches.into_iter().next()?;
    let fname = path.file_name()?.to_str()?;
    let hash = fname.strip_prefix(&prefix)?.strip_suffix(".rlib")?.to_string();
    Some((path, hash))
}

fn find_vendor_crate_root(lib_root: &Path, prefix: &str) -> Option<PathBuf> {
    let direct = lib_root.join(prefix).join("src").join("lib.rs");
    if direct.is_file() {
        return Some(direct);
    }
    let vendor = lib_root.join("vendor");
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(vendor)
        .ok()?
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.is_dir() && p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with(prefix)))
        .collect();
    dirs.sort();
    for d in dirs.into_iter().rev() {
        let cand = d.join("src").join("lib.rs");
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn export_one_sysroot_crate(
    crate_name: &str,
    root_path: &Path,
    edition: Edition,
    cfg: &[(String, Option<String>)],
    deps: Vec<&'static [u8]>,
    extern_aliases: &BTreeMap<String, String>,
    rlib_bytes: &[u8],
    extra_rlib_bytes: &[&[u8]],
    inherited_macros: &[(String, String, String)],
    exported_macros_out: &mut Vec<(String, String, String)>,
) -> Result<(Vec<u8>, usize, usize, usize, usize), String> {
    let raw_root = std::fs::read_to_string(root_path).map_err(|e| format!("read {}: {e}", root_path.display()))?;
    let source = nanorust_front::program::normalize_sysroot_source(&raw_root);
    let mut env_vars = BTreeMap::new();
    env_vars.insert("CARGO_PKG_NAME".to_string(), crate_name.to_string());
    env_vars.insert("CARGO_PKG_VERSION".to_string(), "0.0.0".to_string());
    if let Some(dir) = root_path.parent().and_then(|p| p.parent()).and_then(|p| p.to_str()) {
        env_vars.insert("CARGO_MANIFEST_DIR".to_string(), dir.to_string());
    }
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    for (ecrate, emod, etext) in inherited_macros {
        macro_lib.add_crate_source_edition(ecrate, emod, etext, edition);
    }
    let mut raw_sources: Vec<(PathBuf, String)> = Vec::new();
    if let Some(root_dir) = root_path.parent() {
        let mut stack = vec![root_dir.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            paths.sort();
            for p in paths {
                if p.is_dir() {
                    let skip = p
                        .file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| n == "tests" || n == "benches");
                    if !skip {
                        stack.push(p);
                    }
                } else if p.extension().and_then(|e| e.to_str()) == Some("rs")
                    && !p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.contains("tests"))
                    && let Ok(raw_text) = std::fs::read_to_string(&p)
                {
                    let text = nanorust_front::program::normalize_sysroot_source(&raw_text);
                    if text.contains("macro_rules!") {
                        let rel = p.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                        let module = nanorust_syntax::expand::module_of(rel);
                        macro_lib.add_crate_source_edition("crate", &module, &text, edition);
                        macro_lib.add_crate_source_edition("crate", "", &text, edition);
                        macro_lib.add_crate_source_edition(crate_name, &module, &text, edition);
                        exported_macros_out.push((crate_name.to_string(), module, text.clone()));
                    }
                    if p != root_path {
                        raw_sources.push((p, text));
                    }
                }
            }
        }
    }
    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let disk_read = |p: &str| -> Option<Vec<u8>> {
        let bytes = std::fs::read(p).ok()?;
        if p.ends_with(".rs")
            && let Ok(s) = std::str::from_utf8(&bytes)
        {
            return Some(nanorust_front::program::normalize_sysroot_source(s).into_bytes());
        }
        Some(bytes)
    };
    let menv = MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };
    let root_str = root_path.to_string_lossy().into_owned();
    let root_sf = expand_file_with_library(&root_str, &source, edition, true, Some(cfg), &menv, lib_ref);

    let mut preloaded: HashMap<PathBuf, SourceFile> = HashMap::with_capacity(raw_sources.len());
    if !raw_sources.is_empty() {
        let max_workers = nanorust_front::program::max_threads();
        let workers = if raw_sources.len() < 2 || max_workers < 2 {
            1
        } else {
            max_workers.min(raw_sources.len())
        };
        if workers <= 1 {
            for (p, text) in raw_sources {
                let path_str = p.to_string_lossy().into_owned();
                let sf = expand_file_with_library(&path_str, &text, edition, true, Some(cfg), &menv, lib_ref);
                preloaded.insert(p, sf);
            }
        } else {
            let pool_workers =
                nanorust_front::pool::workers_for_cap(raw_sources.len(), nanorust_front::pool::MIN_ITEMS_PER_WORKER_PARSE, workers);
            let mut order: Vec<(usize, usize)> = raw_sources.iter().enumerate().map(|(i, (_, t))| (i, t.len())).collect();
            order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            let next = std::sync::atomic::AtomicUsize::new(0);
            let mut slots: Vec<Option<(PathBuf, SourceFile)>> = (0..raw_sources.len()).map(|_| None).collect();
            let mut results: Vec<Vec<(usize, PathBuf, SourceFile)>> = (0..pool_workers).map(|_| Vec::new()).collect();
            nanorust_front::pool::run_workers_mut(&mut results, |_, out| {
                let mod_read = |p: &str| -> Option<Vec<u8>> {
                    let bytes = std::fs::read(p).ok()?;
                    if p.ends_with(".rs")
                        && let Ok(s) = std::str::from_utf8(&bytes)
                    {
                        return Some(nanorust_front::program::normalize_sysroot_source(s).into_bytes());
                    }
                    Some(bytes)
                };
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
                    let sf = expand_file_with_library(&path_str, text, edition, true, Some(cfg), &mod_env, lib_ref);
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

    let cfg_vec = cfg.to_vec();
    let env_clone = env_vars.clone();
    let mut load = |parent: &str, name: &str, _: &str| -> Option<SourceFile> {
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
            if let Ok(canon) = std::fs::canonicalize(&candidate)
                && let Some(sf) = preloaded.remove(&canon)
            {
                return Some(sf);
            }
            if let Ok(raw_text) = std::fs::read_to_string(&candidate) {
                let text = nanorust_front::program::normalize_sysroot_source(&raw_text);
                let path_str = candidate.to_string_lossy().into_owned();
                let mod_read = |p: &str| -> Option<Vec<u8>> {
                    let bytes = std::fs::read(p).ok()?;
                    if p.ends_with(".rs")
                        && let Ok(s) = std::str::from_utf8(&bytes)
                    {
                        return Some(nanorust_front::program::normalize_sysroot_source(s).into_bytes());
                    }
                    Some(bytes)
                };
                let mod_env = MacroEnv {
                    env: Some(&env_clone),
                    read_file: Some(&mod_read),
                };
                return Some(expand_file_with_library(
                    &path_str,
                    &text,
                    edition,
                    true,
                    Some(&cfg_vec),
                    &mod_env,
                    lib_ref,
                ));
            }
        }
        None
    };

    let config = ColdConfig {
        crate_name: crate_name.to_string(),
        cfg: Some(cfg.to_vec()),
        overflow_checks: true,
        panic_symbols: BTreeMap::new(),
        workspace_deps: Vec::new(),
    };
    let mut built =
        build_crate_signatures_only(root_sf, &mut load, deps, config, extern_aliases).map_err(|e| format!("{crate_name}: {e:?}"))?;
    let defs = built.world.def_kind.len();
    let langs = built.world.lang_items.len();
    let sig_errs = built.signature_errors;
    let nrx_bytes = emit_sysroot_nrx(&mut built, crate_name, rlib_bytes, extra_rlib_bytes);
    let monos = nanorust_export::Record::parse(&nrx_bytes)
        .map(|r| r.rows(nanorust_export::S::MonoDef))
        .unwrap_or(0);
    Ok((nrx_bytes, defs, langs, monos, sig_errs))
}

pub fn export_sysroot_to_dir(lib_dir: &Path, out_dir: &Path, verbose: bool) -> Result<(), String> {
    let lib_dir = lib_dir.to_path_buf();
    let out_dir = out_dir.to_path_buf();
    std::thread::Builder::new()
        .name("export-sysroot".to_string())
        .stack_size(nanorust_front::pool::WORKER_STACK_BYTES_MAX)
        .spawn(move || export_sysroot_to_dir_inner(&lib_dir, &out_dir, verbose))
        .map_err(|e| format!("spawn export-sysroot: {e}"))?
        .join()
        .unwrap_or_else(|_| Err("export-sysroot thread panicked".to_string()))
}

fn export_sysroot_to_dir_inner(lib_dir: &Path, out_dir: &Path, verbose: bool) -> Result<(), String> {
    let t0 = Instant::now();
    let rust_src =
        find_rust_src_library_dir(lib_dir).ok_or_else(|| format!("cannot locate rust-src library dir for {}", lib_dir.display()))?;
    let cfg = default_sysroot_cfg(std::env::consts::OS, std::env::consts::FAMILY, std::env::consts::ARCH);

    let (core_rlib_path, core_hash) =
        find_rlib_in(lib_dir, "core").ok_or_else(|| format!("libcore-*.rlib not found in {}", lib_dir.display()))?;
    let (alloc_rlib_path, alloc_hash) =
        find_rlib_in(lib_dir, "alloc").ok_or_else(|| format!("liballoc-*.rlib not found in {}", lib_dir.display()))?;
    let (std_rlib_path, std_hash) =
        find_rlib_in(lib_dir, "std").ok_or_else(|| format!("libstd-*.rlib not found in {}", lib_dir.display()))?;

    let core_rlib = std::fs::read(&core_rlib_path).map_err(|e| format!("read {}: {e}", core_rlib_path.display()))?;
    let alloc_rlib = std::fs::read(&alloc_rlib_path).map_err(|e| format!("read {}: {e}", alloc_rlib_path.display()))?;
    let std_rlib = std::fs::read(&std_rlib_path).map_err(|e| format!("read {}: {e}", std_rlib_path.display()))?;
    let addr2line_rlib = find_rlib_in(lib_dir, "addr2line")
        .and_then(|(p, _)| std::fs::read(&p).ok())
        .unwrap_or_default();
    let mut core_extra_rlibs: Vec<&[u8]> = vec![&alloc_rlib, &std_rlib];
    if !addr2line_rlib.is_empty() {
        core_extra_rlibs.push(&addr2line_rlib);
    }

    let mut inherited_macros: Vec<(String, String, String)> = Vec::new();
    let mut core_macros = Vec::new();
    let empty_aliases = BTreeMap::new();

    let t_core = Instant::now();
    let (core_nrx, core_defs, core_langs, core_monos, core_errs) = export_one_sysroot_crate(
        "core",
        &rust_src.join("core/src/lib.rs"),
        Edition::E2024,
        &cfg,
        Vec::new(),
        &empty_aliases,
        &core_rlib,
        &core_extra_rlibs,
        &inherited_macros,
        &mut core_macros,
    )?;
    if verbose {
        eprintln!(
            "sysroot core: defs={core_defs} langs={core_langs} monos={core_monos} sig_err={core_errs} bytes={} ({:.1}ms)",
            core_nrx.len(),
            t_core.elapsed().as_secs_f64() * 1e3
        );
    }
    inherited_macros.extend(core_macros);
    let core_static: &'static [u8] = Box::leak(core_nrx.clone().into_boxed_slice());

    let t_alloc = Instant::now();
    let mut alloc_macros = Vec::new();
    let (alloc_nrx, alloc_defs, alloc_langs, alloc_monos, alloc_errs) = export_one_sysroot_crate(
        "alloc",
        &rust_src.join("alloc/src/lib.rs"),
        Edition::E2024,
        &cfg,
        vec![core_static],
        &empty_aliases,
        &alloc_rlib,
        &[],
        &inherited_macros,
        &mut alloc_macros,
    )?;
    if verbose {
        eprintln!(
            "sysroot alloc: defs={alloc_defs} langs={alloc_langs} monos={alloc_monos} sig_err={alloc_errs} bytes={} ({:.1}ms)",
            alloc_nrx.len(),
            t_alloc.elapsed().as_secs_f64() * 1e3
        );
    }
    inherited_macros.extend(alloc_macros);
    let alloc_static: &'static [u8] = Box::leak(alloc_nrx.clone().into_boxed_slice());

    let mut std_deps: Vec<&'static [u8]> = vec![core_static, alloc_static];
    let mut extra_nrx_files: Vec<(String, Vec<u8>)> = Vec::new();

    match nanorust_front::program::export_sysroot_libc_shim(core_static, &cfg) {
        Ok(libc_nrx) => {
            let libc_hash = find_rlib_in(lib_dir, "libc")
                .map(|(_, h)| h)
                .unwrap_or_else(|| "0000000000000000".to_string());
            if verbose {
                eprintln!("sysroot libc: bytes={}", libc_nrx.len());
            }
            let libc_static: &'static [u8] = Box::leak(libc_nrx.clone().into_boxed_slice());
            std_deps.push(libc_static);
            extra_nrx_files.push((format!("libc-{libc_hash}.nrx"), libc_nrx));
        }
        Err(e) => {
            if verbose {
                eprintln!("sysroot libc err: {e}");
            }
        }
    }

    if let Some(hb_root) = find_vendor_crate_root(&rust_src, "hashbrown") {
        let mut hb_cfg = cfg.clone();
        hb_cfg.push(("feature".to_string(), Some("rustc-dep-of-std".to_string())));
        hb_cfg.push(("feature".to_string(), Some("rustc-internal-api".to_string())));
        hb_cfg.push(("feature".to_string(), Some("nightly".to_string())));
        hb_cfg.push(("feature".to_string(), Some("core".to_string())));
        hb_cfg.push(("feature".to_string(), Some("alloc".to_string())));
        let mut hb_macros = Vec::new();
        let (hb_rlib, hb_hash) = match find_rlib_in(lib_dir, "hashbrown") {
            Some((p, h)) => (std::fs::read(&p).unwrap_or_default(), h),
            None => (Vec::new(), "0000000000000000".to_string()),
        };
        if let Ok((hb_nrx, hb_defs, _, hb_monos, hb_errs)) = export_one_sysroot_crate(
            "hashbrown",
            &hb_root,
            Edition::E2024,
            &hb_cfg,
            vec![core_static, alloc_static],
            &empty_aliases,
            &hb_rlib,
            &[],
            &inherited_macros,
            &mut hb_macros,
        ) {
            if verbose {
                eprintln!(
                    "sysroot hashbrown: defs={hb_defs} monos={hb_monos} sig_err={hb_errs} bytes={}",
                    hb_nrx.len()
                );
            }
            let hb_static: &'static [u8] = Box::leak(hb_nrx.clone().into_boxed_slice());
            std_deps.push(hb_static);
            extra_nrx_files.push((format!("hashbrown-{hb_hash}.nrx"), hb_nrx));
        }
    }

    let mut std_aliases = BTreeMap::new();
    std_aliases.insert("alloc_crate".to_string(), "alloc".to_string());
    let t_std = Instant::now();
    let mut std_macros = Vec::new();
    let (std_nrx, std_defs, std_langs, std_monos, std_errs) = export_one_sysroot_crate(
        "std",
        &rust_src.join("std/src/lib.rs"),
        Edition::E2024,
        &cfg,
        std_deps,
        &std_aliases,
        &std_rlib,
        &[&alloc_rlib],
        &inherited_macros,
        &mut std_macros,
    )?;
    if verbose {
        eprintln!(
            "sysroot std: defs={std_defs} langs={std_langs} monos={std_monos} sig_err={std_errs} bytes={} ({:.1}ms) total={:.1}ms",
            std_nrx.len(),
            t_std.elapsed().as_secs_f64() * 1e3,
            t0.elapsed().as_secs_f64() * 1e3
        );
    }

    let parent = out_dir.parent().unwrap_or_else(|| Path::new("."));
    std::fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    let tmp_dir = parent.join(format!(
        ".{}.tmp.{}",
        out_dir.file_name().and_then(|n| n.to_str()).unwrap_or("sysroot"),
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).map_err(|e| format!("mkdir {}: {e}", tmp_dir.display()))?;
    std::fs::write(tmp_dir.join(format!("core-{core_hash}.nrx")), &core_nrx).map_err(|e| format!("write core.nrx: {e}"))?;
    std::fs::write(tmp_dir.join(format!("alloc-{alloc_hash}.nrx")), &alloc_nrx).map_err(|e| format!("write alloc.nrx: {e}"))?;
    std::fs::write(tmp_dir.join(format!("std-{std_hash}.nrx")), &std_nrx).map_err(|e| format!("write std.nrx: {e}"))?;
    for (fname, bytes) in extra_nrx_files {
        std::fs::write(tmp_dir.join(fname), &bytes).map_err(|e| format!("write extra nrx: {e}"))?;
    }
    if out_dir.exists() {
        let _ = std::fs::remove_dir_all(out_dir);
    }
    if std::fs::rename(&tmp_dir, out_dir).is_err() && !out_dir.exists() {
        return Err(format!("rename {} -> {} failed", tmp_dir.display(), out_dir.display()));
    }
    let _ = std::fs::remove_dir_all(&tmp_dir);
    Ok(())
}
