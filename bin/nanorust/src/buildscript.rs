use crate::config::Config;
use crate::store::{Store, StoreError, append_line, io_at, replace_bytes, temporary_name, write_atomic};
use crate::toolchain;
use crate::wrapper::{Machine, cargo_home, find_upwards, workspace_root};
use nanorust::derive::{self, Directives};
use nanorust::key::{self, Manifest, ScriptFile, ScriptRun};
use nanorust::relocate::{self, Anchors};
use nanorust::roots::{Root, Roots, plain};
use nanorust::sha256::Digest;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Instant, SystemTime};

pub const REAL_SUFFIX: &str = ".nanorust-real";
pub const REAL_DIRECTORY: &str = ".nanorust-real";
pub const DIGEST_SUFFIX: &str = ".nanorust-digest";
pub const OUT_FILES_MAX: usize = 20000;
pub const RECORD_THREADS_MAX: usize = 256;
pub const DETACHED_SCRIPT_BYTES_MIN: u64 = 256 * 1024;
pub const DETACHED_SCRIPT_FILES_MIN: usize = 16;
pub const DETACHED_WATCH_FILES_MIN: usize = 32;
pub const DETACHED_WATCH_BYTES_MIN: u64 = 256 * 1024;

fn quote(text: &str) -> String {
    format!("'{}'", text.replace('\'', "'\\''"))
}

fn ensure_generic_launcher(text: &str) -> std::io::Result<PathBuf> {
    let sha = nanorust::sha256::digest(text.as_bytes()).hex();
    let dir = crate::config::nanorust_home().join("launchers");
    let path = dir.join(sha);
    if path.is_file() {
        return Ok(path);
    }
    fs::create_dir_all(&dir)?;
    let tmp = dir.join(temporary_name("launcher"));
    fs::write(&tmp, text)?;
    fs::set_permissions(&tmp, fs::Permissions::from_mode(0o755))?;
    match fs::hard_link(&tmp, &path) {
        Ok(()) => {
            let _ = fs::remove_file(&tmp);
        }
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
            let _ = fs::remove_file(&tmp);
        }
        Err(_) => {
            fs::rename(&tmp, &path)?;
        }
    }
    Ok(path)
}

pub fn install_launcher(script: &Path, program: Option<&Digest>) -> std::io::Result<()> {
    let program = program.map_or_else(|| "-".to_string(), Digest::hex);
    let exe = std::env::current_exe()?;
    let parent = script.parent().expect("build script has a directory");
    let name = script.file_name().expect("build script has a file name");
    let hidden = parent.join(REAL_DIRECTORY);
    fs::create_dir_all(&hidden)?;
    let real = hidden.join(name);
    fs::rename(script, &real)?;
    let Some(exe) = exe.to_str() else {
        return fs::rename(&real, script);
    };
    let text = format!(
        "#!/bin/sh\ncase \"$0\" in\n*\x2f*) dir=${{0%\x2f*}}; name=${{0##*\x2f}} ;;\n*) dir=.; name=$0 ;;\nesac\nreal=\"$dir/{REAL_DIRECTORY}/$name\"\ndigest=\"\"\n[ -r \"$0{DIGEST_SUFFIX}\" ] && IFS= read -r digest < \"$0{DIGEST_SUFFIX}\"\n[ -x {exe} ] && [ -n \"$digest\" ] && exec {exe} __run-build-script \"$real\" \"$digest\" \"$@\"\nexec \"$real\" \"$@\"\n",
        exe = quote(exe),
    );
    let mut sidecar = script.as_os_str().to_os_string();
    sidecar.push(DIGEST_SUFFIX);
    let sidecar = PathBuf::from(sidecar);
    let sidecar_tmp = parent.join(temporary_name("digest"));
    fs::write(&sidecar_tmp, format!("{program}\n"))?;
    fs::rename(&sidecar_tmp, &sidecar)?;
    let temporary = parent.join(temporary_name("launcher"));
    let linked = match ensure_generic_launcher(&text) {
        Ok(generic) => fs::hard_link(&generic, &temporary).is_ok(),
        Err(_) => false,
    };
    if !linked {
        fs::write(&temporary, &text)?;
        fs::set_permissions(&temporary, fs::Permissions::from_mode(0o755))?;
    }
    fs::rename(&temporary, script)
}

fn launcher_of(real: &Path) -> Option<PathBuf> {
    if let Some(text) = real.to_str().and_then(|text| text.strip_suffix(REAL_SUFFIX)) {
        return Some(PathBuf::from(text));
    }
    let hidden = real.parent()?;
    if hidden.file_name()? != REAL_DIRECTORY {
        return None;
    }
    Some(hidden.parent()?.join(real.file_name()?))
}

fn prefix_flags(roots: Option<&Roots>) -> Vec<String> {
    if !cfg!(target_os = "linux") {
        return Vec::new();
    }
    let Some(roots) = roots else {
        return Vec::new();
    };
    let mut flags = Vec::new();
    for (root, remapped) in [
        (Root::Target, crate::wrapper::REMAPPED_TARGET),
        (Root::Ws, crate::wrapper::REMAPPED_WS),
    ] {
        if let Some(path) = roots.get(root)
            && !path.is_empty()
            && !path.bytes().any(|byte| byte.is_ascii_whitespace() || byte == b'=')
        {
            flags.push(format!("-ffile-prefix-map={path}={remapped}"));
        }
    }
    flags
}

fn rust_remap_flags(roots: Option<&Roots>) -> Vec<String> {
    let Some(roots) = roots else {
        return Vec::new();
    };
    let mut flags = Vec::new();
    for (root, remapped) in [
        (Root::Target, crate::wrapper::REMAPPED_TARGET),
        (Root::Ws, crate::wrapper::REMAPPED_WS),
    ] {
        if let Some(path) = roots.get(root)
            && !path.is_empty()
            && !path.bytes().any(|byte| byte.is_ascii_whitespace() || byte == b'=')
        {
            flags.push(format!("--remap-path-prefix={path}={remapped}"));
        }
    }
    flags
}

fn run_real(real: &str, args: &[String], roots: Option<&Roots>, rewrite: Option<(&str, &str)>) -> std::io::Result<(i32, Vec<u8>, Vec<u8>)> {
    let real = Path::new(real);
    let name = launcher_of(real).unwrap_or_else(|| real.to_path_buf());
    run_teed(real, &name, args, roots, rewrite, false, false)
}

fn run_real_sync(
    real: &str,
    args: &[String],
    roots: Option<&Roots>,
    rewrite: Option<(&str, &str)>,
) -> std::io::Result<(i32, Vec<u8>, Vec<u8>)> {
    let real = Path::new(real);
    let name = launcher_of(real).unwrap_or_else(|| real.to_path_buf());
    run_teed(real, &name, args, roots, rewrite, true, false)
}

fn run_real_sync_quiet(
    real: &str,
    args: &[String],
    roots: Option<&Roots>,
    rewrite: Option<(&str, &str)>,
) -> std::io::Result<(i32, Vec<u8>, Vec<u8>)> {
    let real = Path::new(real);
    let name = launcher_of(real).unwrap_or_else(|| real.to_path_buf());
    run_teed(real, &name, args, roots, rewrite, true, true)
}

fn exec_real(real: &str, args: &[String]) -> i32 {
    match run_real(real, args, None, None) {
        Ok((code, stdout, _)) => {
            let native_pipeline = std::env::var("NANORUST_NATIVE_PENDING").is_ok_and(|value| value == "1");
            if code == 0
                && native_pipeline
                && let Ok(out_dir) = std::env::var("OUT_DIR")
                && !out_dir.is_empty()
            {
                let out_path = Path::new(&out_dir);
                if has_pending(out_path) || has_failed(out_path) || missing_static_lib(&stdout, out_path).is_some() {
                    wait_pending(out_path, None);
                    if (has_failed(out_path) || missing_static_lib(&stdout, out_path).is_some())
                        && !nanorust_sim_core::armed(nanorust_sim_core::Canary::NativeLateFailureSkipsRerun)
                    {
                        clear_native_markers(out_path);
                        return match run_real_sync(real, args, None, None) {
                            Ok((sync_code, _, _)) => sync_code,
                            Err(error) => {
                                eprintln!("nanorust: cannot re-run build script {real} synchronously: {error}");
                                1
                            }
                        };
                    }
                }
            }
            code
        }
        Err(error) => {
            eprintln!("nanorust: cannot run build script {real}: {error}");
            1
        }
    }
}

struct Context {
    store: Store,
    roots: Roots,
    anchors: Anchors,
    package: String,
    out_dir: String,
    pre_key: Digest,
}

fn prepare(config: &Config, program: &Digest) -> Result<Context, String> {
    prepare_with(config, program, false)
}

fn prepare_with(config: &Config, program: &Digest, existing_only: bool) -> Result<Context, String> {
    let root = config.store.as_ref().ok_or("store disabled")?;
    let store = if existing_only {
        Store::open_existing(root).map_err(|error| error.to_string())?
    } else {
        Store::open(root).map_err(|error| error.to_string())?
    };
    let package = std::env::current_dir()
        .map_err(|error| error.to_string())?
        .to_str()
        .ok_or("package directory is not UTF-8")?
        .to_string();
    let out_dir = std::env::var("OUT_DIR").map_err(|_| "no OUT_DIR")?;
    let rustc = std::env::var("RUSTC").map_err(|_| "no RUSTC")?;
    let toolchain = toolchain::identify(&config.home, Path::new(&rustc)).map_err(|error| error.to_string())?;
    let cargo_home = plain(&cargo_home());
    let mut given: Vec<(Root, String)> = Vec::new();
    let ws = match std::env::var("NANORUST_WS") {
        Ok(ws) if !ws.is_empty() => Some(ws),
        _ => workspace_root(Path::new(&package), &cargo_home),
    };
    if let Some(ws) = ws {
        given.push((Root::Ws, plain(&ws)));
    }
    let target = find_upwards(Path::new(&out_dir), "CACHEDIR.TAG").ok_or("no CACHEDIR.TAG above OUT_DIR")?;
    given.push((Root::Target, plain(target.to_str().ok_or("target directory is not UTF-8")?)));
    given.push((Root::CargoHome, cargo_home));
    given.push((Root::Sysroot, plain(&toolchain.sysroot)));
    given.push((Root::Home, plain(config.home.to_str().ok_or("NANORUST_HOME is not UTF-8")?)));
    let roots = relocate::script_roots(&given).map_err(|error| error.to_string())?;
    let anchors = Anchors::new(&roots, Some(&out_dir));

    let env = derive::script_env(&roots, &Machine::plain(&store));
    let pre_key = key::script_key(&toolchain.version, program, &env);
    if let Ok(directory) = std::env::var("NANORUST_DEBUG_KEYS") {
        let mut text = format!(
            "program {}
",
            program.hex()
        );
        for (name, value) in &env {
            text.push_str(&format!(
                "{name}={value}
"
            ));
        }
        let name = std::env::var("CARGO_PKG_NAME").unwrap_or_default();
        let _ = write_atomic(
            &Path::new(&directory).join(format!("{name}-{}", std::process::id())),
            text.as_bytes(),
            0o644,
        );
    }
    Ok(Context {
        store,
        roots,
        anchors,
        package,
        out_dir,
        pre_key,
    })
}

fn lookup(context: &Context) -> Option<ScriptRun> {
    if let Some(run) = lookup_local(context) {
        return Some(run);
    }
    let mirror = crate::mirror::from_env(&crate::config::nanorust_home())?;
    lookup_remote(context, &mirror)
}

fn lookup_remote(context: &Context, mirror: &crate::mirror::Mirror) -> Option<ScriptRun> {
    let pulled = mirror.pull_manifests(&context.store, &context.pre_key).ok()?;
    let run = if pulled > 0 { lookup_local(context)? } else { return None };
    let blobs: Vec<_> = run.files.iter().map(|file| file.digest).collect();
    mirror.pull_blobs(&context.store, &context.pre_key, &blobs).ok()?;
    Some(run)
}

fn lookup_local(context: &Context) -> Option<ScriptRun> {
    let machine = Machine::plain(&context.store);
    for (manifest_digest, path) in context.store.manifests(&context.pre_key) {
        let Ok(manifest) = context.store.read_manifest(&path) else {
            continue;
        };
        if manifest.digest() != manifest_digest || !derive::matches(&manifest, &context.roots, &context.package, &machine) {
            continue;
        }
        let action = context.store.layout.action(&key::action_key(&context.pre_key, &manifest_digest));
        if let Some(run) = fs::read(&action).ok().and_then(|bytes| ScriptRun::decode(&bytes).ok()) {
            if let Ok(file) = fs::File::open(&action) {
                let _ = file.set_modified(SystemTime::now());
            }
            return Some(run);
        }
    }
    None
}

fn restore(context: &Context, run: &ScriptRun) -> Result<(Vec<u8>, Vec<u8>), String> {
    for file in &run.files {
        if !context.store.has_blob(&file.digest) {
            return Err(format!("blob {} missing", file.digest));
        }
    }
    let out_dir = Path::new(&context.out_dir);
    for directory in &run.directories {
        let path = out_dir.join(directory);
        fs::create_dir_all(&path).map_err(|error| io_at(&path)(error).to_string())?;
    }
    let mut created_dirs = std::collections::BTreeSet::new();
    for file in &run.files {
        let path = out_dir.join(&file.path);
        let parent = path.parent().expect("output file has a parent");
        if created_dirs.insert(parent.to_path_buf()) {
            fs::create_dir_all(parent).map_err(|error| io_at(parent)(error).to_string())?;
        }
    }
    let restore_one = |file: &ScriptFile| -> Result<(), String> {
        let path = out_dir.join(&file.path);
        if file.relocated {
            let text = String::from_utf8(context.store.read_blob(&file.digest).map_err(|error| error.to_string())?)
                .map_err(|_| "relocated file is not UTF-8")?;
            let text = context.anchors.expand(&text).map_err(|error| format!("{} {error}", file.path))?;
            write_atomic(&path, text.as_bytes(), if file.executable { 0o755 } else { 0o644 }).map_err(|error| error.to_string())?;
        } else {
            context
                .store
                .restore_blob(&file.digest, file.bytes, &path, file.executable)
                .map_err(|error| error.to_string())?;
        }
        Ok(())
    };
    let workers = crate::noop::max_workers().min(RECORD_THREADS_MAX).min(run.files.len());
    if workers <= 1 || run.files.len() < 8 {
        for file in &run.files {
            restore_one(file)?;
        }
    } else {
        let next = AtomicUsize::new(0);
        let failed = AtomicBool::new(false);
        let first_error: Mutex<Option<String>> = Mutex::new(None);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                let next = &next;
                let failed = &failed;
                let first_error = &first_error;
                let files = &run.files;
                let restore_one = &restore_one;
                scope.spawn(move || {
                    while !failed.load(Ordering::Relaxed) {
                        let index = next.fetch_add(1, Ordering::Relaxed);
                        let Some(file) = files.get(index) else { break };
                        if let Err(error) = restore_one(file) {
                            failed.store(true, Ordering::Relaxed);
                            let mut guard = first_error.lock().unwrap_or_else(|e| e.into_inner());
                            if guard.is_none() {
                                *guard = Some(error);
                            }
                            break;
                        }
                    }
                });
            }
        });
        if let Some(error) = first_error.into_inner().unwrap_or_else(|e| e.into_inner()) {
            return Err(error);
        }
    }
    let expand = |bytes: &[u8]| -> Result<Vec<u8>, String> {
        let text = std::str::from_utf8(bytes).map_err(|_| "stored output is not UTF-8")?;
        Ok(context
            .anchors
            .expand(text)
            .map_err(|error| format!("output {error}"))?
            .into_bytes())
    };
    let stdout = expand(&run.stdout)?;
    let stderr = expand(&run.stderr)?;
    if let Some(missing) = missing_static_lib(&stdout, Path::new(&context.out_dir)) {
        return Err(format!("restored OUT_DIR missing static library {missing}"));
    }
    Ok((stdout, stderr))
}

fn walk_out_dir(root: &Path, relative: &str, directories: &mut Vec<String>, files: &mut Vec<String>) -> Result<(), String> {
    let directory = if relative.is_empty() {
        root.to_path_buf()
    } else {
        root.join(relative)
    };
    let entries = fs::read_dir(&directory).map_err(|error| io_at(&directory)(error).to_string())?;
    let mut names: Vec<String> = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|error| error.to_string())?;
        names.push(entry.file_name().into_string().map_err(|_| "file name in OUT_DIR is not UTF-8")?);
    }
    names.sort();
    for name in names {
        if name.ends_with(crate::native::FAILED) {
            return Err(format!("OUT_DIR holds failed native marker {name}"));
        }
        if is_native_transient(&name) {
            continue;
        }
        let path = if relative.is_empty() {
            name.clone()
        } else {
            format!("{relative}/{name}")
        };
        if name.contains('\n') {
            return Err("file name in OUT_DIR has a newline".to_string());
        }
        let metadata = fs::symlink_metadata(root.join(&path)).map_err(|error| error.to_string())?;
        if metadata.file_type().is_symlink() {
            return Err(format!("OUT_DIR holds a symlink {path}"));
        }
        if metadata.is_dir() {
            directories.push(path.clone());
            walk_out_dir(root, &path, directories, files)?;
        } else if metadata.is_file() {
            files.push(path);
        } else {
            return Err(format!("OUT_DIR holds a special file {path}"));
        }
        if files.len() + directories.len() > OUT_FILES_MAX {
            return Err(format!("OUT_DIR holds over {OUT_FILES_MAX} entries"));
        }
    }
    Ok(())
}

fn is_native_transient(name: &str) -> bool {
    crate::native::is_transient_name(name)
}

fn missing_static_lib(stdout: &[u8], out_dir: &Path) -> Option<String> {
    let Ok(text) = std::str::from_utf8(stdout) else {
        return None;
    };
    let out_canon = fs::canonicalize(out_dir).ok();
    let mut search_dirs: Vec<PathBuf> = Vec::new();
    let mut external_search = false;
    let mut static_libs: Vec<String> = Vec::new();
    for raw in text.lines() {
        let line = raw.trim();
        let directive = line.strip_prefix("cargo::").or_else(|| line.strip_prefix("cargo:")).unwrap_or("");
        if let Some(rest) = directive.strip_prefix("rustc-link-search=") {
            let path_text = rest
                .strip_prefix("native=")
                .or_else(|| rest.strip_prefix("all="))
                .unwrap_or_else(|| if rest.contains('=') { "" } else { rest });
            if path_text.is_empty() {
                continue;
            }
            let dir = PathBuf::from(path_text);
            let inside = dir.starts_with(out_dir)
                || out_canon
                    .as_ref()
                    .is_some_and(|canon| fs::canonicalize(&dir).is_ok_and(|c| c.starts_with(canon)));
            if inside {
                search_dirs.push(dir);
            } else {
                external_search = true;
            }
        } else if let Some(rest) = directive.strip_prefix("rustc-link-lib=") {
            let spec = rest
                .strip_prefix("static=")
                .or_else(|| rest.strip_prefix("static:").and_then(|s| s.split_once('=').map(|(_, rhs)| rhs)));
            if let Some(spec) = spec {
                let name = spec.split(':').next().unwrap_or(spec).trim();
                if !name.is_empty() {
                    static_libs.push(name.to_string());
                }
            }
        }
    }
    if search_dirs.is_empty() || static_libs.is_empty() || external_search {
        return None;
    }
    for name in static_libs {
        let unix_name = format!("lib{name}.a");
        let win_name = format!("{name}.lib");
        let present = search_dirs.iter().any(|dir| {
            fs::metadata(dir.join(&unix_name)).is_ok_and(|m| m.is_file() && m.len() > 0)
                || fs::metadata(dir.join(&win_name)).is_ok_and(|m| m.is_file() && m.len() > 0)
        });
        if !present {
            return Some(name);
        }
    }
    None
}

fn record(context: &Context, stdout: &[u8], stderr: &[u8], started: SystemTime) -> Result<String, String> {
    let out_dir = Path::new(&context.out_dir);
    if has_failed(out_dir) {
        return Err("OUT_DIR holds failed native marker".to_string());
    }
    if let Some(missing) = missing_static_lib(stdout, out_dir) {
        return Err(format!("OUT_DIR missing static library {missing}"));
    }
    let mut directories = Vec::new();
    let mut names = Vec::new();
    walk_out_dir(out_dir, "", &mut directories, &mut names)?;
    let ws_rewrite = context
        .roots
        .get(Root::Ws)
        .filter(|ws| context.store.ws_alias_allowed(ws, context.roots.get(Root::Target)))
        .map(|ws| (context.store.ws_alias_path(ws), ws.to_string()));
    let threads = if names.len() >= 16 {
        crate::noop::max_workers().min(RECORD_THREADS_MAX).min(names.len())
    } else {
        1
    };
    let next = AtomicUsize::new(0);
    let aborted = AtomicBool::new(false);
    let first_error: Mutex<Option<String>> = Mutex::new(None);
    let (mut ordered_files, held) = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let (names, next, aborted, first_error, ws_rewrite) = (&names, &next, &aborted, &first_error, &ws_rewrite);
            handles.push(scope.spawn(move || {
                let mut local_files: Vec<(usize, ScriptFile)> = Vec::new();
                let mut local_held = [false; Root::COUNT];
                loop {
                    if aborted.load(Ordering::Relaxed) || !context.store.root_intact() {
                        break;
                    }
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    let Some(name) = names.get(idx) else {
                        break;
                    };
                    let path = out_dir.join(name);
                    let metadata = match fs::metadata(&path) {
                        Ok(metadata) => metadata,
                        Err(error) => {
                            aborted.store(true, Ordering::Relaxed);
                            if let Ok(mut slot) = first_error.lock()
                                && slot.is_none()
                            {
                                *slot = Some(io_at(&path)(error).to_string());
                            }
                            break;
                        }
                    };
                    let executable = metadata.permissions().mode() & 0o111 != 0;
                    let bytes = match fs::read(&path) {
                        Ok(bytes) => bytes,
                        Err(error) => {
                            aborted.store(true, Ordering::Relaxed);
                            if let Ok(mut slot) = first_error.lock()
                                && slot.is_none()
                            {
                                *slot = Some(io_at(&path)(error).to_string());
                            }
                            break;
                        }
                    };
                    let relocated = std::str::from_utf8(&bytes).ok().and_then(|text| {
                        let owned;
                        let text = match ws_rewrite {
                            Some((alias, ws)) if text.contains(alias.as_str()) => {
                                owned = text.replace(alias.as_str(), ws.as_str());
                                owned.as_str()
                            }
                            _ => text,
                        };
                        context.anchors.tokenize(text).ok()
                    });
                    let file = match relocated {
                        Some(text) => match context.store.put_blob(text.as_bytes()) {
                            Ok(digest) => ScriptFile {
                                path: name.clone(),
                                digest,
                                bytes: text.len() as u64,
                                executable,
                                relocated: true,
                            },
                            Err(error) => {
                                aborted.store(true, Ordering::Relaxed);
                                if let Ok(mut slot) = first_error.lock()
                                    && slot.is_none()
                                {
                                    *slot = Some(error.to_string());
                                }
                                break;
                            }
                        },
                        None => {
                            context.roots.held_in(&bytes, &mut local_held);
                            match context.store.put_blob(&bytes) {
                                Ok(digest) => ScriptFile {
                                    path: name.clone(),
                                    digest,
                                    bytes: bytes.len() as u64,
                                    executable,
                                    relocated: false,
                                },
                                Err(error) => {
                                    aborted.store(true, Ordering::Relaxed);
                                    if let Ok(mut slot) = first_error.lock()
                                        && slot.is_none()
                                    {
                                        *slot = Some(error.to_string());
                                    }
                                    break;
                                }
                            }
                        }
                    };
                    local_files.push((idx, file));
                }
                (local_files, local_held)
            }));
        }
        let mut all = Vec::with_capacity(names.len());
        let mut merged_held = [false; Root::COUNT];
        for handle in handles {
            if let Ok((part, part_held)) = handle.join() {
                all.extend(part);
                for slot in 0..Root::COUNT {
                    merged_held[slot] |= part_held[slot];
                }
            }
        }
        (all, merged_held)
    });
    if let Ok(mut slot) = first_error.lock()
        && let Some(error) = slot.take()
    {
        return Err(error);
    }
    if !context.store.root_intact() {
        return Err("store removed".to_string());
    }
    ordered_files.sort_by_key(|(idx, _)| *idx);
    let files: Vec<ScriptFile> = ordered_files.into_iter().map(|(_, file)| file).collect();
    let stdout_text = std::str::from_utf8(stdout).map_err(|_| "build script stdout is not UTF-8")?;
    let stderr_text = std::str::from_utf8(stderr).map_err(|_| "build script stderr is not UTF-8")?;
    let found: Directives = derive::directives(stdout_text);
    let started_nanos = started
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos() as i128);
    let manifest: Manifest = derive::script_manifest(
        &found,
        &context.roots,
        &context.package,
        &held,
        started_nanos,
        &Machine::plain(&context.store),
    )?;
    let run = ScriptRun {
        directories,
        files,
        stdout: context
            .anchors
            .tokenize(stdout_text)
            .map_err(|error| format!("stdout {error}"))?
            .into_bytes(),
        stderr: context
            .anchors
            .tokenize(stderr_text)
            .map_err(|error| format!("stderr {error}"))?
            .into_bytes(),
    };
    let manifest_digest = manifest.digest();
    let action = context.store.layout.action(&key::action_key(&context.pre_key, &manifest_digest));
    context
        .store
        .write_atomic_checked(&action, &run.encode(), 0o444)
        .map_err(|error: StoreError| error.to_string())?;
    context
        .store
        .write_manifest(&context.pre_key, &manifest)
        .map_err(|error| error.to_string())?;
    crate::mirror::spawn_push(&context.pre_key, &manifest_digest);
    let pins: Vec<&str> = manifest.pins.iter().map(|(root, _)| root.name()).collect();
    let watched = if found.changed.is_empty() {
        "package".to_string()
    } else {
        format!("{} paths", found.changed.len())
    };
    Ok(if pins.is_empty() {
        format!("watches {watched}")
    } else {
        format!("watches {watched} pinned={}", pins.join(","))
    })
}

fn on_path(program: &str) -> bool {
    let Some(path) = std::env::var_os("PATH") else {
        return false;
    };
    std::env::split_paths(&path).any(|directory| directory.join(program).is_file())
}

fn configure_c_compiler(command: &mut Command) {
    if std::env::var("CMAKE_BUILD_PARALLEL_LEVEL")
        .ok()
        .filter(|value| !value.is_empty())
        .is_none()
        && let Ok(jobs) = std::env::var("NUM_JOBS")
        && !jobs.is_empty()
    {
        command.env("CMAKE_BUILD_PARALLEL_LEVEL", jobs);
    }
    if !cfg!(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu")) {
        return;
    }
    if std::env::var("NANORUST_CLANG_CC").is_ok_and(|value| value == "0") {
        return;
    }
    let host = std::env::var("HOST").ok().filter(|value| !value.is_empty());
    let target = std::env::var("TARGET").ok().filter(|value| !value.is_empty());
    if let (Some(host), Some(target)) = (&host, &target)
        && host != target
    {
        return;
    }
    let cc_env = std::env::var("CC").ok().filter(|value| !value.is_empty());
    let cxx_env = std::env::var("CXX").ok().filter(|value| !value.is_empty());
    let cc_is_nanorust = cc_env
        .as_deref()
        .is_some_and(|value| value.ends_with("/nanorust-cc") || value == "nanorust-cc");
    let cxx_is_nanorust = cxx_env
        .as_deref()
        .is_some_and(|value| value.ends_with("/nanorust-c++") || value == "nanorust-c++");
    if (cc_env.is_some() && !cc_is_nanorust) || (cxx_env.is_some() && !cxx_is_nanorust) {
        return;
    }
    if !on_path("clang") || !on_path("clang++") {
        return;
    }
    if std::env::var("NANORUST_REAL_CC").ok().filter(|value| !value.is_empty()).is_none() {
        command.env("NANORUST_REAL_CC", "clang");
    }
    if std::env::var("NANORUST_REAL_CXX").ok().filter(|value| !value.is_empty()).is_none() {
        command.env("NANORUST_REAL_CXX", "clang++");
    }
    if let Some(target) = target {
        let under = target.replace('-', "_");
        let cc_target = format!("CC_{under}");
        let cc_dash = format!("CC_{target}");
        if std::env::var(&cc_target).ok().filter(|v| !v.is_empty()).is_none()
            && std::env::var(&cc_dash).ok().filter(|v| !v.is_empty()).is_none()
            && std::env::var("TARGET_CC").ok().filter(|v| !v.is_empty()).is_none()
        {
            command.env(&cc_target, cc_env.as_deref().unwrap_or("clang"));
        }
        let cxx_target = format!("CXX_{under}");
        let cxx_dash = format!("CXX_{target}");
        if std::env::var(&cxx_target).ok().filter(|v| !v.is_empty()).is_none()
            && std::env::var(&cxx_dash).ok().filter(|v| !v.is_empty()).is_none()
            && std::env::var("TARGET_CXX").ok().filter(|v| !v.is_empty()).is_none()
        {
            command.env(&cxx_target, cxx_env.as_deref().unwrap_or("clang++"));
        }
    }
}

struct OutDirScan {
    has_pending: bool,
    has_failed: bool,
    bytes: u64,
    files: usize,
}

fn scan_out_dir(directory: &Path) -> OutDirScan {
    let mut scan = OutDirScan {
        has_pending: false,
        has_failed: false,
        bytes: 0,
        files: 0,
    };
    let mut stack = vec![directory.to_path_buf()];
    while let Some(current) = stack.pop() {
        let Ok(entries) = fs::read_dir(&current) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let name = entry.file_name();
            let text = name.to_string_lossy();
            if text.ends_with(crate::native::PENDING) || text.ends_with(crate::native::COMPILING) {
                scan.has_pending = true;
                continue;
            }
            if text.ends_with(crate::native::FAILED) {
                scan.has_failed = true;
                continue;
            }
            if is_native_transient(&text) || text.ends_with(crate::native::FINALIZING) {
                continue;
            }
            let Ok(meta) = entry.metadata() else { continue };
            if meta.is_dir() {
                stack.push(entry.path());
            } else if meta.is_file() {
                scan.files = scan.files.saturating_add(1);
                scan.bytes = scan.bytes.saturating_add(meta.len());
            }
        }
    }
    scan
}

fn watched_input_exceeds_sync_budget(stdout: &[u8], package: &Path) -> bool {
    let Ok(text) = std::str::from_utf8(stdout) else {
        return false;
    };
    let found = derive::directives(text);
    let mut stack: Vec<PathBuf> = if found.changed.is_empty() {
        vec![package.to_path_buf()]
    } else {
        found
            .changed
            .iter()
            .map(|entry| {
                let path = Path::new(entry);
                if path.is_absolute() {
                    path.to_path_buf()
                } else {
                    package.join(path)
                }
            })
            .collect()
    };
    let mut files = 0usize;
    let mut bytes = 0u64;
    while let Some(current) = stack.pop() {
        let Ok(meta) = fs::symlink_metadata(&current) else { continue };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            if let Some(name) = current.file_name().and_then(|n| n.to_str())
                && matches!(name, ".git" | "target")
            {
                continue;
            }
            let Ok(entries) = fs::read_dir(&current) else { continue };
            for entry in entries.filter_map(Result::ok) {
                stack.push(entry.path());
            }
        } else if meta.is_file() {
            files += 1;
            bytes = bytes.saturating_add(meta.len());
            if files >= DETACHED_WATCH_FILES_MIN || bytes >= DETACHED_WATCH_BYTES_MIN {
                return true;
            }
        }
    }
    false
}

fn run_teed(
    program: &Path,
    name: &Path,
    args: &[String],
    roots: Option<&Roots>,
    rewrite: Option<(&str, &str)>,
    synchronous_native: bool,
    quiet: bool,
) -> std::io::Result<(i32, Vec<u8>, Vec<u8>)> {
    use std::os::unix::process::CommandExt;
    let mut command = Command::new(program);
    command.arg0(name).args(args).stdout(Stdio::piped()).stderr(Stdio::piped());
    let extra = prefix_flags(roots);
    if !extra.is_empty() {
        let joined = extra.join(" ");
        for variable in ["CFLAGS", "CXXFLAGS"] {
            let existing = std::env::var(variable).unwrap_or_default();
            if existing.contains("-ffile-prefix-map") {
                continue;
            }
            let updated = if existing.trim().is_empty() {
                joined.clone()
            } else {
                format!("{existing} {joined}")
            };
            command.env(variable, updated);
        }
    }
    let remap = rust_remap_flags(roots);
    if !remap.is_empty() {
        let existing = std::env::var("RUSTFLAGS").unwrap_or_default();
        if !existing.contains("--remap-path-prefix") {
            let joined = remap.join(" ");
            let updated = if existing.trim().is_empty() {
                joined
            } else {
                format!("{existing} {joined}")
            };
            command.env("RUSTFLAGS", updated);
        }
    }
    if synchronous_native {
        let real_cc = std::env::var("NANORUST_REAL_CC")
            .ok()
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| "cc".to_string());
        let real_cxx = std::env::var("NANORUST_REAL_CXX")
            .ok()
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| "c++".to_string());
        let real_ar = std::env::var("NANORUST_REAL_AR")
            .ok()
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| "ar".to_string());
        command
            .env("CC", &real_cc)
            .env("CXX", &real_cxx)
            .env("AR", &real_ar)
            .env("NANORUST_NATIVE_BG", "0")
            .env("NANORUST_NATIVE_PIPELINE", "0")
            .env_remove("NANORUST_NATIVE_PENDING");
        if let Ok(target) = std::env::var("TARGET")
            && !target.is_empty()
        {
            let under = target.replace('-', "_");
            command
                .env(format!("CC_{under}"), &real_cc)
                .env(format!("CXX_{under}"), &real_cxx)
                .env(format!("AR_{under}"), &real_ar);
        }
    } else {
        configure_c_compiler(&mut command);
    }
    let mut child = command.spawn()?;
    let err_rewrite = rewrite.map(|(from, to)| (from.as_bytes().to_vec(), to.as_bytes().to_vec()));
    let child_err = child.stderr.take().expect("piped stderr");
    let err_thread = std::thread::spawn(move || {
        let mut reader = BufReader::new(child_err);
        let mut all = Vec::new();
        let mut line = Vec::new();
        loop {
            line.clear();
            match reader.read_until(b'\n', &mut line) {
                Ok(0) | Err(_) => break,
                Ok(_) => {}
            }
            let chunk = match &err_rewrite {
                Some((from, to)) => replace_bytes(&line, from, to),
                None => line.clone(),
            };
            if !quiet {
                let _ = std::io::stderr().write_all(&chunk);
            }
            all.extend_from_slice(&chunk);
        }
        all
    });
    let mut reader = BufReader::new(child.stdout.take().expect("piped stdout"));
    let mut stdout = Vec::new();
    let mut line = Vec::new();
    loop {
        line.clear();
        match reader.read_until(b'\n', &mut line) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
        let chunk = match rewrite {
            Some((from, to)) => replace_bytes(&line, from.as_bytes(), to.as_bytes()),
            None => line.clone(),
        };
        if !quiet {
            let _ = std::io::stdout().write_all(&chunk);
        }
        stdout.extend_from_slice(&chunk);
    }
    let _ = std::io::stdout().flush();
    let status = child.wait()?;
    let stderr = err_thread.join().unwrap_or_default();
    Ok((status.code().unwrap_or(101), stdout, stderr))
}

fn log(config: &Config, context: Option<&Context>, event: &str, ms: u128, detail: &str) {
    let name = std::env::var("CARGO_PKG_NAME").unwrap_or_default().replace('-', "_");
    let line = format!("{event} build_script_run:{name} llvm {ms} {}", detail.replace('\n', " "));
    if let Some(path) = &config.build_log {
        append_line(path, &line);
    }
    if let Some(context) = context {
        context.store.append_event(&line);
    }
    if config.debug {
        eprintln!("nanorust: debug: {line}");
    }
}

pub fn run(real: &str, program: &str, args: &[String]) -> i32 {
    if program == "-" {
        return exec_real(real, args);
    }
    let config = Config::from_env();
    let Some(program) = Digest::from_hex(program) else {
        eprintln!("nanorust: build script launcher names no program digest");
        return exec_real(real, args);
    };
    if std::env::var("NANORUST_SCRIPTS").is_ok_and(|value| value == "0") {
        return exec_real(real, args);
    }
    let clock = Instant::now();
    let started = SystemTime::now();
    let context = match prepare(&config, &program) {
        Ok(context) => context,
        Err(reason) => {
            log(&config, None, "uncacheable", 0, &reason);
            return exec_real(real, args);
        }
    };
    let mut found = lookup(&context);
    let mut waited_ms = None;
    let mut lease = None;
    let mut remote_scope = None;
    let mut remote_hit = false;
    let mut flight_detail = String::new();
    if found.is_none() {
        let mut local_waited = 0;
        match crate::lease::single_flight(&context.store, &context.pre_key, || lookup_local(&context)) {
            crate::lease::Flown::Coalesced {
                found: run,
                waited_ms: waited,
            } => {
                found = Some(run);
                waited_ms = Some(waited);
            }
            crate::lease::Flown::Compile {
                lease: held,
                waited_ms: waited,
            } => {
                lease = held;
                local_waited = waited;
                if waited > 0 {
                    flight_detail = format!(" waited={waited}ms");
                }
            }
        }
        if found.is_none()
            && let Some(mirror) = crate::mirror::from_env(&config.home)
        {
            let fresh = local_waited == 0;
            match crate::mirror::remote_flight(&mirror, &context.pre_key, &context.pre_key, fresh, || {
                lookup_remote(&context, &mirror)
            }) {
                crate::mirror::Met::Coalesced {
                    found: run,
                    waited_ms: waited,
                } => {
                    found = Some(run);
                    waited_ms = Some(local_waited + waited);
                    remote_hit = true;
                }
                crate::mirror::Met::Compile { scope, waited_ms: waited } => {
                    remote_scope = scope;
                    if waited > 0 {
                        flight_detail = format!(" waited={}ms remote-waited={waited}ms", local_waited + waited);
                    }
                }
            }
        }
    }
    if let Some(stored) = found {
        match restore(&context, &stored) {
            Ok((stdout, stderr)) => {
                let _ = std::io::stdout().write_all(&stdout);
                let _ = std::io::stdout().flush();
                let _ = std::io::stderr().write_all(&stderr);
                match waited_ms {
                    Some(waited) => log(
                        &config,
                        Some(&context),
                        "coalesced",
                        clock.elapsed().as_millis(),
                        &format!("{}waited={waited}ms", if remote_hit { "remote " } else { "" }),
                    ),
                    None => log(&config, Some(&context), "hit", clock.elapsed().as_millis(), ""),
                }
                return 0;
            }
            Err(reason) => log(&config, Some(&context), "restore-failed", 0, &reason),
        }
    }
    if lease.is_some() || remote_scope.is_some() {
        unsafe { std::env::set_var(crate::lease::ENV_LEASE_HELD, "1") };
    }
    let ws_rewrite = context
        .roots
        .get(Root::Ws)
        .filter(|ws| context.store.ws_alias_allowed(ws, context.roots.get(Root::Target)))
        .map(|ws| (context.store.ws_alias_path(ws), ws));
    let rewrite = ws_rewrite.as_ref().map(|(alias, ws)| (alias.as_str(), *ws));
    let (mut code, mut stdout, mut stderr) = match run_real(real, args, Some(&context.roots), rewrite) {
        Ok(result) => result,
        Err(error) => {
            eprintln!("nanorust: cannot run build script {real}: {error}");
            return 1;
        }
    };
    let out_path = Path::new(&context.out_dir);
    let mut scan = if code == 0 {
        scan_out_dir(out_path)
    } else {
        OutDirScan {
            has_pending: false,
            has_failed: false,
            bytes: 0,
            files: 0,
        }
    };
    let mut pending = code == 0 && scan.has_pending;
    let native_pipeline = std::env::var("NANORUST_NATIVE_PENDING").is_ok_and(|value| value == "1");
    if code == 0 && native_pipeline && (scan.has_failed || (!pending && missing_static_lib(&stdout, out_path).is_some())) {
        if pending {
            wait_pending(out_path, Some(&context.store));
        }
        clear_native_markers(out_path);
        match run_real_sync(real, args, Some(&context.roots), rewrite) {
            Ok((sync_code, sync_out, sync_err)) => {
                code = sync_code;
                stdout = sync_out;
                stderr = sync_err;
                pending = false;
                if code == 0 {
                    scan = scan_out_dir(out_path);
                }
            }
            Err(error) => {
                eprintln!("nanorust: cannot re-run build script {real} synchronously: {error}");
                return 1;
            }
        }
    }
    let elapsed = clock.elapsed().as_millis();
    if code != 0 {
        log(&config, Some(&context), "failed", elapsed, "");
        return code;
    }
    if scan.has_failed {
        log(&config, Some(&context), "failed", elapsed, "native compile failed");
        return 1;
    }
    let detach_large = std::env::var("NANORUST_DETACHED_RECORD").map_or(true, |value| value != "0")
        && (scan.bytes >= DETACHED_SCRIPT_BYTES_MIN
            || scan.files >= DETACHED_SCRIPT_FILES_MIN
            || watched_input_exceeds_sync_budget(&stdout, Path::new(&context.package)));
    if pending || detach_large {
        let finalizing = if pending && native_pipeline {
            let marker = out_path.join(format!("buildscript{}", crate::native::FINALIZING));
            if fs::write(
                &marker,
                format!(
                    "{}
",
                    std::process::id()
                ),
            )
            .is_ok()
            {
                Some(marker)
            } else {
                None
            }
        } else {
            None
        };
        let spawned = defer_record(
            &context,
            &program,
            &stdout,
            &stderr,
            if pending && native_pipeline { Some((real, args)) } else { None },
            finalizing.as_deref(),
            started,
            if pending { 0 } else { elapsed },
            lease.as_mut(),
        );
        if spawned {
            return 0;
        }
        if let Some(marker) = finalizing {
            let _ = fs::remove_file(marker);
        }
        if pending && native_pipeline {
            wait_pending(out_path, Some(&context.store));
            if (has_failed(out_path) || missing_static_lib(&stdout, out_path).is_some())
                && !nanorust_sim_core::armed(nanorust_sim_core::Canary::NativeLateFailureSkipsRerun)
            {
                clear_native_markers(out_path);
                match run_real_sync(real, args, Some(&context.roots), rewrite) {
                    Ok((sync_code, sync_out, sync_err)) => {
                        if sync_code != 0 || has_failed(out_path) {
                            log(&config, Some(&context), "failed", clock.elapsed().as_millis(), "");
                            return if sync_code != 0 { sync_code } else { 1 };
                        }
                        stdout = sync_out;
                        stderr = sync_err;
                    }
                    Err(error) => {
                        eprintln!("nanorust: cannot re-run build script {real} synchronously: {error}");
                        return 1;
                    }
                }
            }
        }
    }
    match record(&context, &stdout, &stderr, started) {
        Ok(detail) => log(&config, Some(&context), "miss", elapsed, &format!("{detail}{flight_detail}")),
        Err(reason) => log(&config, Some(&context), "unstored", elapsed, &reason),
    }
    0
}

struct FinalizingGuard(PathBuf);

impl FinalizingGuard {
    fn new(path: PathBuf) -> Self {
        let _ = fs::write(
            &path,
            format!(
                "{}
",
                std::process::id()
            ),
        );
        Self(path)
    }
}

impl Drop for FinalizingGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn wait_pending(directory: &Path, store: Option<&Store>) -> bool {
    let clock = std::time::Instant::now();
    let mut poll_ms = 5u64;
    while has_pending(directory) {
        if let Some(store) = store
            && !store.root_intact()
        {
            return false;
        }
        if clock.elapsed().as_secs() >= crate::native::WAIT_SECONDS_DEFAULT {
            return false;
        }
        std::thread::sleep(std::time::Duration::from_millis(poll_ms));
        poll_ms = (poll_ms * 2).min(20);
    }
    true
}

fn has_failed(directory: &Path) -> bool {
    let mut stack = vec![directory.to_path_buf()];
    while let Some(current) = stack.pop() {
        let Ok(entries) = fs::read_dir(&current) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let name = entry.file_name();
            if name.to_string_lossy().ends_with(crate::native::FAILED) {
                return true;
            }
            if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                stack.push(entry.path());
            }
        }
    }
    false
}

fn clear_native_markers(directory: &Path) {
    let mut stack = vec![directory.to_path_buf()];
    while let Some(current) = stack.pop() {
        let Ok(entries) = fs::read_dir(&current) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let name = entry.file_name();
            let text = name.to_string_lossy();
            if text.ends_with(crate::native::FINALIZING) {
                continue;
            }
            if text.ends_with(crate::native::FAILED) || is_native_transient(&text) {
                let _ = fs::remove_file(entry.path());
            } else if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                stack.push(entry.path());
            }
        }
    }
}

fn has_pending(directory: &Path) -> bool {
    let mut stack = vec![directory.to_path_buf()];
    while let Some(current) = stack.pop() {
        let Ok(entries) = fs::read_dir(&current) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if name.ends_with(crate::native::PENDING) || name.ends_with(crate::native::COMPILING) {
                return true;
            }
            if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                stack.push(entry.path());
            }
        }
    }
    false
}

fn put_bytes(out: &mut Vec<u8>, slice: &[u8]) {
    out.extend_from_slice(&(slice.len() as u64).to_le_bytes());
    out.extend_from_slice(slice);
}

fn take_bytes<'a>(input: &'a [u8], pos: &mut usize) -> Option<&'a [u8]> {
    let end = pos.checked_add(8)?;
    if end > input.len() {
        return None;
    }
    let len = usize::try_from(u64::from_le_bytes(input[*pos..end].try_into().ok()?)).ok()?;
    let data_end = end.checked_add(len)?;
    if data_end > input.len() {
        return None;
    }
    *pos = data_end;
    Some(&input[end..data_end])
}

#[allow(clippy::too_many_arguments)]
fn defer_record(
    context: &Context,
    program: &Digest,
    stdout: &[u8],
    stderr: &[u8],
    rerun: Option<(&str, &[String])>,
    finalizing: Option<&Path>,
    started: SystemTime,
    elapsed: u128,
    lease: Option<&mut crate::lease::Lease>,
) -> bool {
    use std::os::unix::process::CommandExt;
    let temporary = context.store.layout.tmp().join(temporary_name("script-output"));
    let mut bytes = Vec::new();
    put_bytes(&mut bytes, stdout);
    put_bytes(&mut bytes, stderr);
    let (real, script_args) = rerun.unwrap_or(("", &[]));
    put_bytes(&mut bytes, real.as_bytes());
    let finalizing_text = finalizing.map(|path| path.to_string_lossy().into_owned()).unwrap_or_default();
    put_bytes(&mut bytes, finalizing_text.as_bytes());
    bytes.extend_from_slice(&(script_args.len() as u64).to_le_bytes());
    for arg in script_args {
        put_bytes(&mut bytes, arg.as_bytes());
    }
    if write_atomic(&temporary, &bytes, 0o644).is_err() {
        return false;
    }
    let nanos = started
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos());
    let Ok(exe) = std::env::current_exe() else {
        let _ = fs::remove_file(&temporary);
        return false;
    };
    let mut command = Command::new(exe);
    if let Some(lease) = &lease {
        lease.pass_to(&mut command);
    }
    let remote = crate::mirror::pass_lease(&mut command);
    let spawned = command
        .args([
            "__record-script",
            &program.hex(),
            &nanos.to_string(),
            &temporary.to_string_lossy(),
            &elapsed.to_string(),
        ])
        .env_remove("NANORUST_WRAPPER")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .process_group(0)
        .spawn();
    if spawned.is_ok() && remote {
        crate::mirror::lease_handed();
    }
    if spawned.is_ok()
        && let Some(lease) = lease
    {
        lease.handed_off();
    }
    if spawned.is_err() {
        let _ = fs::remove_file(&temporary);
        return false;
    }
    true
}

pub fn run_deferred(program: &str, nanos: &str, rest: &[String]) -> i32 {
    let _lease = crate::lease::inherited();
    let _remote = crate::mirror::inherit_lease();
    let (Some(program), Ok(nanos), Some(temporary)) = (Digest::from_hex(program), nanos.parse::<u128>(), rest.first()) else {
        return 2;
    };
    let elapsed = rest.get(1).and_then(|text| text.parse::<u128>().ok()).unwrap_or(0);
    let Ok(bytes) = fs::read(temporary) else { return 1 };
    let _ = fs::remove_file(temporary);
    let mut pos = 0usize;
    let (Some(stdout), Some(stderr)) = (take_bytes(&bytes, &mut pos), take_bytes(&bytes, &mut pos)) else {
        return 1;
    };
    let real = take_bytes(&bytes, &mut pos)
        .and_then(|slice| std::str::from_utf8(slice).ok())
        .unwrap_or("")
        .to_string();
    let finalizing = take_bytes(&bytes, &mut pos)
        .and_then(|slice| std::str::from_utf8(slice).ok())
        .filter(|text| !text.is_empty())
        .map(PathBuf::from);
    let mut script_args: Vec<String> = Vec::new();
    if pos + 8 <= bytes.len() {
        let count = usize::try_from(u64::from_le_bytes(bytes[pos..pos + 8].try_into().expect("8 bytes"))).unwrap_or(0);
        pos += 8;
        for _ in 0..count {
            let Some(arg_bytes) = take_bytes(&bytes, &mut pos) else {
                break;
            };
            if let Ok(text) = std::str::from_utf8(arg_bytes) {
                script_args.push(text.to_string());
            }
        }
    }
    let mut guard = finalizing.map(FinalizingGuard::new);
    let config = Config::from_env();
    let Ok(context) = prepare_with(&config, &program, true) else {
        return 1;
    };
    let out_dir = Path::new(&context.out_dir);
    if !wait_pending(out_dir, Some(&context.store)) {
        return if context.store.root_intact() { 1 } else { 0 };
    }
    if !context.store.root_intact() {
        return 0;
    }
    let mut final_stdout = stdout.to_vec();
    let mut final_stderr = stderr.to_vec();
    if (has_failed(out_dir) || missing_static_lib(stdout, out_dir).is_some())
        && !nanorust_sim_core::armed(nanorust_sim_core::Canary::NativeLateFailureSkipsRerun)
    {
        if real.is_empty() {
            return 1;
        }
        clear_native_markers(out_dir);
        let ws_rewrite = context
            .roots
            .get(Root::Ws)
            .filter(|ws| context.store.ws_alias_allowed(ws, context.roots.get(Root::Target)))
            .map(|ws| (context.store.ws_alias_path(ws), ws));
        let rewrite = ws_rewrite.as_ref().map(|(alias, ws)| (alias.as_str(), *ws));
        match run_real_sync_quiet(&real, &script_args, Some(&context.roots), rewrite) {
            Ok((sync_code, sync_out, sync_err))
                if sync_code == 0 && !has_failed(out_dir) && missing_static_lib(&sync_out, out_dir).is_none() =>
            {
                final_stdout = sync_out;
                final_stderr = sync_err;
            }
            Ok((_, _, sync_err)) => {
                let failure_path = out_dir.join(format!("buildscript{}", crate::native::FAILED));
                let _ = fs::write(failure_path, &sync_err);
                return 1;
            }
            Err(error) => {
                let failure_path = out_dir.join(format!("buildscript{}", crate::native::FAILED));
                let _ = fs::write(failure_path, error.to_string());
                return 1;
            }
        }
    }
    drop(guard.take());
    if has_failed(out_dir) {
        return 1;
    }
    let started = SystemTime::UNIX_EPOCH + std::time::Duration::from_nanos(u64::try_from(nanos).unwrap_or(u64::MAX));
    match record(&context, &final_stdout, &final_stderr, started) {
        Ok(detail) => log(&config, Some(&context), "miss", elapsed, &format!("deferred {detail}")),
        Err(reason) => log(&config, Some(&context), "unstored", elapsed, &format!("deferred {reason}")),
    }
    0
}
