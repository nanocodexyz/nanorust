use crate::config::{Config, keyed_variable};
use crate::store::{Store, append_line, io_at, mtime_nanos, write_atomic};
use crate::toolchain::{self, Toolchain};
use nanorust::depinfo;
use nanorust::invocation::{self, Emit, Invocation};
use nanorust::key::{self, Action, Backend, Manifest, Output, PreKeyInput};
use nanorust::policy::{self, Choice, Failure, LlvmReason};
use nanorust::roots::{Root, Roots};
use nanorust::sha256::Digest;
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime};

pub const NATIVE_FILES_MAX: usize = 4096;
pub const NATIVE_DIRECTORY_BYTES_MAX: u64 = 2 * 1024 * 1024 * 1024;
pub const REMAPPED_WS: &str = "/nanorust/ws";
pub const REMAPPED_TARGET: &str = "/nanorust/target";

pub fn rustc_like(program: &str) -> bool {
    Path::new(program)
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name == "rustc" || name.starts_with("rustc-"))
}

fn exec_plain(rustc: &str, args: &[String]) -> i32 {
    let error = Command::new(rustc).args(args).exec();
    eprintln!("nanorust: cannot run {rustc}: {error}");
    1
}

struct Compiled {
    code: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    backend: Backend,
    fallback: Option<String>,
}

fn status_code(status: std::process::ExitStatus) -> i32 {
    status.code().unwrap_or_else(|| 128 + status.signal().unwrap_or(0))
}

struct Buffered {
    raw: Option<i32>,
    code: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

fn run_buffered(rustc: &str, args: &[String], extra: &[String]) -> std::io::Result<Buffered> {
    let output = Command::new(rustc).args(args).args(extra).stdin(Stdio::null()).output()?;
    Ok(Buffered {
        raw: output.status.code(),
        code: status_code(output.status),
        stdout: output.stdout,
        stderr: output.stderr,
    })
}

fn run_streaming(rustc: &str, args: &[String], extra: &[String]) -> std::io::Result<(i32, Vec<u8>, Vec<u8>)> {
    let mut child = Command::new(rustc)
        .args(args)
        .args(extra)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut child_out = child.stdout.take().expect("piped stdout");
    let out_thread = std::thread::spawn(move || {
        let mut all = Vec::new();
        let mut buffer = [0u8; 8192];
        while let Ok(read) = child_out.read(&mut buffer) {
            if read == 0 {
                break;
            }
            let _ = std::io::stdout().write_all(&buffer[..read]);
            all.extend_from_slice(&buffer[..read]);
        }
        all
    });
    let mut reader = BufReader::new(child.stderr.take().expect("piped stderr"));
    let mut stderr = Vec::new();
    let mut line = Vec::new();
    loop {
        line.clear();
        match reader.read_until(b'\n', &mut line) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
        let mut error = std::io::stderr();
        let _ = error.write_all(&line);
        let _ = error.flush();
        stderr.extend_from_slice(&line);
    }
    let status = child.wait()?;
    let stdout = out_thread.join().unwrap_or_default();
    Ok((status_code(status), stdout, stderr))
}

fn emit(stdout: &[u8], stderr: &[u8]) {
    let _ = std::io::stdout().write_all(stdout);
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().write_all(stderr);
    let _ = std::io::stderr().flush();
}

fn compile(
    rustc: &str,
    args: &[String],
    extra: &[String],
    choice: &Choice,
    backend: Option<&Path>,
    crate_name: &str,
    remembered: Option<&str>,
) -> Compiled {
    if *choice == Choice::Nanorust
        && let Some(reason) = remembered
    {
        eprintln!("{}", policy::warning_line(crate_name, reason));
        return match run_streaming(rustc, args, extra) {
            Ok((code, stdout, stderr)) => Compiled {
                code,
                stdout,
                stderr,
                backend: Backend::Llvm,
                fallback: Some(reason.to_string()),
            },
            Err(error) => {
                eprintln!("nanorust: cannot run {rustc}: {error}");
                Compiled {
                    code: 1,
                    stdout: Vec::new(),
                    stderr: Vec::new(),
                    backend: Backend::Llvm,
                    fallback: Some(reason.to_string()),
                }
            }
        };
    }
    if *choice == Choice::Nanorust {
        let backend = backend.expect("nanorust choice has a backend");
        let mut with_backend = extra.to_vec();
        with_backend.push(format!("-Zcodegen-backend={}", backend.display()));
        let reason = match run_buffered(rustc, args, &with_backend) {
            Ok(Buffered {
                code: 0, stdout, stderr, ..
            }) => {
                emit(&stdout, &stderr);
                return Compiled {
                    code: 0,
                    stdout,
                    stderr,
                    backend: Backend::Nanorust,
                    fallback: None,
                };
            }
            Ok(Buffered { raw, code, stdout, stderr }) => match policy::classify(raw, &String::from_utf8_lossy(&stderr)) {
                Failure::Source => {
                    emit(&stdout, &stderr);
                    return Compiled {
                        code,
                        stdout,
                        stderr,
                        backend: Backend::Nanorust,
                        fallback: None,
                    };
                }
                Failure::Unsupported(reason) => format!("unsupported: {reason}"),
                Failure::Backend(reason) => reason,
            },
            Err(error) => format!("cannot run rustc with the backend: {error}"),
        };
        let line = policy::warning_line(crate_name, &reason);
        eprintln!("{line}");
        return match run_streaming(rustc, args, extra) {
            Ok((code, stdout, stderr)) => Compiled {
                code,
                stdout,
                stderr,
                backend: Backend::Llvm,
                fallback: Some(reason),
            },
            Err(error) => {
                eprintln!("nanorust: cannot run {rustc}: {error}");
                Compiled {
                    code: 1,
                    stdout: Vec::new(),
                    stderr: Vec::new(),
                    backend: Backend::Llvm,
                    fallback: Some(reason),
                }
            }
        };
    }
    match run_streaming(rustc, args, extra) {
        Ok((code, stdout, stderr)) => Compiled {
            code,
            stdout,
            stderr,
            backend: Backend::Llvm,
            fallback: None,
        },
        Err(error) => {
            eprintln!("nanorust: cannot run {rustc}: {error}");
            Compiled {
                code: 1,
                stdout: Vec::new(),
                stderr: Vec::new(),
                backend: Backend::Llvm,
                fallback: None,
            }
        }
    }
}

struct Prepared {
    args: Vec<String>,
    roots: Roots,
    cwd: String,
    pre_key: Digest,
}

fn under(path: &str, root: &str) -> bool {
    path == root || (path.starts_with(root) && path.as_bytes().get(root.len()) == Some(&b'/'))
}

fn find_upwards(start: &Path, marker: &str) -> Option<PathBuf> {
    start
        .ancestors()
        .find(|directory| directory.join(marker).exists())
        .map(Path::to_path_buf)
}

pub fn cargo_home() -> String {
    match std::env::var("CARGO_HOME") {
        Ok(home) if !home.is_empty() => home,
        _ => crate::config::home_dir().join(".cargo").to_string_lossy().into_owned(),
    }
}

pub fn workspace_root(start: &Path, cargo_home: &str) -> Option<String> {
    let start_text = start.to_str()?;
    if under(start_text, cargo_home) {
        return None;
    }
    let home = crate::config::home_dir();
    let home = home.to_str().unwrap_or("/");
    let git = find_upwards(start, ".git").and_then(|path| path.to_str().map(str::to_string));
    let root = match git {
        Some(git) if !under(cargo_home, &git) && git != home && git != "/" => git,
        _ => start_text.to_string(),
    };
    Some(root)
}

fn discover_roots(invocation: &Invocation, toolchain: &Toolchain, cwd: &str) -> Result<Roots, String> {
    let cargo_home = nanorust::roots::plain(&cargo_home());
    let mut given: Vec<(Root, String)> = Vec::new();
    let ws = match std::env::var("NANORUST_WS") {
        Ok(ws) if !ws.is_empty() => Some(ws),
        _ => workspace_root(Path::new(cwd), &cargo_home),
    };
    if let Some(ws) = ws {
        given.push((Root::Ws, nanorust::roots::plain(&ws)));
    }
    let out_dir = absolute(cwd, &invocation.out_dir);
    let target = find_upwards(Path::new(&out_dir), "CACHEDIR.TAG").ok_or("no CACHEDIR.TAG above the output directory")?;
    given.push((
        Root::Target,
        nanorust::roots::plain(target.to_str().ok_or("target directory is not UTF-8")?),
    ));
    given.push((Root::CargoHome, cargo_home));
    given.push((Root::Sysroot, nanorust::roots::plain(&toolchain.sysroot)));
    let mut unique: Vec<(Root, String)> = Vec::new();
    for (root, path) in given {
        if !unique.iter().any(|(_, seen)| *seen == path) {
            unique.push((root, path));
        }
    }
    Roots::new(&unique).map_err(|error| error.to_string())
}

fn absolute(cwd: &str, path: &str) -> String {
    if path.starts_with('/') {
        path.to_string()
    } else {
        format!("{cwd}/{path}")
    }
}

fn keyed_env() -> Vec<(String, String)> {
    let mut env: BTreeMap<String, String> = BTreeMap::new();
    for (name, value) in std::env::vars_os() {
        let (Some(name), Some(value)) = (name.to_str(), value.to_str()) else {
            continue;
        };
        if keyed_variable(name) {
            env.insert(name.to_string(), value.to_string());
        }
    }
    env.into_iter().collect()
}

fn prepare(
    store: &Store,
    invocation: &Invocation,
    toolchain: &Toolchain,
    choice: &Choice,
    backend: Option<&Path>,
    cwd: &str,
) -> Result<Prepared, String> {
    if let Some(reason) = &invocation.uncacheable {
        return Err(reason.to_string());
    }
    if let Some(name) = policy::untracked_proc_macro(invocation) {
        return Err(format!("uses {name}, which reads files the compiler does not report"));
    }
    let roots = discover_roots(invocation, toolchain, cwd)?;
    let normalize = |text: &str| roots.normalize(text);
    let args: Vec<String> = key::key_args(&invocation.args).iter().map(|arg| normalize(arg)).collect();
    let env: Vec<(String, String)> = keyed_env().into_iter().map(|(name, value)| (name, normalize(&value))).collect();
    let mut inputs: Vec<(String, Digest)> = Vec::new();
    for item in &invocation.externs {
        if let Some(path) = &item.path {
            let real = absolute(cwd, path);
            let digest = store
                .file_digest(Path::new(&real))
                .map_err(|error| format!("extern {}: {error}", item.name))?;
            inputs.push((normalize(path), digest));
        }
    }
    if let Some(path) = &invocation.codegen_backend {
        let digest = store
            .file_digest(Path::new(&absolute(cwd, path)))
            .map_err(|error| format!("codegen backend: {error}"))?;
        inputs.push((normalize(path), digest));
    }
    let static_library = invocation.native_libraries.iter().any(|library| library.starts_with("static"));
    let links = invocation.links();
    for search in &invocation.search_paths {
        if !matches!(search.kind.as_str(), "native" | "all" | "framework") {
            continue;
        }
        let real = absolute(cwd, &search.path);
        let normalized = normalize(&real);
        let inside = normalized.starts_with("<<") && !normalized.starts_with(Root::Sysroot.placeholder());
        if !inside && !links && !static_library {
            continue;
        }
        let mut files: Vec<(PathBuf, u64)> = match fs::read_dir(&real) {
            Ok(entries) => entries
                .filter_map(Result::ok)
                .filter_map(|entry| {
                    let metadata = fs::metadata(entry.path()).ok()?;
                    metadata.is_file().then(|| (entry.path(), metadata.len()))
                })
                .collect(),
            Err(_) => Vec::new(),
        };
        if files.len() > NATIVE_FILES_MAX {
            return Err(format!("native search path {real} has over {NATIVE_FILES_MAX} files"));
        }
        let total: u64 = files.iter().map(|(_, bytes)| bytes).sum();
        if total > NATIVE_DIRECTORY_BYTES_MAX {
            return Err(format!("native search path {real} holds over {NATIVE_DIRECTORY_BYTES_MAX} bytes"));
        }
        files.sort();
        for (file, _) in files {
            let digest = store.file_digest(&file).map_err(|error| error.to_string())?;
            let text = file.to_str().ok_or("native file name is not UTF-8")?;
            inputs.push((normalize(text), digest));
        }
    }
    for argument in &invocation.link_args {
        for token in argument.split([',', '=', ' ', ':']) {
            if !token.contains('/') {
                continue;
            }
            let real = absolute(cwd, token);
            let path = Path::new(&real);
            if path.is_dir() {
                return Err(format!("linker argument names directory {real}"));
            }
            if path.is_file() {
                let digest = store.file_digest(path).map_err(|error| error.to_string())?;
                inputs.push((normalize(&real), digest));
            }
        }
    }
    for manifest in [std::env::var("CARGO_MANIFEST_PATH").ok(), Some(format!("{cwd}/Cargo.toml"))]
        .into_iter()
        .flatten()
    {
        let path = Path::new(&manifest);
        if path.is_file() {
            let digest = store.file_digest(path).map_err(|error| error.to_string())?;
            inputs.push((normalize(&manifest), digest));
        }
    }
    let linker = if links {
        toolchain::linker_identity(store, invocation.linker.as_deref())?
    } else {
        String::new()
    };
    let backend_identity = match choice {
        Choice::Nanorust => {
            let path = backend.expect("nanorust choice has a backend");
            let digest = store.file_digest(path).map_err(|error| format!("backend: {error}"))?;
            format!("nanorust {digest}")
        }
        Choice::Llvm(_) => "llvm".to_string(),
    };
    let normalized_cwd = normalize(cwd);
    let pre_key = key::pre_key(&PreKeyInput {
        toolchain: &toolchain.version,
        backend: &backend_identity,
        args: &args,
        cwd: &normalized_cwd,
        env: &env,
        inputs: &inputs,
        linker: &linker,
    });
    Ok(Prepared {
        args,
        roots,
        cwd: cwd.to_string(),
        pre_key,
    })
}

fn manifest_matches(store: &Store, prepared: &Prepared, manifest: &Manifest) -> bool {
    for (root, path) in &manifest.pins {
        if prepared.roots.get(*root) != Some(path.as_str()) {
            return false;
        }
    }
    for (name, value) in &manifest.env {
        let current = std::env::var(name)
            .ok()
            .map(|value| prepared.roots.normalize(&depinfo::escape_env(&value)));
        if current != *value {
            return false;
        }
    }
    for (path, digest) in &manifest.files {
        let Ok(real) = prepared.roots.expand(path) else { return false };
        let real = absolute(&prepared.cwd, &real);
        match store.file_digest(Path::new(&real)) {
            Ok(found) if found == *digest => {}
            _ => return false,
        }
    }
    true
}

fn lookup(store: &Store, prepared: &Prepared) -> Option<(Digest, Action)> {
    for (manifest_digest, path) in store.manifests(&prepared.pre_key) {
        let Ok(manifest) = store.read_manifest(&path) else { continue };
        if manifest.digest() != manifest_digest || !manifest_matches(store, prepared, &manifest) {
            continue;
        }
        let action_key = key::action_key(&prepared.pre_key, &manifest_digest);
        if let Ok(Some(action)) = store.read_action(&action_key) {
            return Some((action_key, action));
        }
    }
    None
}

fn restore(store: &Store, invocation: &Invocation, prepared: &Prepared, action: &Action) -> Result<(Vec<u8>, Vec<u8>), String> {
    let expected = invocation.outputs();
    let mut names: Vec<&str> = expected
        .iter()
        .filter(|(emit, _)| *emit != Emit::DepInfo)
        .map(|(_, name)| name.as_str())
        .collect();
    names.sort();
    let stored: Vec<&str> = action.outputs.iter().map(|output| output.name.as_str()).collect();
    if names != stored {
        return Err(format!("stored outputs {stored:?} are not {names:?}"));
    }
    for output in &action.outputs {
        if !store.has_blob(&output.digest) {
            return Err(format!("blob {} missing", output.digest));
        }
    }
    if let Some(digest) = &action.dep_info
        && !store.has_blob(digest)
    {
        return Err(format!("dep-info blob {digest} missing"));
    }
    let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
    fs::create_dir_all(&out_dir).map_err(|error| io_at(&out_dir)(error).to_string())?;
    for output in &action.outputs {
        store
            .restore_blob(&output.digest, output.bytes, &out_dir.join(&output.name), output.executable)
            .map_err(|error| error.to_string())?;
    }
    if let Some(digest) = &action.dep_info {
        let text = String::from_utf8(store.read_blob(digest).map_err(|error| error.to_string())?).map_err(|_| "dep-info is not UTF-8")?;
        let text = prepared
            .roots
            .expand(&text)
            .map_err(|root| format!("dep-info names {root}, which this build lacks"))?;
        let path = out_dir.join(format!("{}.d", invocation.stem()));
        write_atomic(&path, text.as_bytes(), 0o644).map_err(|error| error.to_string())?;
    }
    let expand = |bytes: &[u8]| -> Result<Vec<u8>, String> {
        let text = std::str::from_utf8(bytes).map_err(|_| "stored output is not UTF-8")?;
        Ok(prepared
            .roots
            .expand(text)
            .map_err(|root| format!("output names {root}, which this build lacks"))?
            .into_bytes())
    };
    Ok((expand(&action.stdout)?, expand(&action.stderr)?))
}

fn normalize_round_trip(roots: &Roots, text: &str) -> Result<String, String> {
    let normalized = roots.normalize(text);
    if roots.expand(&normalized).as_deref() != Ok(text) {
        return Err("text does not survive path normalization".to_string());
    }
    Ok(normalized)
}

fn record(store: &Store, invocation: &Invocation, prepared: &Prepared, compiled: &Compiled, started: SystemTime) -> Result<String, String> {
    let clock = Instant::now();
    let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
    let mut held = [false; 4];
    let mut outputs = Vec::new();
    let mut dep_info_text = None;
    for (emit, name) in invocation.outputs() {
        let path = out_dir.join(&name);
        if emit == Emit::DepInfo {
            dep_info_text = Some(fs::read_to_string(&path).map_err(|error| io_at(&path)(error).to_string())?);
            continue;
        }
        let metadata = fs::metadata(&path).map_err(|error| io_at(&path)(error).to_string())?;
        let (digest, bytes) = store.ingest(&path, &prepared.roots, &mut held).map_err(|error| error.to_string())?;
        outputs.push(Output {
            name,
            digest,
            bytes,
            executable: metadata.permissions().mode() & 0o111 != 0,
        });
    }
    outputs.sort_by(|left, right| left.name.cmp(&right.name));
    let dep_info_text = dep_info_text.ok_or("no dep-info")?;
    let parsed = depinfo::parse(&dep_info_text).map_err(|error| error.to_string())?;
    let sysroot = prepared.roots.get(Root::Sysroot);
    let mut files: BTreeMap<String, Digest> = BTreeMap::new();
    for file in &parsed.files {
        let real = absolute(&prepared.cwd, file);
        if sysroot.is_some_and(|sysroot| under(&real, sysroot)) {
            continue;
        }
        let metadata = fs::metadata(&real).map_err(|error| format!("{real}: {error}"))?;
        let started_nanos = started
            .duration_since(SystemTime::UNIX_EPOCH)
            .map_or(0, |elapsed| elapsed.as_nanos() as i128);
        if mtime_nanos(&metadata) > started_nanos {
            return Err(format!("{real} changed while compiling"));
        }
        let digest = store.file_digest(Path::new(&real)).map_err(|error| error.to_string())?;
        files.insert(normalize_round_trip(&prepared.roots, file)?, digest);
    }
    let mut env: BTreeMap<String, Option<String>> = BTreeMap::new();
    for (name, value) in &parsed.env {
        env.insert(name.clone(), value.as_deref().map(|value| prepared.roots.normalize(value)));
    }
    if invocation.bitcode_only {
        held = [true; 4];
    }
    let pins: Vec<(Root, String)> = Root::ALL
        .into_iter()
        .filter(|root| held[*root as usize])
        .filter_map(|root| prepared.roots.get(root).map(|path| (root, path.to_string())))
        .collect();
    let manifest = Manifest {
        files: files.into_iter().collect(),
        env: env.into_iter().collect(),
        pins,
    };
    let dep_info = normalize_round_trip(&prepared.roots, &dep_info_text)?;
    let dep_info = store.put_blob(dep_info.as_bytes()).map_err(|error| error.to_string())?;
    let text = |bytes: &[u8]| -> Result<Vec<u8>, String> {
        let text = std::str::from_utf8(bytes).map_err(|_| "compiler output is not UTF-8")?;
        Ok(normalize_round_trip(&prepared.roots, text)?.into_bytes())
    };
    let action = Action {
        backend: compiled.backend,
        fallback: compiled.fallback.clone(),
        outputs,
        dep_info: Some(dep_info),
        stdout: text(&compiled.stdout)?,
        stderr: text(&compiled.stderr)?,
    };
    let manifest_digest = manifest.digest();
    let action_key = key::action_key(&prepared.pre_key, &manifest_digest);
    store.write_action(&action_key, &action).map_err(|error| error.to_string())?;
    store
        .write_manifest(&prepared.pre_key, &manifest)
        .map_err(|error| error.to_string())?;
    let pins: Vec<&str> = manifest.pins.iter().map(|(root, _)| root.name()).collect();
    let mut detail = format!("store={}ms", clock.elapsed().as_millis());
    if !pins.is_empty() {
        detail.push_str(&format!(" pinned={}", pins.join(",")));
    }
    Ok(detail)
}

fn log_event(
    config: &Config,
    store: Option<&Store>,
    event: &str,
    invocation: &Invocation,
    backend: Backend,
    elapsed_ms: u128,
    detail: &str,
) {
    let detail = detail.replace('\n', " ");
    let line = format!("{event} {} {} {elapsed_ms} {detail}", invocation.crate_name, backend.name());
    if let Some(path) = &config.build_log {
        append_line(path, &line);
    }
    if let Some(store) = store {
        store.append_event(&line);
    }
    if config.debug {
        eprintln!("nanorust: debug: {line}");
    }
}

pub fn run(rustc: &str, args: &[String]) -> i32 {
    let invocation = match invocation::parse(args) {
        Ok(invocation) => invocation,
        Err(_) => return exec_plain(rustc, args),
    };
    let config = Config::from_env();
    let clock = Instant::now();
    let started = SystemTime::now();
    let toolchain = toolchain::identify(&config.home, Path::new(rustc));
    let backend_matches = match (&config.backend_commit, &toolchain) {
        (Some(commit), Ok(toolchain)) => crate::config::commit_of(&toolchain.version) == Some(commit.as_str()),
        (Some(_), Err(_)) => false,
        (None, _) => true,
    };
    let user_backend = invocation.codegen_backend.is_some();
    let choice = if user_backend {
        Choice::Llvm(LlvmReason::Requested)
    } else {
        policy::choose(
            &invocation,
            config.mode,
            config.backend.as_ref().is_some_and(|path| path.is_file()) && backend_matches,
            &config.llvm_crates,
        )
    };
    let backend = config.backend.as_deref();
    let cwd = std::env::current_dir().ok().and_then(|path| path.to_str().map(str::to_string));
    let store = config.store.as_deref().and_then(|root| match Store::open(root) {
        Ok(store) => Some(store),
        Err(error) => {
            if config.debug {
                eprintln!("nanorust: debug: store unavailable: {error}");
            }
            None
        }
    });
    let prepared = match (&store, &toolchain, &cwd) {
        (Some(store), Ok(toolchain), Some(cwd)) => prepare(store, &invocation, toolchain, &choice, backend, cwd),
        (None, _, _) => Err("store disabled".to_string()),
        (_, Err(error), _) => Err(error.to_string()),
        (_, _, None) => Err("working directory is not UTF-8".to_string()),
    };
    let mut extra: Vec<String> = Vec::new();
    if let Ok(prepared) = &prepared {
        if let Some(ws) = prepared.roots.get(Root::Ws) {
            extra.push(format!("--remap-path-prefix={ws}={REMAPPED_WS}"));
        }
        if let Some(target) = prepared.roots.get(Root::Target)
            && !prepared.roots.get(Root::Ws).is_some_and(|ws| under(target, ws))
        {
            extra.push(format!("--remap-path-prefix={target}={REMAPPED_TARGET}"));
        }
        if !invocation.args.iter().any(|arg| arg.contains("binary-dep-depinfo")) {
            extra.push("-Zbinary-dep-depinfo".to_string());
        }
    }
    let store_ref = store.as_ref();
    let fallback_memo = match (&choice, store_ref, backend) {
        (Choice::Nanorust, Some(store), Some(path)) => store.file_digest(path).ok().map(|digest| {
            let args = match &prepared {
                Ok(prepared) => prepared.args.clone(),
                Err(_) => key::key_args(&invocation.args),
            };
            store.layout.fallback(&key::fallback_key(&digest, &invocation.crate_name, &args))
        }),
        _ => None,
    };
    let remembered = fallback_memo
        .as_ref()
        .and_then(|path| fs::read_to_string(path).ok())
        .map(|text| text.trim().to_string())
        .filter(|reason| !reason.is_empty());
    let remember = |compiled: &Compiled| {
        if remembered.is_none()
            && let (Some(path), Some(reason)) = (&fallback_memo, &compiled.fallback)
        {
            let _ = write_atomic(
                path,
                format!(
                    "{reason}
"
                )
                .as_bytes(),
                0o644,
            );
        }
    };
    match (&prepared, store_ref) {
        (Ok(prepared), Some(store)) => {
            if let Some((action_key, action)) = lookup(store, prepared) {
                match restore(store, &invocation, prepared, &action) {
                    Ok((stdout, stderr)) => {
                        store.touch_action(&action_key);
                        if let Some(reason) = &action.fallback {
                            eprintln!("{}", policy::warning_line(&invocation.crate_name, reason));
                        }
                        emit(&stdout, &stderr);
                        let detail = action
                            .fallback
                            .as_deref()
                            .map(|reason| format!("fallback: {reason}"))
                            .unwrap_or_default();
                        log_event(
                            &config,
                            Some(store),
                            "hit",
                            &invocation,
                            action.backend,
                            clock.elapsed().as_millis(),
                            &detail,
                        );
                        return 0;
                    }
                    Err(reason) => {
                        log_event(&config, Some(store), "restore-failed", &invocation, action.backend, 0, &reason);
                    }
                }
            }
            let compiled = compile(rustc, args, &extra, &choice, backend, &invocation.crate_name, remembered.as_deref());
            remember(&compiled);
            let elapsed = clock.elapsed().as_millis();
            let fallback = compiled
                .fallback
                .as_deref()
                .map(|reason| format!("fallback: {reason}"))
                .unwrap_or_default();
            if compiled.code != 0 {
                log_event(&config, Some(store), "failed", &invocation, compiled.backend, elapsed, &fallback);
                return compiled.code;
            }
            match record(store, &invocation, prepared, &compiled, started) {
                Ok(detail) => log_event(
                    &config,
                    Some(store),
                    "miss",
                    &invocation,
                    compiled.backend,
                    elapsed,
                    &format!("{detail} {fallback}"),
                ),
                Err(reason) => log_event(
                    &config,
                    Some(store),
                    "unstored",
                    &invocation,
                    compiled.backend,
                    elapsed,
                    &format!("{reason} {fallback}"),
                ),
            }
            0
        }
        (Err(reason), _) => {
            let compiled = compile(rustc, args, &extra, &choice, backend, &invocation.crate_name, remembered.as_deref());
            remember(&compiled);
            let elapsed = clock.elapsed().as_millis();
            let event = if compiled.code == 0 { "uncacheable" } else { "failed" };
            let fallback = compiled
                .fallback
                .as_deref()
                .map(|reason| format!(" fallback: {reason}"))
                .unwrap_or_default();
            log_event(
                &config,
                store_ref,
                event,
                &invocation,
                compiled.backend,
                elapsed,
                &format!("{reason}{fallback}"),
            );
            compiled.code
        }
        (Ok(_), None) => unreachable!("prepared without a store"),
    }
}
