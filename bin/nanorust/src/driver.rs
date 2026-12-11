use crate::config::{Config, installed_toolchain, nanorust_home};
use crate::wrapper::{cargo_home, workspace_root};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[derive(Debug)]
pub struct Environment {
    pub toolchain: String,
    pub sysroot: PathBuf,
}

fn rustup_toolchain_dir(toolchain: &str) -> Option<PathBuf> {
    let rustup_home = match std::env::var_os("RUSTUP_HOME") {
        Some(home) if !home.is_empty() => PathBuf::from(home),
        _ => crate::config::home_dir().join(".rustup"),
    };
    let host = nanorust::invocation::host_triple();
    for name in [format!("{toolchain}-{host}"), toolchain.to_string()] {
        let directory = rustup_home.join("toolchains").join(&name);
        if directory.join("bin").join("rustc").is_file() && directory.join("bin").join("cargo").is_file() {
            return Some(directory);
        }
    }
    None
}

pub fn locate_toolchain(toolchain: &str) -> Result<Environment, String> {
    if let Some(sysroot) = rustup_toolchain_dir(toolchain) {
        return Ok(Environment {
            toolchain: toolchain.to_string(),
            sysroot,
        });
    }
    let output = Command::new("rustup")
        .args(["run", toolchain, "rustc", "--print", "sysroot"])
        .env_remove("RUSTC_WRAPPER")
        .output()
        .map_err(|error| format!("cannot run rustup: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "toolchain {toolchain} unavailable: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let sysroot = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    if !sysroot.join("bin").join("rustc").is_file() {
        return Err(format!("{} has no bin/rustc", sysroot.display()));
    }
    Ok(Environment {
        toolchain: toolchain.to_string(),
        sysroot,
    })
}

pub fn chosen_toolchain() -> String {
    match std::env::var("NANORUST_TOOLCHAIN") {
        Ok(name) if !name.is_empty() => name,
        _ => installed_toolchain(&nanorust_home()),
    }
}

fn manifest_has_section(text: &str, target: &str) -> bool {
    text.lines().any(|line| {
        let trimmed = line.trim();
        trimmed == target || trimmed.starts_with(&format!("{target}."))
    })
}

fn manifest_has_workspace_exclude(text: &str) -> bool {
    let mut in_ws = false;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with('[') {
            in_ws = trimmed == "[workspace]";
            continue;
        }
        if in_ws
            && let Some((key, _)) = trimmed.split_once('=')
            && key.trim() == "exclude"
        {
            return true;
        }
    }
    false
}

fn manifest_has_no_deps(manifest_dir: &Path) -> bool {
    if manifest_dir.join("build.rs").is_file() {
        return false;
    }
    let Ok(text) = fs::read_to_string(manifest_dir.join("Cargo.toml")) else {
        return false;
    };
    let mut section = "";
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with('[') && trimmed.ends_with(']') {
            section = trimmed;
            if section == "[workspace]" || section.starts_with("[workspace.") {
                return false;
            }
            continue;
        }
        if matches!(section, "[dependencies]" | "[build-dependencies]" | "[dev-dependencies]") || section.ends_with(".dependencies]") {
            return false;
        }
    }
    true
}

fn workspace_of_fast(cwd: &Path, manifest_path: Option<&str>) -> Option<PathBuf> {
    let start = match manifest_path {
        Some(path) => {
            let candidate = Path::new(path);
            let joined = if candidate.is_absolute() {
                candidate.to_path_buf()
            } else {
                cwd.join(candidate)
            };
            let canonical = fs::canonicalize(&joined).unwrap_or(joined);
            if canonical.is_file() {
                canonical.parent()?.to_path_buf()
            } else {
                canonical
            }
        }
        None => fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf()),
    };
    let mut nearest: Option<PathBuf> = None;
    let mut workspace: Option<PathBuf> = None;
    let mut current: Option<&Path> = Some(start.as_path());
    while let Some(dir) = current {
        let manifest = dir.join("Cargo.toml");
        if manifest.is_file() {
            let text = fs::read_to_string(&manifest).ok()?;
            if nearest.is_none() {
                nearest = Some(dir.to_path_buf());
            }
            if manifest_has_section(&text, "[workspace]") {
                if nearest.as_deref() != Some(dir) && manifest_has_workspace_exclude(&text) {
                    return None;
                }
                workspace = Some(dir.to_path_buf());
                break;
            }
        }
        current = dir.parent();
    }
    workspace.or(nearest)
}

fn workspace_of(cargo: &Path, cwd: &Path, manifest_path: Option<&str>) -> Option<(PathBuf, String)> {
    let manifest_dir = match workspace_of_fast(cwd, manifest_path) {
        Some(dir) => dir,
        None => {
            let mut command = Command::new(cargo);
            command
                .args(["locate-project", "--workspace", "--message-format", "plain"])
                .current_dir(cwd);
            if let Some(path) = manifest_path {
                command.args(["--manifest-path", path]);
            }
            let output = command.output().ok()?;
            if !output.status.success() {
                return None;
            }
            let manifest = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
            manifest.parent()?.to_path_buf()
        }
    };
    let base = workspace_root(&manifest_dir, &nanorust::roots::plain(&cargo_home()))?;
    let scoped = crate::worktree::workspace_scope(&manifest_dir);
    let ws = if scoped != manifest_dir {
        scoped.to_str().map(str::to_string).unwrap_or(base)
    } else {
        base
    };
    Some((manifest_dir, ws))
}

#[derive(Default)]
struct Summary {
    events: BTreeMap<String, u64>,
    backends: BTreeMap<String, u64>,
    fallbacks: Vec<String>,
    compile_ms: u128,
    script_runs: u64,
    script_hits: u64,
    script_ms: u128,
    remote_hits: u64,
}

pub fn summarize(log: &Path) -> Option<String> {
    let text = fs::read_to_string(log).ok()?;
    let mut summary = Summary::default();
    for line in text.lines() {
        let mut parts = line.splitn(5, ' ');
        let (Some(event), Some(crate_name), Some(backend), Some(ms)) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
            continue;
        };
        let detail = parts.next().unwrap_or("");
        if crate_name.starts_with("build_script_run:") {
            summary.script_runs += 1;
            if event == "hit" || event == "coalesced" {
                summary.script_hits += 1;
            } else {
                summary.script_ms += ms.parse::<u128>().unwrap_or(0);
            }
            continue;
        }
        *summary.events.entry(event.to_string()).or_default() += 1;
        if event == "hit" && detail.starts_with("remote") {
            summary.remote_hits += 1;
        }
        if event != "hit" && event != "coalesced" {
            *summary.backends.entry(backend.to_string()).or_default() += 1;
            summary.compile_ms += ms.parse::<u128>().unwrap_or(0);
        }
        if detail.contains("fallback: ") {
            summary.fallbacks.push(crate_name.to_string());
        }
    }
    let total: u64 = summary.events.values().sum();
    if total == 0 && summary.script_runs == 0 {
        return None;
    }
    let count = |name: &str| summary.events.get(name).copied().unwrap_or(0);
    let mut sources = Vec::new();
    if summary.remote_hits > 0 {
        sources.push(format!("{} from remote", summary.remote_hits));
    }
    if count("coalesced") > 0 {
        sources.push(format!("{} after waiting on another agent's compile", count("coalesced")));
    }
    let remote = if sources.is_empty() {
        String::new()
    } else {
        format!(" ({})", sources.join(", "))
    };
    let mut line = format!(
        "nanorust: {total} crates: {} restored{remote}, {} compiled and stored, {} not cacheable",
        count("hit") + count("coalesced"),
        count("miss"),
        count("uncacheable") + count("unstored")
    );
    if count("failed") > 0 {
        line.push_str(&format!(", {} failed", count("failed")));
    }
    let backends: Vec<String> = summary.backends.iter().map(|(name, count)| format!("{count} {name}")).collect();
    if !backends.is_empty() {
        line.push_str(&format!(
            "; compiled: {} ({:.1}s summed)",
            backends.join(", "),
            summary.compile_ms as f64 / 1000.0
        ));
    }
    if summary.script_runs > 0 {
        line.push_str(&format!(
            "; build scripts: {} of {} runs restored ({:.1}s run)",
            summary.script_hits,
            summary.script_runs,
            summary.script_ms as f64 / 1000.0
        ));
    }
    summary.fallbacks.sort();
    summary.fallbacks.dedup();
    if !summary.fallbacks.is_empty() {
        line.push_str(&format!("; LLVM fallback: {}", summary.fallbacks.join(" ")));
    }
    Some(line)
}

fn host_crates(config: &Config, cargo: &Path, rustc: &Path, toolchain: &str, manifest_dir: &Path, cargo_args: &[String]) -> Option<String> {
    if manifest_has_no_deps(manifest_dir) {
        return Some(String::new());
    }
    let lock = fs::read(manifest_dir.join("Cargo.lock"))
        .ok()
        .or_else(|| fs::read(manifest_dir.join("Cargo.toml")).ok());
    let cached = lock.as_ref().map(|lock| {
        let mut hasher = nanorust::sha256::Sha256::new();
        hasher.field("ws", manifest_dir.as_os_str().as_encoded_bytes());
        hasher.field("toolchain", toolchain.as_bytes());
        hasher.field("lock", lock);
        config.home.join("hostsets").join(hasher.finish().hex())
    });
    if let Some(cached) = &cached
        && let Ok(text) = fs::read_to_string(cached)
    {
        return Some(text.trim().to_string());
    }
    let mut command = Command::new(cargo);
    command
        .args(["metadata", "--format-version", "1", "--manifest-path"])
        .arg(manifest_dir.join("Cargo.toml"))
        .args(
            cargo_args
                .iter()
                .filter(|arg| matches!(arg.as_str(), "--locked" | "--offline" | "--frozen")),
        )
        .env("RUSTUP_TOOLCHAIN", toolchain)
        .env("RUSTC", rustc)
        .env_remove("RUSTC_WRAPPER")
        .env_remove("CARGO_BUILD_RUSTC_WRAPPER")
        .stdin(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    let output = command.output().ok().filter(|output| output.status.success())?;
    let names = nanorust::hostset::host_crates(&String::from_utf8_lossy(&output.stdout))
        .ok()?
        .join(",");
    if let Some(cached) = &cached
        && let Some(parent) = cached.parent()
    {
        let _ = fs::create_dir_all(parent);
        let _ = crate::store::write_atomic(cached, format!("{names}\n").as_bytes(), 0o644);
    }
    Some(names)
}

fn backend_delegates(config: &Config, backend: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    let Ok(metadata) = fs::metadata(backend) else { return false };
    let mut hasher = nanorust::sha256::Sha256::new();
    hasher.field("path", backend.as_os_str().as_encoded_bytes());
    hasher.field("size", &metadata.size().to_le_bytes());
    hasher.field("mtime", &metadata.mtime_nsec().to_le_bytes());
    hasher.field("mtime-seconds", &metadata.mtime().to_le_bytes());
    let cached = config
        .home
        .join("backend")
        .join(format!("delegate-{}", &hasher.finish().hex()[..16]));
    if let Ok(text) = fs::read_to_string(&cached) {
        return text.trim() == "1";
    }
    let marker = b"NANORUST_DELEGATE_LLVM";
    let found = fs::read(backend).is_ok_and(|bytes| bytes.windows(marker.len()).any(|window| window == marker));
    let _ = fs::create_dir_all(config.home.join("backend"));
    let _ = crate::store::write_atomic(&cached, if found { b"1\n" } else { b"0\n" }, 0o644);
    found
}

fn backend_digest_cached(config: &Config, backend: &Path) -> nanorust::sha256::Digest {
    use std::os::unix::fs::MetadataExt;
    if let Ok(metadata) = fs::metadata(backend) {
        let mut key_hasher = nanorust::sha256::Sha256::new();
        key_hasher.field("path", backend.as_os_str().as_encoded_bytes());
        key_hasher.field("size", &metadata.size().to_le_bytes());
        key_hasher.field("mtime", &metadata.mtime_nsec().to_le_bytes());
        key_hasher.field("mtime-seconds", &metadata.mtime().to_le_bytes());
        let cached = config
            .home
            .join("backend")
            .join(format!("digest-{}", &key_hasher.finish().hex()[..16]));
        if let Ok(text) = fs::read_to_string(&cached)
            && let Some(digest) = nanorust::sha256::Digest::from_hex(text.trim())
        {
            return digest;
        }
        let digest = nanorust::sha256::digest(&fs::read(backend).unwrap_or_default());
        let _ = fs::create_dir_all(config.home.join("backend"));
        let _ = crate::store::write_atomic(&cached, format!("{}\n", digest.hex()).as_bytes(), 0o644);
        return digest;
    }
    nanorust::sha256::digest(&fs::read(backend).unwrap_or_default())
}

fn rustdoc_link(exe: &Path) -> Option<PathBuf> {
    named_link(exe, "rustdoc")
}

fn native_link(home: &Path, exe: &Path, name: &str) -> Option<PathBuf> {
    let directory = home.join("native");
    fs::create_dir_all(&directory).ok()?;
    let link = directory.join(name);
    if fs::read_link(&link).ok().as_deref() == Some(exe) {
        return Some(link);
    }
    let temporary = directory.join(crate::store::temporary_name(name));
    std::os::unix::fs::symlink(exe, &temporary).ok()?;
    fs::rename(&temporary, &link).ok()?;
    Some(link)
}

fn named_link(exe: &Path, name: &str) -> Option<PathBuf> {
    let directory = exe.parent()?;
    let link = directory.join(name);
    let target = fs::read_link(exe).unwrap_or_else(|_| exe.to_path_buf());
    if fs::read_link(&link).ok().as_deref() == Some(target.as_path()) {
        return Some(link);
    }
    let temporary = directory.join(crate::store::temporary_name(name));
    std::os::unix::fs::symlink(&target, &temporary).ok()?;
    fs::rename(&temporary, &link).ok()?;
    Some(link)
}

pub struct Prepared {
    pub command: Command,
    pub log: PathBuf,
    pub cargo: PathBuf,
}

fn choice_wrapper(config: &Config, exe: &Path, llvm: bool, ir_libraries: bool) -> Option<PathBuf> {
    let mut hasher = nanorust::sha256::Sha256::new();
    hasher.field("exe", exe.as_os_str().as_encoded_bytes());
    hasher.field(
        "mode",
        if llvm || config.mode == nanorust::policy::Mode::Llvm {
            b"llvm"
        } else {
            b"auto"
        },
    );
    if let Some(backend) = &config.backend {
        let installed = backend
            .parent()
            .filter(|parent| parent.parent() == Some(config.home.join("backend").as_path()))
            .and_then(|parent| parent.file_name()?.to_str())
            .and_then(nanorust::sha256::Digest::from_hex);
        let digest = installed.unwrap_or_else(|| backend_digest_cached(config, backend));
        hasher.field("backend", &digest.0);
    }
    let mut crates = config.llvm_crates.clone();
    crates.sort();
    for name in &crates {
        hasher.field("llvm-crate", name.as_bytes());
    }
    for name in [
        "NANORUST_THREADS",
        "NANORUST_RUSTC_FLAGS",
        "NANORUST_ATTEMPT_SECONDS",
        "NANORUST_HOST_UNITS",
        "NANORUST_OPT_GATE",
        "NANORUST_COLD_FRONT",
        "NANORUST_NO_RUSTC",
        "NANORUST_TRACE_RUSTC",
    ] {
        hasher.field(name, std::env::var(name).unwrap_or_default().as_bytes());
    }
    hasher.field("ir-libraries", &[u8::from(ir_libraries)]);
    let stamp = hasher.finish().hex();
    let directory = config.home.join("wrappers").join(&stamp[..16]);
    let link = directory.join("nanorust");
    if fs::read_link(&link).ok().as_deref() == Some(exe) {
        return Some(link);
    }
    fs::create_dir_all(&directory).ok()?;
    let temporary = directory.join(crate::store::temporary_name("link"));
    std::os::unix::fs::symlink(exe, &temporary).ok()?;
    fs::rename(&temporary, &link).ok()?;
    Some(link)
}

pub fn cargo_command_with(
    cargo_args: &[String],
    llvm: bool,
    no_store: bool,
    llvm_crates: Option<&[String]>,
    ir_wanted: bool,
) -> Result<Prepared, String> {
    let environment = locate_toolchain(&chosen_toolchain())?;
    let cargo = {
        let candidate = environment.sysroot.join("bin").join("cargo");
        if candidate.is_file() {
            candidate
        } else if let Some(from_env) = std::env::var_os("CARGO") {
            PathBuf::from(from_env)
        } else {
            PathBuf::from("cargo")
        }
    };
    let rustc = environment.sysroot.join("bin").join("rustc");
    let real_exe = std::env::current_exe().map_err(|error| format!("cannot find own executable: {error}"))?;
    if let Ok(wrapper) = std::env::var("RUSTC_WRAPPER")
        && !wrapper.is_empty()
        && Path::new(&wrapper) != real_exe
    {
        eprintln!("nanorust: warning: RUSTC_WRAPPER={wrapper} replaced by nanorust");
    }
    let mut config = Config::from_env();
    if !no_store {
        crate::daemon::ensure(&config.home);
    }
    if let Some(crates) = llvm_crates {
        config.llvm_crates = crates.to_vec();
    }
    let ir_libraries = ir_wanted && config.llvm_crates.is_empty() && std::env::var("NANORUST_IR_LIBRARIES").is_ok_and(|value| value == "1");
    let exe = choice_wrapper(&config, &real_exe, llvm, ir_libraries).unwrap_or(real_exe.clone());
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let manifest_path = cargo_args
        .iter()
        .position(|arg| arg == "--manifest-path")
        .and_then(|index| cargo_args.get(index + 1))
        .map(String::as_str);
    let workspace = workspace_of(&cargo, &cwd, manifest_path);
    let logs = config.home.join("logs");
    let _ = fs::create_dir_all(&logs);
    let log = logs.join(format!(
        "build-{}-{}.log",
        std::process::id(),
        if llvm { "llvm" } else { "nanorust" }
    ));
    let _ = fs::remove_file(&log);
    let mut command = Command::new(&cargo);
    command
        .args(cargo_args)
        .env("RUSTUP_TOOLCHAIN", &environment.toolchain)
        .env("RUSTC", &rustc)
        .env("RUSTC_WRAPPER", &exe)
        .env("NANORUST_WRAPPER", "1")
        .env("NANORUST_BUILD_LOG", &log)
        .env_remove("CARGO_BUILD_RUSTC_WRAPPER");
    if let Some((_, ws)) = &workspace {
        command.env("NANORUST_WS", ws);
    }
    let rustdoc = environment.sysroot.join("bin").join("rustdoc");
    if std::env::var_os("RUSTDOC").is_none()
        && let Some(link) = rustdoc_link(&exe)
    {
        command.env("RUSTDOC", link).env("NANORUST_RUSTDOC", &rustdoc);
    }
    let native_variables = [
        "CC",
        "CXX",
        "AR",
        "TARGET_CC",
        "TARGET_CXX",
        "TARGET_AR",
        "HOST_CC",
        "HOST_CXX",
        "HOST_AR",
    ];
    let custom_native = std::env::vars().any(|(name, _)| {
        native_variables.contains(&name.as_str()) || name.starts_with("CC_") || name.starts_with("CXX_") || name.starts_with("AR_")
    });
    if !llvm
        && cfg!(target_os = "linux")
        && !custom_native
        && std::env::var("NANORUST_NATIVE_PIPELINE").map_or(true, |value| value != "0")
        && let (Some(cc), Some(cxx), Some(ar)) = (
            native_link(&config.home, &real_exe, "nanorust-cc"),
            native_link(&config.home, &real_exe, "nanorust-c++"),
            native_link(&config.home, &real_exe, "nanorust-ar"),
        )
    {
        command
            .env("CC", cc)
            .env("CXX", cxx)
            .env("AR", ar)
            .env("NANORUST_NATIVE_PENDING", "1");
    }
    let host_opt = std::env::var("NANORUST_HOST_OPT").map_or(true, |value| value != "0");
    let host_manifest = workspace
        .as_ref()
        .filter(|_| host_opt && !llvm && config.mode == nanorust::policy::Mode::Auto && std::env::var_os("NANORUST_HOST_CRATES").is_none())
        .map(|(manifest_dir, _)| manifest_dir.as_path());
    let check_delegates = std::env::var_os("NANORUST_PIPELINE").is_none() && !llvm;
    let (host_result, delegates, tc_result, store_probe) = std::thread::scope(|scope| {
        let host_handle = host_manifest.map(|manifest_dir| {
            let started = Instant::now();
            let config = &config;
            let cargo = &cargo;
            let rustc = &rustc;
            let toolchain = &environment.toolchain;
            scope.spawn(move || {
                (
                    host_crates(config, cargo, rustc, toolchain, manifest_dir, cargo_args),
                    started.elapsed(),
                )
            })
        });
        let delegates_handle = (check_delegates && config.backend.is_some()).then(|| {
            let config = &config;
            let backend = config.backend.as_deref().expect("checked");
            scope.spawn(move || backend_delegates(config, backend))
        });
        let tc_handle = {
            let home = &config.home;
            let rustc = &rustc;
            scope.spawn(move || crate::toolchain::identify(home, rustc).ok())
        };
        let store_handle = config.store.as_deref().map(|store_dir| {
            let backend = config.backend.as_deref();
            scope.spawn(move || {
                let store = crate::store::Store::open(store_dir).ok()?;
                let backend_digest = backend.and_then(|b| store.file_digest(b).ok()).map(|d| d.hex());
                let linker_id = crate::toolchain::linker_identity(&store, None).ok();
                Some((backend_digest, linker_id))
            })
        });
        let host_result = host_handle.and_then(|h| h.join().ok());
        let delegates = delegates_handle.is_none_or(|h| h.join().unwrap_or(false));
        let tc_result = tc_handle.join().ok().flatten();
        let store_probe = store_handle.and_then(|h| h.join().ok()).flatten();
        (host_result, delegates, tc_result, store_probe)
    });
    if let Some((names, elapsed)) = host_result {
        if config.debug {
            eprintln!(
                "nanorust: debug: {} host crates built optimized ({:.2}s)",
                names
                    .as_deref()
                    .map_or(0, |names| names.split(',').filter(|name| !name.is_empty()).count()),
                elapsed.as_secs_f64()
            );
        }
        if let Some(names) = names {
            command.env("NANORUST_HOST_CRATES", names);
        }
    }
    if llvm {
        command.env("NANORUST_MODE", "llvm");
    }
    if llvm_crates.is_some() {
        command.env("NANORUST_LLVM_CRATES", config.llvm_crates.join(","));
    }
    if !ir_libraries {
        command.env("NANORUST_IR_LIBRARIES", "0");
    }
    if check_delegates && config.backend.is_some() && !delegates {
        command.env("NANORUST_PIPELINE", "0");
    }
    if no_store {
        command.env("NANORUST_NO_STORE", "1");
    }
    let requested_target = requested_target_triple(cargo_args);
    if !no_store
        && !llvm
        && crate::fnstore::enabled()
        && std::env::var_os(crate::fnstore::ENV_ROOT).is_none()
        && let Some(store) = &config.store
    {
        command.env(crate::fnstore::ENV_ROOT, crate::fnstore::root(store));
        if std::env::var_os(crate::fnstore::ENV_IDENTITIES).is_none() && crate::fnstore::identities_supported(requested_target.as_deref()) {
            command.env(crate::fnstore::ENV_IDENTITIES, "1");
        }
    }
    if let Some(tc) = tc_result {
        command
            .env("NANORUST_CACHED_RUSTC", &rustc)
            .env("NANORUST_CACHED_SYSROOT", &tc.sysroot)
            .env("NANORUST_CACHED_VERSION", &tc.version);
    }
    if let Some((backend_digest, linker_id)) = store_probe {
        if let (Some(backend), Some(digest)) = (&config.backend, backend_digest) {
            command
                .env("NANORUST_CACHED_BACKEND_PATH", backend)
                .env("NANORUST_CACHED_BACKEND_DIGEST", digest);
        }
        if let Some(linker_id) = linker_id {
            command
                .env("NANORUST_CACHED_LINKER_KEY", "cc")
                .env("NANORUST_CACHED_LINKER_ID", linker_id);
        }
    }
    if config.backend.is_none() && !llvm && config.debug {
        eprintln!("nanorust: debug: no backend installed, every crate builds with LLVM (run 'nanorust setup')");
    }
    Ok(Prepared { command, log, cargo })
}

fn note_backend_change(config: &Config, llvm: bool) {
    if llvm || config.mode == nanorust::policy::Mode::Llvm {
        return;
    }
    let Some(backend) = &config.backend else { return };
    let current = backend.display().to_string();
    let record = config.home.join("backend").join("last-used");
    let previous = fs::read_to_string(&record).ok().map(|text| text.trim().to_string());
    if previous.as_deref() == Some(current.as_str()) {
        return;
    }
    if let Some(previous) = previous {
        eprintln!(
            "nanorust: note: the backend changed since the last build in {}: {previous} -> {current}",
            config.home.display()
        );
    }
    let _ = fs::create_dir_all(config.home.join("backend"));
    let _ = crate::store::write_atomic(&record, format!("{current}\n").as_bytes(), 0o644);
}

fn run_collecting(command: &mut Command) -> std::io::Result<(std::process::ExitStatus, crate::noop::Units)> {
    let mut child = command.spawn()?;
    let mut units = crate::noop::Units::default();
    if let Some(stdout) = child.stdout.take() {
        use std::io::{BufRead, Write};
        let mut out = std::io::stdout().lock();
        for line in std::io::BufReader::new(stdout).lines().map_while(Result::ok) {
            if line.starts_with("{\"reason\"") {
                units.take(&line);
            } else {
                let _ = writeln!(out, "{line}");
            }
        }
    }
    Ok((child.wait()?, units))
}

fn ir_marker(cargo_args: &[String], llvm: bool) -> Option<PathBuf> {
    let config = Config::from_env();
    let backend = config.backend.as_ref()?;
    let mut hasher = nanorust::sha256::Sha256::new();
    hasher.field("cwd", std::env::current_dir().ok()?.as_os_str().as_encoded_bytes());
    for arg in cargo_args {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.field("llvm", &[u8::from(llvm)]);
    hasher.field("backend", backend.as_os_str().as_encoded_bytes());
    Some(config.home.join("ir-libraries-off").join(&hasher.finish().hex()[..32]))
}

pub fn cargo(args: &[String]) -> i32 {
    let mut cargo_args = Vec::with_capacity(args.len());
    let mut llvm = false;
    let mut no_store = false;
    let mut cold_front = false;
    let mut no_rustc = false;
    let mut trace_rustc = false;
    let mut jit = false;
    let mut passthrough = false;
    for arg in args {
        if !passthrough && arg == "--llvm" {
            llvm = true;
        } else if !passthrough && arg == "--no-store" {
            no_store = true;
        } else if !passthrough && arg == "--cold-front" {
            cold_front = true;
        } else if !passthrough && arg == "--no-rustc" {
            no_rustc = true;
            cold_front = true;
        } else if !passthrough && arg == "--trace-rustc" {
            trace_rustc = true;
        } else if !passthrough && arg == "--jit" {
            jit = true;
        } else {
            if arg == "--" {
                passthrough = true;
            }
            cargo_args.push(arg.clone());
        }
    }
    if no_rustc {
        unsafe {
            std::env::set_var("NANORUST_NO_RUSTC", "1");
            std::env::set_var("NANORUST_COLD_FRONT", "1");
        }
    } else if cold_front {
        unsafe {
            std::env::set_var("NANORUST_COLD_FRONT", "1");
        }
    }
    if trace_rustc {
        unsafe {
            std::env::set_var("NANORUST_TRACE_RUSTC", "1");
        }
    }
    let test_jit = if jit || Config::from_env().test_jit {
        crate::runfast::JitTestMode::Force
    } else if std::env::var("NANORUST_TEST_JIT").ok().as_deref() == Some("0") {
        crate::runfast::JitTestMode::Off
    } else {
        crate::runfast::JitTestMode::Auto
    };
    if let Some(code) = crate::runfast::run(&cargo_args, llvm, no_store, test_jit) {
        return code;
    }
    let journal = crate::noop::plan(&cargo_args, llvm, no_store);
    let mut stale_info: Option<crate::noop::StaleInfo> = None;
    let mut deferred_restore = false;
    if let Some(plan) = &journal {
        let hit = match crate::noop::fresh_with_hint(plan) {
            Ok(line) => Some(line),
            Err(info) => {
                if info.changed_rs.is_some() && crate::direct::units_path(plan).is_file() {
                    deferred_restore = true;
                    stale_info = Some(info);
                    None
                } else {
                    let restored = crate::noop::restore_with_hint(plan, info.first_stale.as_deref());
                    if restored.is_none() {
                        stale_info = Some(info);
                    }
                    restored
                }
            }
        };
        if let Some(line) = hit {
            eprintln!("{line}");
            return 0;
        }
    }
    if let Some(plan) = &journal {
        match crate::direct::rebuild_with_hint(plan, stale_info.as_ref(), deferred_restore) {
            crate::direct::Outcome::Built(line) => {
                eprintln!("{line}");
                return 0;
            }
            crate::direct::Outcome::Failed(code) => return code,
            crate::direct::Outcome::Cargo(reason) => {
                if deferred_restore
                    && let Some(line) =
                        crate::noop::restore_with_hint(plan, stale_info.as_ref().and_then(|info| info.first_stale.as_deref()))
                {
                    eprintln!("{line}");
                    return 0;
                }
                if Config::from_env().debug {
                    eprintln!("nanorust: debug: cargo runs: {reason}");
                }
            }
        }
    }
    let ir_marker = ir_marker(&cargo_args, llvm);
    let ir_off = ir_marker.as_ref().is_some_and(|marker| marker.is_file());
    let mut prepared = match cargo_command_with(&cargo_args, llvm, no_store, None, !ir_off) {
        Ok(prepared) => prepared,
        Err(error) => {
            eprintln!("nanorust: {error}\nnanorust: run 'nanorust doctor'");
            return 1;
        }
    };
    if std::env::var_os("CARGO_TARGET_DIR").is_none() && std::env::var("NANORUST_CONCURRENT_FALLBACK").is_ok_and(|v| v == "1") {
        let pid_target = format!("target-{}", std::process::id());
        prepared.command.env("CARGO_TARGET_DIR", &pid_target);
    }
    note_backend_change(&Config::from_env(), llvm);
    let clock = Instant::now();
    let started_nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |elapsed| i64::try_from(elapsed.as_nanos()).unwrap_or(i64::MAX));
    let driver_env: Vec<(String, String)> = prepared
        .command
        .get_envs()
        .filter_map(|(name, value)| {
            let name = name.to_str()?;
            if crate::direct::DROPPED.contains(&name) {
                return None;
            }
            Some((name.to_string(), value?.to_str()?.to_string()))
        })
        .collect();
    let units_dir = journal
        .as_ref()
        .map(|plan| plan.path.with_extension(format!("units-{}", std::process::id())));
    if let Some(plan) = &journal {
        crate::noop::forget(plan);
        prepared
            .command
            .arg("--message-format=json-render-diagnostics")
            .stdout(std::process::Stdio::piped());
        if let Some(directory) = &units_dir
            && fs::create_dir_all(directory).is_ok()
        {
            prepared.command.env("NANORUST_UNITS_DIR", directory);
        }
    }
    prepared.command.env("NANORUST_DRIVER_RETRY", "1");
    let (mut status, mut units) = match run_collecting(&mut prepared.command) {
        Ok(outcome) => outcome,
        Err(error) => {
            eprintln!("nanorust: cannot run {}: {error}", prepared.cargo.display());
            return 1;
        }
    };
    let mut log_text = fs::read_to_string(&prepared.log).unwrap_or_default();
    let initial_round = parse_round_log(&log_text);
    let mut lto_fallback = initial_round.lto_fallback;
    let mut seen_fallback_crates = initial_round.all_fallback_crates;
    let mut seen_failed_units = initial_round.failed_fallback_units.clone();
    let mut pending_failed_units = initial_round.failed_fallback_units;
    let mut cleanup_retries_left: usize = 1;
    let mut keep_going_added = false;
    for attempt in 0..RETRY_ROUNDS_MAX {
        if status.success() || lto_fallback || (attempt == 0 && pending_failed_units.is_empty()) {
            break;
        }
        if attempt == 0 && !keep_going_added && supports_keep_going(&cargo_args) {
            let mut retry_args = with_keep_going(&cargo_args);
            if journal.is_some() {
                retry_args.push("--message-format=json-render-diagnostics".to_string());
            }
            if let Ok(mut rebuilt) = cargo_command_with(&retry_args, llvm, no_store, None, !ir_off) {
                if journal.is_some() {
                    rebuilt.command.stdout(std::process::Stdio::piped());
                    if let Some(directory) = &units_dir {
                        rebuilt.command.env("NANORUST_UNITS_DIR", directory);
                    }
                }
                rebuilt.command.env("NANORUST_DRIVER_RETRY", "1");
                rebuilt.log = prepared.log.clone();
                rebuilt.command.env("NANORUST_BUILD_LOG", &prepared.log);
                prepared = rebuilt;
                keep_going_added = true;
            }
        }
        let retry_crates: Vec<&str> = seen_fallback_crates.iter().map(String::as_str).collect();
        prepared.command.env("NANORUST_PIPELINE", "0");
        prepared.command.env("NANORUST_RETRY_LLVM_CRATES", retry_crates.join(","));
        let _ = fs::remove_file(&prepared.log);
        (status, units) = match run_collecting(&mut prepared.command) {
            Ok(outcome) => outcome,
            Err(error) => {
                eprintln!("nanorust: cannot run {}: {error}", prepared.cargo.display());
                return 1;
            }
        };
        log_text = fs::read_to_string(&prepared.log).unwrap_or_default();
        let next = parse_round_log(&log_text);
        lto_fallback = next.lto_fallback;
        seen_fallback_crates.extend(next.all_fallback_crates);
        if status.success() || lto_fallback {
            break;
        }
        let has_new_unit = !next.failed_fallback_units.is_subset(&seen_failed_units);
        let retired_prev = pending_failed_units.iter().any(|unit| next.succeeded_units.contains(unit));
        seen_failed_units.extend(next.failed_fallback_units.iter().cloned());
        pending_failed_units = next.failed_fallback_units;
        if has_new_unit || (!pending_failed_units.is_empty() && retired_prev) {
            continue;
        }
        if pending_failed_units.is_empty() && retired_prev && !next.failed_other_units.is_empty() && cleanup_retries_left > 0 {
            cleanup_retries_left -= 1;
            continue;
        }
        break;
    }
    if !status.success() && lto_fallback && std::env::var_os("NANORUST_IR_LIBRARIES").is_none() {
        let _ = fs::remove_file(&prepared.log);
        prepared = match cargo_command_with(&cargo_args, llvm, no_store, None, false) {
            Ok(prepared) => prepared,
            Err(error) => {
                eprintln!("nanorust: {error}");
                return 1;
            }
        };
        if journal.is_some() {
            prepared
                .command
                .arg("--message-format=json-render-diagnostics")
                .stdout(std::process::Stdio::piped());
            if let Some(directory) = &units_dir {
                prepared.command.env("NANORUST_UNITS_DIR", directory);
            }
        }
        if !seen_fallback_crates.is_empty() {
            let retry_crates: Vec<&str> = seen_fallback_crates.iter().map(String::as_str).collect();
            prepared.command.env("NANORUST_RETRY_LLVM_CRATES", retry_crates.join(","));
        }
        prepared.command.env("NANORUST_PIPELINE", "0");
        (status, units) = match run_collecting(&mut prepared.command) {
            Ok(outcome) => outcome,
            Err(error) => {
                eprintln!("nanorust: cannot run {}: {error}", prepared.cargo.display());
                return 1;
            }
        };
        if status.success()
            && let Some(marker) = &ir_marker
        {
            let _ = crate::store::write_atomic(marker, b"an LTO crate of this build links through LLVM\n", 0o644);
        }
    }
    if let Some(plan) = &journal
        && status.success()
    {
        match crate::noop::record(plan, &units, started_nanos, units_dir.as_deref(), driver_env) {
            Ok(count) if Config::from_env().debug => eprintln!("nanorust: debug: journal of {count} inputs and outputs"),
            Ok(_) => {}
            Err(reason) if Config::from_env().debug => eprintln!("nanorust: debug: no journal: {reason}"),
            Err(_) => {}
        }
    }
    if let Some(directory) = &units_dir {
        let _ = fs::remove_dir_all(directory);
    }
    if std::env::var("NANORUST_QUIET").is_err()
        && let Some(line) = summarize(&prepared.log)
    {
        eprintln!("{line}; wall {:.2}s", clock.elapsed().as_secs_f64());
    }
    let _ = fs::remove_file(&prepared.log);
    status.code().unwrap_or(1)
}

fn requested_target_triple(cargo_args: &[String]) -> Option<String> {
    let mut index = 0usize;
    while index < cargo_args.len() {
        let arg = &cargo_args[index];
        if arg == "--" {
            break;
        }
        if arg == "--target" {
            return cargo_args.get(index + 1).cloned();
        }
        if let Some(rest) = arg.strip_prefix("--target=") {
            return Some(rest.to_string());
        }
        index += 1;
    }
    None
}

const RETRY_ROUNDS_MAX: usize = 16;

#[derive(Default)]
struct RoundLog {
    failed_fallback_units: std::collections::BTreeSet<String>,
    failed_other_units: std::collections::BTreeSet<String>,
    all_fallback_crates: std::collections::BTreeSet<String>,
    succeeded_units: std::collections::BTreeSet<String>,
    lto_fallback: bool,
}

fn parse_round_log(log_text: &str) -> RoundLog {
    let mut round = RoundLog::default();
    for line in log_text.lines() {
        let mut parts = line.splitn(5, ' ');
        let (Some(event), Some(crate_name), Some(_backend), Some(_ms)) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
            continue;
        };
        if crate_name.starts_with("build_script_run:") {
            continue;
        }
        let detail = parts.next().unwrap_or("");
        let unit = detail.split_whitespace().find_map(|token| token.strip_prefix("unit="));
        let unit_key = match unit {
            Some(id) if !id.is_empty() => format!("{crate_name}:{id}"),
            _ => crate_name.to_string(),
        };
        let has_fallback = detail.contains("fallback: ");
        if detail.contains("lto fallback: ") {
            round.lto_fallback = true;
        }
        if has_fallback {
            round.all_fallback_crates.insert(crate_name.to_string());
        }
        match event {
            "failed" => {
                if has_fallback {
                    round.failed_fallback_units.insert(unit_key);
                } else {
                    round.failed_other_units.insert(unit_key);
                }
            }
            "hit" | "miss" | "unstored" | "uncacheable" => {
                round.succeeded_units.insert(unit_key);
            }
            _ => {}
        }
    }
    round
}

fn supports_keep_going(cargo_args: &[String]) -> bool {
    let Some(subcommand) = cargo_args.first().map(String::as_str) else {
        return false;
    };
    if !matches!(subcommand, "build" | "b" | "check" | "c" | "test" | "t" | "bench" | "clippy") {
        return false;
    }
    for arg in cargo_args.iter().skip(1) {
        if arg == "--" {
            break;
        }
        if arg == "--keep-going" {
            return false;
        }
    }
    true
}

fn with_keep_going(cargo_args: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(cargo_args.len() + 1);
    let mut inserted = false;
    for arg in cargo_args {
        if !inserted && arg == "--" {
            out.push("--keep-going".to_string());
            inserted = true;
        }
        out.push(arg.clone());
    }
    if !inserted {
        out.push("--keep-going".to_string());
    }
    out
}
