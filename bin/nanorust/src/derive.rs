use crate::depinfo;
use crate::invocation::Invocation;
use crate::key::{self, Manifest, PreKeyInput};
use crate::relocate::{self, Anchors};
use crate::roots::{Root, Roots};
use crate::sha256::Digest;
use std::collections::BTreeMap;

pub const NATIVE_FILES_MAX: usize = 4096;
pub const NATIVE_DIRECTORY_BYTES_MAX: u64 = 2 * 1024 * 1024 * 1024;
pub const OUT_DIR_PLACEHOLDER: &str = relocate::OUT_DIR_TOKEN;

pub const DRIVER_VARIABLES: [&str; 71] = [
    "NANORUST_FNCACHE",
    "NANORUST_FNCACHE_SALT",
    "NANORUST_FNCACHE_STATS",
    "NANORUST_FNCACHE_MISSES",
    "NANORUST_FNIDS",
    "NANORUST_WRAPPER",
    "NANORUST_WS",
    "NANORUST_HOME",
    "NANORUST_STORE",
    "NANORUST_NO_STORE",
    "NANORUST_BUILD_LOG",
    "NANORUST_MODE",
    "NANORUST_LLVM_CRATES",
    "NANORUST_BACKEND",
    "NANORUST_DEBUG",
    "NANORUST_TOOLCHAIN",
    "NANORUST_QUIET",
    "NANORUST_SOURCE",
    "NANORUST_INCREMENTAL_STORE",
    "NANORUST_STORE_MAX_SIZE",
    "NANORUST_LINKER",
    "NANORUST_BACKEND_BY_PATH",
    "NANORUST_MONO_CACHE",
    "NANORUST_MONO_CACHE_LOG",
    "NANORUST_DETACHED_RECORD",
    "NANORUST_MONO_DIR",
    "NANORUST_FASTPATH",
    "NANORUST_EXPORT",
    "NANORUST_EXPORT_EXTERN",
    "NANORUST_HOST_CRATES",
    "NANORUST_HOST_OPT",
    "NANORUST_REMOTE",
    "NANORUST_REMOTE_PUSH",
    "NANORUST_REMOTE_TOKEN",
    "NANORUST_REMOTE_TOKEN_FILE",
    "NANORUST_UPSTREAM_TOKEN",
    "NANORUST_WRITE_TOKENS",
    "NANORUST_READ_TOKENS",
    "NANORUST_TELEMETRY",
    "NANORUST_TELEMETRY_JSON",
    "NANORUST_NODE_TIER",
    "NANORUST_NODE_DIR",
    "NANORUST_NODE_IDLE_SECONDS",
    "NANORUST_NODE_MAX_SIZE",
    "NANORUST_HOST_UNITS",
    "NANORUST_RUSTDOC",
    "NANORUST_JOURNAL",
    "NANORUST_COMPONENTS",
    "NANORUST_UNITS_DIR",
    "NANORUST_TIMING",
    "NANORUST_DEBUG_KEYS",
    "NANORUST_OPT_GATE",
    "NANORUST_NATIVE_PENDING",
    "NANORUST_NATIVE_PIPELINE",
    "NANORUST_REAL_CC",
    "NANORUST_REAL_CXX",
    "NANORUST_REAL_AR",
    "NANORUST_RUN_RECORD",
    "NANORUST_RECORDS_SYSROOT",
    "NANORUST_DRIVER_RETRY",
    "NANORUST_RETRY_LLVM_CRATES",
    "NANORUST_MAX_THREADS",
    "NANORUST_ALLOW_THP",
    "NANORUST_FULL_DEBUG",
    "NANORUST_CACHED_RUSTC",
    "NANORUST_CACHED_SYSROOT",
    "NANORUST_CACHED_VERSION",
    "NANORUST_CACHED_BACKEND_PATH",
    "NANORUST_CACHED_BACKEND_DIGEST",
    "NANORUST_CACHED_LINKER_KEY",
    "NANORUST_CACHED_LINKER_ID",
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Missing,
    File,
    Directory,
}

pub trait Facts {
    fn variables(&self) -> Vec<(String, String)>;
    fn variable(&self, name: &str) -> Option<String>;
    fn digest(&self, path: &str) -> Result<Digest, String>;
    fn kind(&self, path: &str) -> Kind;
    fn list(&self, directory: &str) -> Vec<(String, u64)>;
    fn modified_nanos(&self, path: &str) -> Result<i128, String>;
    fn walk(&self, directory: &str, skip: &[&str]) -> Result<Vec<String>, String>;
    fn identity(&self, digest: &Digest) -> Digest {
        *digest
    }
    fn rlib_rmeta_digest(&self, path: &str) -> Option<Digest> {
        rlib_rmeta_digest(path)
    }
}

pub fn keyed_variable(name: &str) -> bool {
    if name == "CARGO_MAKEFLAGS" || name.starts_with("CARGO_TERM_") || name == "CARGO_HTTP_CAINFO" {
        return false;
    }
    if name.starts_with("NANORUST_") {
        return !DRIVER_VARIABLES.contains(&name);
    }
    name.starts_with("CARGO_")
        || matches!(
            name,
            "CARGO"
                | "OUT_DIR"
                | "RUSTC_BOOTSTRAP"
                | "MACOSX_DEPLOYMENT_TARGET"
                | "IPHONEOS_DEPLOYMENT_TARGET"
                | "SDKROOT"
                | "LIBRARY_PATH"
        )
}

pub fn under(path: &str, root: &str) -> bool {
    path == root || (path.starts_with(root) && path.as_bytes().get(root.len()) == Some(&b'/'))
}

pub fn absolute(cwd: &str, path: &str) -> String {
    if path.starts_with('/') {
        path.to_string()
    } else {
        format!("{cwd}/{path}")
    }
}

pub fn clean_path(path: &str) -> String {
    if !path.contains("/.") && !path.contains("//") {
        return path.to_string();
    }
    let absolute = path.starts_with('/');
    let mut parts: Vec<&str> = Vec::new();
    for segment in path.split('/') {
        match segment {
            "" | "." => {}
            ".." => {
                if !parts.is_empty() && parts.last() != Some(&"..") {
                    parts.pop();
                } else if !absolute {
                    parts.push("..");
                }
            }
            other => parts.push(other),
        }
    }
    if absolute {
        if parts.is_empty() {
            "/".to_string()
        } else {
            format!("/{}", parts.join("/"))
        }
    } else if parts.is_empty() {
        ".".to_string()
    } else {
        parts.join("/")
    }
}

pub struct Identity<'a> {
    pub toolchain: &'a str,
    pub backend: &'a str,
    pub linker: &'a str,
}

pub struct Derived {
    pub pre_key: Digest,
    pub relocatable: Digest,
    pub args: Vec<String>,
}

pub fn pre_key(invocation: &Invocation, roots: &Roots, cwd: &str, identity: &Identity<'_>, facts: &dyn Facts) -> Result<Derived, String> {
    assert!(cwd.starts_with('/'));
    let normalize = |text: &str| roots.normalize(text);
    let args: Vec<String> = key::key_args(&invocation.args).iter().map(|arg| normalize(arg)).collect();
    let mut env: BTreeMap<String, String> = BTreeMap::new();
    for (name, value) in facts.variables() {
        if keyed_variable(&name) {
            env.insert(name, normalize(&value));
        }
    }
    let env: Vec<(String, String)> = env.into_iter().collect();
    let mut inputs: Vec<(String, Digest)> = Vec::new();
    for item in &invocation.externs {
        if let Some(path) = &item.path {
            let digest = facts
                .digest(&absolute(cwd, path))
                .map_err(|error| format!("extern {}: {error}", item.name))?;
            inputs.push((normalize(path), digest));
        }
    }
    if let Some(path) = &invocation.codegen_backend {
        let digest = facts
            .digest(&absolute(cwd, path))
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
        let files = facts.list(&real);
        if files.len() > NATIVE_FILES_MAX {
            return Err(format!("native search path {real} has over {NATIVE_FILES_MAX} files"));
        }
        let total: u64 = files.iter().map(|(_, bytes)| bytes).sum();
        if total > NATIVE_DIRECTORY_BYTES_MAX {
            return Err(format!("native search path {real} holds over {NATIVE_DIRECTORY_BYTES_MAX} bytes"));
        }
        assert!(files.windows(2).all(|pair| pair[0].0 < pair[1].0));
        for (file, _) in files {
            let digest = facts.digest(&file)?;
            inputs.push((normalize(&file), digest));
        }
    }
    for argument in &invocation.link_args {
        for token in argument.split([',', '=', ' ', ':']) {
            if !token.contains('/') {
                continue;
            }
            let bytes = token.as_bytes();
            let token = if bytes.len() > 2 && bytes[0] == b'-' && bytes[1].is_ascii_alphabetic() && bytes[2] == b'/' {
                &token[2..]
            } else {
                token
            };
            let real = absolute(cwd, token);
            match facts.kind(&real) {
                Kind::Directory => return Err(format!("linker argument names directory {real}")),
                Kind::File => inputs.push((normalize(&real), facts.digest(&real)?)),
                Kind::Missing => {}
            }
        }
    }
    for manifest in [facts.variable("CARGO_MANIFEST_PATH"), Some(format!("{cwd}/Cargo.toml"))]
        .into_iter()
        .flatten()
    {
        if facts.kind(&manifest) == Kind::File {
            inputs.push((normalize(&manifest), facts.digest(&manifest)?));
        }
    }
    let normalized_cwd = normalize(cwd);
    let pre_key = key::pre_key(&PreKeyInput {
        toolchain: identity.toolchain,
        backend: identity.backend,
        args: &args,
        cwd: &normalized_cwd,
        env: &env,
        inputs: &inputs,
        linker: identity.linker,
    });
    let identified: Vec<(String, Digest)> = inputs.iter().map(|(path, digest)| (path.clone(), facts.identity(digest))).collect();
    let relocatable = key::pre_key(&PreKeyInput {
        toolchain: identity.toolchain,
        backend: identity.backend,
        args: &args,
        cwd: &normalized_cwd,
        env: &env,
        inputs: &identified,
        linker: identity.linker,
    });
    Ok(Derived {
        pre_key,
        relocatable,
        args,
    })
}

pub fn program(relocatable: &Digest, manifest: &Manifest, facts: &dyn Facts) -> Digest {
    let identified = Manifest {
        files: manifest
            .files
            .iter()
            .map(|(path, digest)| (path.clone(), facts.identity(digest)))
            .collect(),
        env: manifest.env.clone(),
        pins: Vec::new(),
    };
    key::program_identity(relocatable, &identified)
}

pub fn output_identity(program: &Digest, name: &str) -> Digest {
    let mut hasher = crate::sha256::Sha256::new();
    hasher.field("schema", key::SCHEMA.as_bytes());
    hasher.field("kind", b"output");
    hasher.field("program", &program.0);
    hasher.field("name", name.as_bytes());
    hasher.finish()
}

pub fn round_trip(roots: &Roots, text: &str) -> Result<String, String> {
    let normalized = roots.normalize(text);
    if roots.expand(&normalized).as_deref() != Ok(text) {
        return Err("text does not survive path normalization".to_string());
    }
    Ok(normalized)
}

pub fn manifest(
    dep_info: &str,
    roots: &Roots,
    cwd: &str,
    held: &[bool; Root::COUNT],
    started_nanos: i128,
    facts: &dyn Facts,
) -> Result<Manifest, String> {
    let parsed = depinfo::parse(dep_info).map_err(|error| error.to_string())?;
    let sysroot = roots.get(Root::Sysroot);
    let mut files: BTreeMap<String, Digest> = BTreeMap::new();
    for file in &parsed.files {
        let real = absolute(cwd, file);
        if sysroot.is_some_and(|sysroot| under(&real, sysroot)) {
            continue;
        }
        if facts.modified_nanos(&real)? > started_nanos {
            return Err(format!("{real} changed while compiling"));
        }
        let digest = facts.digest(&real)?;
        files.insert(round_trip(roots, file)?, digest);
    }
    let mut env: BTreeMap<String, Option<String>> = BTreeMap::new();
    for (name, value) in &parsed.env {
        env.insert(name.clone(), value.as_deref().map(|value| relocate::key_form(roots, value)));
    }
    let pins: Vec<(Root, String)> = Root::ALL
        .into_iter()
        .filter(|root| held[*root as usize])
        .filter_map(|root| roots.get(root).map(|path| (root, path.to_string())))
        .collect();
    Ok(Manifest {
        files: files.into_iter().collect(),
        env: env.into_iter().collect(),
        pins,
    })
}

pub fn matches(manifest: &Manifest, roots: &Roots, cwd: &str, facts: &dyn Facts) -> bool {
    for (root, path) in &manifest.pins {
        if roots.get(*root) != Some(path.as_str()) {
            return false;
        }
    }
    let ignore_env = nanorust_sim_core::armed(nanorust_sim_core::Canary::ManifestIgnoresEnv);
    for (name, value) in &manifest.env {
        let current = facts
            .variable(name)
            .map(|value| relocate::key_form(roots, &depinfo::escape_env(&value)));
        if current != *value && !ignore_env {
            return false;
        }
    }
    let skip: Vec<&str> = roots.get(Root::Target).into_iter().collect();
    let trust_externs = nanorust_sim_core::armed(nanorust_sim_core::Canary::StoreKeyIgnoresExterns);
    for (path, digest) in &manifest.files {
        if trust_externs && (path.ends_with(".rlib") || path.ends_with(".rmeta")) {
            continue;
        }
        let Ok(real) = roots.expand(path) else { return false };
        let tree = path.ends_with('/') && !nanorust_sim_core::armed(nanorust_sim_core::Canary::ScriptTreeLosesSlash);
        let real = clean_path(&absolute(cwd, &real));
        let directory = if tree {
            Some(real.strip_suffix('/').unwrap_or(&real))
        } else {
            real.strip_suffix('/')
        };
        let found = match directory {
            Some(directory) => tree_digest(directory, &skip, facts),
            None if *digest == MISSING => {
                if facts.kind(&real) != Kind::Missing {
                    return false;
                }
                Ok(MISSING)
            }
            None => facts.digest(&real),
        };
        if found.as_ref() != Ok(digest) {
            return false;
        }
    }
    true
}

pub const MISSING: Digest = Digest([0; crate::sha256::DIGEST_BYTES]);
pub const TREE_FILES_MAX: usize = 20000;

pub fn tree_digest(directory: &str, skip: &[&str], facts: &dyn Facts) -> Result<Digest, String> {
    let files = facts.walk(directory, skip)?;
    if files.len() > TREE_FILES_MAX {
        return Err(format!("{directory} has over {TREE_FILES_MAX} files"));
    }
    assert!(files.windows(2).all(|pair| pair[0] < pair[1]));
    let mut hasher = crate::sha256::Sha256::new();
    hasher.field("schema", key::SCHEMA.as_bytes());
    hasher.field("kind", b"tree");
    for relative in &files {
        hasher.field("path", relative.as_bytes());
        hasher.field("digest", &facts.digest(&format!("{directory}/{relative}"))?.0);
    }
    Ok(hasher.finish())
}

pub fn script_keyed_variable(name: &str) -> bool {
    if matches!(name, "CARGO_MAKEFLAGS" | "NUM_JOBS" | "RUSTC_WRAPPER" | "CARGO_HTTP_CAINFO") || name.starts_with("CARGO_TERM_") {
        return false;
    }
    name.starts_with("CARGO_")
        || name.starts_with("DEP_")
        || matches!(
            name,
            "CARGO"
                | "OUT_DIR"
                | "TARGET"
                | "HOST"
                | "OPT_LEVEL"
                | "PROFILE"
                | "DEBUG"
                | "RUSTC"
                | "RUSTDOC"
                | "RUSTC_LINKER"
                | "RUSTC_WORKSPACE_WRAPPER"
                | "PATH"
                | "LD_LIBRARY_PATH"
                | "DYLD_FALLBACK_LIBRARY_PATH"
        )
}

pub fn script_env(roots: &Roots, facts: &dyn Facts) -> Vec<(String, String)> {
    let out_dir = facts.variable("OUT_DIR").filter(|value| !value.is_empty());
    let anchors = Anchors::new(roots, out_dir.as_deref());
    let mut env: BTreeMap<String, String> = BTreeMap::new();
    for (name, value) in facts.variables() {
        if script_keyed_variable(&name) {
            let value = match name.as_str() {
                "RUSTDOC" => facts.variable("NANORUST_RUSTDOC").unwrap_or(value),
                _ => value,
            };
            env.insert(name, anchors.key_form(&value));
        }
    }
    env.into_iter().collect()
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Directives {
    pub changed: Vec<String>,
    pub env: Vec<String>,
}

pub fn directives(stdout: &str) -> Directives {
    let mut found = Directives::default();
    for line in stdout.lines() {
        let Some(rest) = line.strip_prefix("cargo::").or_else(|| line.strip_prefix("cargo:")) else {
            continue;
        };
        if let Some(path) = rest.strip_prefix("rerun-if-changed=") {
            found.changed.push(path.to_string());
        } else if let Some(name) = rest.strip_prefix("rerun-if-env-changed=") {
            found.env.push(name.to_string());
        }
    }
    found.changed.sort();
    found.changed.dedup();
    found.env.sort();
    found.env.dedup();
    found
}

pub fn entry(real: &str, skip: &[&str], facts: &dyn Facts) -> Result<(bool, Digest), String> {
    match facts.kind(real) {
        Kind::Missing => Ok((false, MISSING)),
        Kind::File => Ok((false, facts.digest(real)?)),
        Kind::Directory => Ok((true, tree_digest(real, skip, facts)?)),
    }
}

pub fn script_manifest(
    found: &Directives,
    roots: &Roots,
    package: &str,
    held: &[bool; Root::COUNT],
    started_nanos: i128,
    facts: &dyn Facts,
) -> Result<Manifest, String> {
    let skip: Vec<&str> = roots.get(Root::Target).into_iter().collect();
    let mut files: BTreeMap<String, Digest> = BTreeMap::new();
    let watched: Vec<String> = if found.changed.is_empty() {
        vec![package.to_string()]
    } else {
        found.changed.clone()
    };
    for path in &watched {
        let real = clean_path(&absolute(package, path));
        if facts.kind(&real) == Kind::File && facts.modified_nanos(&real)? > started_nanos {
            return Err(format!("{real} changed while the build script ran"));
        }
        let (directory, digest) = entry(&real, &skip, facts)?;
        let mut name = round_trip(roots, &real)?;
        if directory {
            name.push('/');
        }
        files.insert(name, digest);
    }
    let mut env: BTreeMap<String, Option<String>> = BTreeMap::new();
    for name in &found.env {
        env.insert(
            name.clone(),
            facts
                .variable(name)
                .map(|value| relocate::key_form(roots, &depinfo::escape_env(&value))),
        );
    }
    let pins: Vec<(Root, String)> = Root::ALL
        .into_iter()
        .filter(|root| held[*root as usize])
        .filter_map(|root| roots.get(root).map(|path| (root, path.to_string())))
        .collect();
    Ok(Manifest {
        files: files.into_iter().collect(),
        env: env.into_iter().collect(),
        pins,
    })
}

pub fn rlib_rmeta_digest_bytes(bytes: &[u8]) -> Option<Digest> {
    if bytes.len() < 8 || &bytes[0..8] != b"!<arch>\n" {
        return None;
    }
    let mut pos = 8usize;
    while pos + 60 <= bytes.len() {
        let hdr = &bytes[pos..pos + 60];
        if &hdr[58..60] != b"`\n" {
            return None;
        }
        let raw_name = std::str::from_utf8(&hdr[0..16]).ok()?.trim_end();
        let size: usize = std::str::from_utf8(&hdr[48..58]).ok()?.trim().parse().ok()?;
        let data_start = pos + 60;
        let data_end = data_start.checked_add(size)?;
        if data_end > bytes.len() {
            return None;
        }
        let name = raw_name.trim_end_matches('/');
        if name == "lib.rmeta" {
            return Some(crate::sha256::digest(&bytes[data_start..data_end]));
        }
        if let Some(ext_len_str) = raw_name.strip_prefix("#1/")
            && let Ok(ext_len) = ext_len_str.trim().parse::<usize>()
            && ext_len <= size
        {
            let ext_name = std::str::from_utf8(&bytes[data_start..data_start + ext_len])
                .ok()?
                .trim_end_matches('\0');
            if ext_name == "lib.rmeta" {
                return Some(crate::sha256::digest(&bytes[data_start + ext_len..data_end]));
            }
        }
        pos = data_end.checked_add(size & 1)?;
    }
    None
}

fn hash_exact_stream(file: &mut std::fs::File, mut remaining: u64) -> Option<Digest> {
    use std::io::Read;
    let mut hasher = crate::sha256::Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    while remaining > 0 {
        let want = usize::try_from(remaining.min(buf.len() as u64)).ok()?;
        file.read_exact(&mut buf[..want]).ok()?;
        hasher.update(&buf[..want]);
        remaining -= want as u64;
    }
    Some(hasher.finish())
}

pub fn rlib_rmeta_digest(path: &str) -> Option<Digest> {
    use std::io::{Read, Seek, SeekFrom};
    let mut file = std::fs::File::open(path).ok()?;
    let file_len = file.metadata().ok()?.len();
    if file_len < 8 {
        return None;
    }
    let mut magic = [0u8; 8];
    file.read_exact(&mut magic).ok()?;
    if &magic != b"!<arch>\n" {
        return None;
    }
    let mut pos = 8u64;
    let mut hdr = [0u8; 60];
    while pos + 60 <= file_len {
        file.read_exact(&mut hdr).ok()?;
        if &hdr[58..60] != b"`\n" {
            return None;
        }
        let raw_name = std::str::from_utf8(&hdr[0..16]).ok()?.trim_end();
        let size: u64 = std::str::from_utf8(&hdr[48..58]).ok()?.trim().parse().ok()?;
        let data_start = pos + 60;
        let data_end = data_start.checked_add(size)?;
        if data_end > file_len {
            return None;
        }
        let name = raw_name.trim_end_matches('/');
        if name == "lib.rmeta" {
            return hash_exact_stream(&mut file, size);
        }
        if let Some(ext_len_str) = raw_name.strip_prefix("#1/")
            && let Ok(ext_len) = ext_len_str.trim().parse::<u64>()
            && ext_len <= size
        {
            let mut name_buf = vec![0u8; usize::try_from(ext_len).ok()?];
            file.read_exact(&mut name_buf).ok()?;
            let ext_name = std::str::from_utf8(&name_buf).ok()?.trim_end_matches('\0');
            if ext_name == "lib.rmeta" {
                return hash_exact_stream(&mut file, size - ext_len);
            }
            let rem = (size - ext_len) + (size & 1);
            file.seek(SeekFrom::Current(i64::try_from(rem).ok()?)).ok()?;
            pos = data_end + (size & 1);
            continue;
        }
        let step = size + (size & 1);
        file.seek(SeekFrom::Current(i64::try_from(step).ok()?)).ok()?;
        pos = data_end + (size & 1);
    }
    None
}

pub fn check_reuse_key(invocation: &Invocation, roots: &Roots, cwd: &str, toolchain: &str, facts: &dyn Facts) -> Result<Digest, String> {
    assert!(cwd.starts_with('/'));
    let normalize = |text: &str| roots.normalize(text);
    let args: Vec<String> = key::check_reuse_args(&invocation.args).iter().map(|arg| normalize(arg)).collect();
    let mut env: BTreeMap<String, String> = BTreeMap::new();
    for (name, value) in facts.variables() {
        if keyed_variable(&name) {
            env.insert(name, normalize(&value));
        }
    }
    let env: Vec<(String, String)> = env.into_iter().collect();
    let mut extern_paths: BTreeMap<&str, (&str, bool)> = BTreeMap::new();
    for item in &invocation.externs {
        if let Some(path) = &item.path {
            let is_rmeta = path.ends_with(".rmeta");
            match extern_paths.get(item.name.as_str()) {
                Some(&(_, true)) if !is_rmeta => {}
                _ => {
                    extern_paths.insert(item.name.as_str(), (path.as_str(), is_rmeta));
                }
            }
        }
    }
    let mut externs: BTreeMap<String, Digest> = BTreeMap::new();
    for (name, (path, _)) in extern_paths {
        let real = absolute(cwd, path);
        let digest = if real.ends_with(".rlib") {
            match facts.rlib_rmeta_digest(&real) {
                Some(digest) => digest,
                None => facts.digest(&real).map_err(|error| format!("extern {name}: {error}"))?,
            }
        } else {
            facts.digest(&real).map_err(|error| format!("extern {name}: {error}"))?
        };
        externs.insert(name.to_string(), digest);
    }
    let externs: Vec<(String, Digest)> = externs.into_iter().collect();
    let mut inputs: Vec<(String, Digest)> = Vec::new();
    for manifest in [facts.variable("CARGO_MANIFEST_PATH"), Some(format!("{cwd}/Cargo.toml"))]
        .into_iter()
        .flatten()
    {
        if facts.kind(&manifest) == Kind::File {
            inputs.push((normalize(&manifest), facts.digest(&manifest)?));
        }
    }
    let normalized_cwd = normalize(cwd);
    Ok(key::check_reuse_key(&key::CheckReuseKeyInput {
        toolchain,
        args: &args,
        cwd: &normalized_cwd,
        env: &env,
        externs: &externs,
        inputs: &inputs,
    }))
}
