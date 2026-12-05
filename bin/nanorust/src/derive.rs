use crate::depinfo;
use crate::invocation::Invocation;
use crate::key::{self, Manifest, PreKeyInput};
use crate::roots::{Root, Roots};
use crate::sha256::Digest;
use std::collections::BTreeMap;

pub const NATIVE_FILES_MAX: usize = 4096;
pub const NATIVE_DIRECTORY_BYTES_MAX: u64 = 2 * 1024 * 1024 * 1024;

pub const DRIVER_VARIABLES: [&str; 13] = [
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

pub struct Identity<'a> {
    pub toolchain: &'a str,
    pub backend: &'a str,
    pub linker: &'a str,
}

pub struct Derived {
    pub pre_key: Digest,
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
    Ok(Derived { pre_key, args })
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
    held: &[bool; 4],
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
        env.insert(name.clone(), value.as_deref().map(|value| roots.normalize(value)));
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
    for (name, value) in &manifest.env {
        let current = facts.variable(name).map(|value| roots.normalize(&depinfo::escape_env(&value)));
        if current != *value {
            return false;
        }
    }
    for (path, digest) in &manifest.files {
        let Ok(real) = roots.expand(path) else { return false };
        match facts.digest(&absolute(cwd, &real)) {
            Ok(found) if found == *digest => {}
            _ => return false,
        }
    }
    true
}
