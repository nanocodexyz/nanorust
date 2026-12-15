use crate::roots::Root;
use crate::sha256::{Digest, Sha256};
use std::fmt;

pub const SCHEMA: &str = "nanorust-store-v1";
pub const MANIFEST_FILES_MAX: usize = 65536;
pub const RECORD_BYTES_MAX: usize = 64 * 1024 * 1024;

pub struct PreKeyInput<'a> {
    pub toolchain: &'a str,
    pub backend: &'a str,
    pub args: &'a [String],
    pub cwd: &'a str,
    pub env: &'a [(String, String)],
    pub inputs: &'a [(String, Digest)],
    pub linker: &'a str,
}

pub fn pre_key(input: &PreKeyInput<'_>) -> Digest {
    let mut hasher = Sha256::new();
    hasher.field("schema", SCHEMA.as_bytes());
    hasher.field("toolchain", input.toolchain.as_bytes());
    hasher.field("backend", input.backend.as_bytes());
    hasher.field("args", &(input.args.len() as u64).to_le_bytes());
    for arg in input.args {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.field("cwd", input.cwd.as_bytes());
    assert!(input.env.windows(2).all(|pair| pair[0].0 < pair[1].0));
    hasher.field("env", &(input.env.len() as u64).to_le_bytes());
    for (name, value) in input.env {
        hasher.field("env-name", name.as_bytes());
        hasher.field("env-value", value.as_bytes());
    }
    hasher.field("inputs", &(input.inputs.len() as u64).to_le_bytes());
    let ignore_digests = nanorust_sim_core::armed(nanorust_sim_core::Canary::StoreKeyIgnoresInput);
    let ignore_externs = nanorust_sim_core::armed(nanorust_sim_core::Canary::StoreKeyIgnoresExterns);
    for (path, digest) in input.inputs {
        hasher.field("input-path", path.as_bytes());
        let external = path.ends_with(".rlib") || path.ends_with(".rmeta");
        if !ignore_digests && !(ignore_externs && external) {
            hasher.field("input-digest", &digest.0);
        }
    }
    hasher.field("linker", input.linker.as_bytes());
    hasher.finish()
}

pub fn key_args(args: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(args.len());
    let mut index = 0usize;
    while index < args.len() {
        let arg = args[index].as_str();
        if arg == "--color" || arg == "--diagnostic-width" {
            index += 2;
            continue;
        }
        if arg.starts_with("--color=") || arg.starts_with("--diagnostic-width=") {
            index += 1;
            continue;
        }
        out.push(args[index].clone());
        index += 1;
    }
    out
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Manifest {
    pub files: Vec<(String, Digest)>,
    pub env: Vec<(String, Option<String>)>,
    pub pins: Vec<(Root, String)>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RecordError {
    Header,
    Line(usize),
    Digest(usize),
    Length(usize),
    Truncated,
    TooLarge(usize),
}

impl fmt::Display for RecordError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RecordError::Header => write!(formatter, "record header missing"),
            RecordError::Line(line) => write!(formatter, "record line {line} malformed"),
            RecordError::Digest(line) => write!(formatter, "record line {line} has a bad digest"),
            RecordError::Length(line) => write!(formatter, "record line {line} has a bad length"),
            RecordError::Truncated => write!(formatter, "record truncated"),
            RecordError::TooLarge(bytes) => write!(formatter, "record of {bytes} bytes is over {RECORD_BYTES_MAX}"),
        }
    }
}

const MANIFEST_HEADER: &str = "nanorust-manifest v1";

impl Manifest {
    pub fn encode(&self) -> String {
        assert!(self.files.windows(2).all(|pair| pair[0].0 < pair[1].0));
        assert!(self.env.windows(2).all(|pair| pair[0].0 < pair[1].0));
        assert!(self.files.len() <= MANIFEST_FILES_MAX);
        let mut out = String::new();
        out.push_str(MANIFEST_HEADER);
        out.push('\n');
        for (root, path) in &self.pins {
            assert!(!path.contains('\n'));
            out.push_str(&format!("pin {} {path}\n", root.name()));
        }
        let env: &[(String, Option<String>)] = if nanorust_sim_core::armed(nanorust_sim_core::Canary::ManifestDropsEnv) {
            &[]
        } else {
            &self.env
        };
        for (name, value) in env {
            assert!(!name.contains('\n') && !name.contains('='));
            match value {
                Some(value) => {
                    assert!(!value.contains('\n'));
                    out.push_str(&format!("env {name}={value}\n"));
                }
                None => out.push_str(&format!("unset {name}\n")),
            }
        }
        for (path, digest) in &self.files {
            assert!(!path.contains('\n'));
            out.push_str(&format!("file {} {path}\n", digest.hex()));
        }
        out
    }

    pub fn decode(text: &str) -> Result<Manifest, RecordError> {
        let mut lines = text.lines();
        if lines.next() != Some(MANIFEST_HEADER) {
            return Err(RecordError::Header);
        }
        let mut manifest = Manifest::default();
        for (index, line) in lines.enumerate() {
            let number = index + 2;
            let (kind, rest) = line.split_once(' ').ok_or(RecordError::Line(number))?;
            match kind {
                "pin" => {
                    let (root, path) = rest.split_once(' ').ok_or(RecordError::Line(number))?;
                    manifest
                        .pins
                        .push((Root::parse(root).ok_or(RecordError::Line(number))?, path.to_string()));
                }
                "env" => {
                    let (name, value) = rest.split_once('=').ok_or(RecordError::Line(number))?;
                    manifest.env.push((name.to_string(), Some(value.to_string())));
                }
                "unset" => manifest.env.push((rest.to_string(), None)),
                "file" => {
                    let (digest, path) = rest.split_once(' ').ok_or(RecordError::Line(number))?;
                    let digest = Digest::from_hex(digest).ok_or(RecordError::Digest(number))?;
                    manifest.files.push((path.to_string(), digest));
                }
                _ => return Err(RecordError::Line(number)),
            }
        }
        if manifest.files.len() > MANIFEST_FILES_MAX {
            return Err(RecordError::TooLarge(manifest.files.len()));
        }
        Ok(manifest)
    }

    pub fn digest(&self) -> Digest {
        crate::sha256::digest(self.encode().as_bytes())
    }
}

pub fn action_key(pre: &Digest, manifest: &Digest) -> Digest {
    let mut hasher = Sha256::new();
    hasher.field("schema", SCHEMA.as_bytes());
    hasher.field("pre-key", &pre.0);
    hasher.field("manifest", &manifest.0);
    hasher.finish()
}

pub fn fallback_key(backend: &Digest, crate_name: &str, args: &[String]) -> Digest {
    let mut hasher = Sha256::new();
    hasher.field("schema", SCHEMA.as_bytes());
    hasher.field("backend", &backend.0);
    hasher.field("crate", crate_name.as_bytes());
    for arg in args {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.finish()
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Backend {
    Llvm,
    Nanorust,
}

impl Backend {
    pub fn name(self) -> &'static str {
        match self {
            Backend::Llvm => "llvm",
            Backend::Nanorust => "nanorust",
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Output {
    pub name: String,
    pub digest: Digest,
    pub bytes: u64,
    pub executable: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Action {
    pub backend: Backend,
    pub fallback: Option<String>,
    pub outputs: Vec<Output>,
    pub dep_info: Option<Digest>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

const ACTION_HEADER: &str = "nanorust-action v1";

impl Action {
    pub fn encode(&self) -> Vec<u8> {
        assert!(self.outputs.windows(2).all(|pair| pair[0].name < pair[1].name));
        let mut out = Vec::new();
        out.extend_from_slice(ACTION_HEADER.as_bytes());
        out.push(b'\n');
        out.extend_from_slice(format!("backend {}\n", self.backend.name()).as_bytes());
        if let Some(reason) = &self.fallback {
            assert!(!reason.contains('\n'));
            out.extend_from_slice(format!("fallback {reason}\n").as_bytes());
        }
        for output in &self.outputs {
            assert!(!output.name.contains('\n') && !output.name.contains('/'));
            let mode = if output.executable { "x" } else { "-" };
            out.extend_from_slice(format!("output {} {} {mode} {}\n", output.digest.hex(), output.bytes, output.name).as_bytes());
        }
        if let Some(digest) = &self.dep_info {
            out.extend_from_slice(format!("dep-info {}\n", digest.hex()).as_bytes());
        }
        out.extend_from_slice(format!("stdout {}\n", self.stdout.len()).as_bytes());
        out.extend_from_slice(&self.stdout);
        out.extend_from_slice(format!("\nstderr {}\n", self.stderr.len()).as_bytes());
        out.extend_from_slice(&self.stderr);
        out.push(b'\n');
        assert!(out.len() <= RECORD_BYTES_MAX);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Action, RecordError> {
        if bytes.len() > RECORD_BYTES_MAX {
            return Err(RecordError::TooLarge(bytes.len()));
        }
        let mut reader = Reader { bytes, at: 0, line: 0 };
        if reader.line()? != ACTION_HEADER.as_bytes() {
            return Err(RecordError::Header);
        }
        let mut action = Action {
            backend: Backend::Llvm,
            fallback: None,
            outputs: Vec::new(),
            dep_info: None,
            stdout: Vec::new(),
            stderr: Vec::new(),
        };
        loop {
            let number = reader.line + 1;
            let line = std::str::from_utf8(reader.line()?).map_err(|_| RecordError::Line(number))?;
            let (kind, rest) = line.split_once(' ').ok_or(RecordError::Line(number))?;
            match kind {
                "backend" => {
                    action.backend = match rest {
                        "llvm" => Backend::Llvm,
                        "nanorust" => Backend::Nanorust,
                        _ => return Err(RecordError::Line(number)),
                    }
                }
                "fallback" => action.fallback = Some(rest.to_string()),
                "output" => {
                    let mut parts = rest.splitn(4, ' ');
                    let digest = parts.next().and_then(Digest::from_hex).ok_or(RecordError::Digest(number))?;
                    let size = parts.next().and_then(|text| text.parse().ok()).ok_or(RecordError::Length(number))?;
                    let executable = match parts.next() {
                        Some("x") => true,
                        Some("-") => false,
                        _ => return Err(RecordError::Line(number)),
                    };
                    let name = parts
                        .next()
                        .filter(|name| !name.is_empty() && !name.contains('/'))
                        .ok_or(RecordError::Line(number))?;
                    action.outputs.push(Output {
                        name: name.to_string(),
                        digest,
                        bytes: size,
                        executable,
                    });
                }
                "dep-info" => action.dep_info = Some(Digest::from_hex(rest).ok_or(RecordError::Digest(number))?),
                "stdout" => {
                    let length: usize = rest.parse().map_err(|_| RecordError::Length(number))?;
                    action.stdout = reader.take(length)?.to_vec();
                    reader.newline()?;
                    let number = reader.line + 1;
                    let line = std::str::from_utf8(reader.line()?).map_err(|_| RecordError::Line(number))?;
                    let length: usize = line
                        .strip_prefix("stderr ")
                        .and_then(|text| text.parse().ok())
                        .ok_or(RecordError::Length(number))?;
                    action.stderr = reader.take(length)?.to_vec();
                    reader.newline()?;
                    if reader.at != bytes.len() {
                        return Err(RecordError::Line(reader.line + 1));
                    }
                    return Ok(action);
                }
                _ => return Err(RecordError::Line(number)),
            }
        }
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
    line: usize,
}

impl<'a> Reader<'a> {
    fn line(&mut self) -> Result<&'a [u8], RecordError> {
        let rest = &self.bytes[self.at..];
        let end = rest.iter().position(|byte| *byte == b'\n').ok_or(RecordError::Truncated)?;
        self.at += end + 1;
        self.line += 1;
        Ok(&rest[..end])
    }

    fn take(&mut self, length: usize) -> Result<&'a [u8], RecordError> {
        if self.bytes.len() - self.at < length {
            return Err(RecordError::Truncated);
        }
        let out = &self.bytes[self.at..self.at + length];
        self.line += out.iter().filter(|byte| **byte == b'\n').count();
        self.at += length;
        Ok(out)
    }

    fn newline(&mut self) -> Result<(), RecordError> {
        if self.bytes.get(self.at) != Some(&b'\n') {
            return Err(RecordError::Truncated);
        }
        self.at += 1;
        self.line += 1;
        Ok(())
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ScriptFile {
    pub path: String,
    pub digest: Digest,
    pub bytes: u64,
    pub executable: bool,
    pub relocated: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ScriptRun {
    pub directories: Vec<String>,
    pub files: Vec<ScriptFile>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

const SCRIPT_HEADER: &str = "nanorust-script v1";

fn relative_path(path: &str) -> bool {
    !path.is_empty()
        && !path.starts_with('/')
        && !path.contains('\n')
        && path.split('/').all(|part| !part.is_empty() && part != "." && part != "..")
}

impl ScriptRun {
    pub fn encode(&self) -> Vec<u8> {
        assert!(self.directories.windows(2).all(|pair| pair[0] < pair[1]));
        assert!(self.files.windows(2).all(|pair| pair[0].path < pair[1].path));
        let mut out = Vec::new();
        out.extend_from_slice(SCRIPT_HEADER.as_bytes());
        out.push(b'\n');
        for directory in &self.directories {
            assert!(relative_path(directory));
            out.extend_from_slice(format!("dir {directory}\n").as_bytes());
        }
        for file in &self.files {
            assert!(relative_path(&file.path));
            let mode = if file.executable { "x" } else { "-" };
            let kind = if file.relocated { "t" } else { "b" };
            out.extend_from_slice(format!("file {} {} {mode} {kind} {}\n", file.digest.hex(), file.bytes, file.path).as_bytes());
        }
        out.extend_from_slice(format!("stdout {}\n", self.stdout.len()).as_bytes());
        out.extend_from_slice(&self.stdout);
        out.extend_from_slice(format!("\nstderr {}\n", self.stderr.len()).as_bytes());
        out.extend_from_slice(&self.stderr);
        out.push(b'\n');
        assert!(out.len() <= RECORD_BYTES_MAX);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<ScriptRun, RecordError> {
        if bytes.len() > RECORD_BYTES_MAX {
            return Err(RecordError::TooLarge(bytes.len()));
        }
        let mut reader = Reader { bytes, at: 0, line: 0 };
        if reader.line()? != SCRIPT_HEADER.as_bytes() {
            return Err(RecordError::Header);
        }
        let mut run = ScriptRun {
            directories: Vec::new(),
            files: Vec::new(),
            stdout: Vec::new(),
            stderr: Vec::new(),
        };
        loop {
            let number = reader.line + 1;
            let line = std::str::from_utf8(reader.line()?).map_err(|_| RecordError::Line(number))?;
            let (kind, rest) = line.split_once(' ').ok_or(RecordError::Line(number))?;
            match kind {
                "dir" if relative_path(rest) => run.directories.push(rest.to_string()),
                "file" => {
                    let mut parts = rest.splitn(5, ' ');
                    let digest = parts.next().and_then(Digest::from_hex).ok_or(RecordError::Digest(number))?;
                    let bytes = parts.next().and_then(|text| text.parse().ok()).ok_or(RecordError::Length(number))?;
                    let executable = match parts.next() {
                        Some("x") => true,
                        Some("-") => false,
                        _ => return Err(RecordError::Line(number)),
                    };
                    let relocated = match parts.next() {
                        Some("t") => true,
                        Some("b") => false,
                        _ => return Err(RecordError::Line(number)),
                    };
                    let path = parts.next().filter(|path| relative_path(path)).ok_or(RecordError::Line(number))?;
                    run.files.push(ScriptFile {
                        path: path.to_string(),
                        digest,
                        bytes,
                        executable,
                        relocated,
                    });
                }
                "stdout" => {
                    let length: usize = rest.parse().map_err(|_| RecordError::Length(number))?;
                    run.stdout = reader.take(length)?.to_vec();
                    reader.newline()?;
                    let number = reader.line + 1;
                    let line = std::str::from_utf8(reader.line()?).map_err(|_| RecordError::Line(number))?;
                    let length: usize = line
                        .strip_prefix("stderr ")
                        .and_then(|text| text.parse().ok())
                        .ok_or(RecordError::Length(number))?;
                    run.stderr = reader.take(length)?.to_vec();
                    reader.newline()?;
                    if reader.at != bytes.len() {
                        return Err(RecordError::Line(reader.line + 1));
                    }
                    return Ok(run);
                }
                _ => return Err(RecordError::Line(number)),
            }
        }
    }
}

pub fn program_identity(pre_key: &Digest, manifest: &Manifest) -> Digest {
    let unpinned = Manifest {
        files: manifest.files.clone(),
        env: manifest.env.clone(),
        pins: Vec::new(),
    };
    let mut hasher = Sha256::new();
    hasher.field("schema", SCHEMA.as_bytes());
    hasher.field("kind", b"program");
    hasher.field("pre-key", &pre_key.0);
    hasher.field("manifest", &unpinned.digest().0);
    hasher.finish()
}

pub fn script_key(toolchain: &str, program: &Digest, env: &[(String, String)]) -> Digest {
    let mut hasher = Sha256::new();
    hasher.field("schema", SCHEMA.as_bytes());
    hasher.field("kind", b"build-script-run");
    hasher.field("toolchain", toolchain.as_bytes());
    hasher.field("program", &program.0);
    assert!(env.windows(2).all(|pair| pair[0].0 < pair[1].0));
    for (name, value) in env {
        hasher.field("env-name", name.as_bytes());
        hasher.field("env-value", value.as_bytes());
    }
    hasher.finish()
}

pub fn action_blobs(bytes: &[u8]) -> Option<Vec<Digest>> {
    if let Ok(action) = Action::decode(bytes) {
        return Some(action.outputs.iter().map(|output| output.digest).chain(action.dep_info).collect());
    }
    if nanorust_sim_core::armed(nanorust_sim_core::Canary::StoreForgetsScriptRuns) {
        return None;
    }
    ScriptRun::decode(bytes)
        .ok()
        .map(|run| run.files.iter().map(|file| file.digest).collect())
}

pub fn check_reuse_args(args: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(args.len());
    let mut extern_names: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    let mut index = 0usize;
    while index < args.len() {
        let arg = args[index].as_str();
        if matches!(arg, "--color" | "--diagnostic-width" | "--emit" | "--out-dir") {
            index += 2;
            continue;
        }
        if arg.starts_with("--color=")
            || arg.starts_with("--diagnostic-width=")
            || arg.starts_with("--emit=")
            || arg.starts_with("--out-dir=")
        {
            index += 1;
            continue;
        }
        if arg == "-C" && index + 1 < args.len() {
            let value = args[index + 1].as_str();
            if is_check_ignored_codegen(value) {
                index += 2;
                continue;
            }
            out.push(args[index].clone());
            out.push(args[index + 1].clone());
            index += 2;
            continue;
        }
        if let Some(value) = arg.strip_prefix("-C")
            && !value.is_empty()
            && is_check_ignored_codegen(value)
        {
            index += 1;
            continue;
        }
        if arg == "-Z" && index + 1 < args.len() {
            let value = args[index + 1].as_str();
            if is_check_ignored_unstable(value) {
                index += 2;
                continue;
            }
            out.push(args[index].clone());
            out.push(args[index + 1].clone());
            index += 2;
            continue;
        }
        if let Some(value) = arg.strip_prefix("-Z")
            && !value.is_empty()
            && is_check_ignored_unstable(value)
        {
            index += 1;
            continue;
        }
        if arg == "--extern" && index + 1 < args.len() {
            let spec = args[index + 1].as_str();
            let name = spec.split_once('=').map_or(spec, |(name, _)| name);
            extern_names.insert(name);
            index += 2;
            continue;
        }
        if let Some(spec) = arg.strip_prefix("--extern=") {
            let name = spec.split_once('=').map_or(spec, |(name, _)| name);
            extern_names.insert(name);
            index += 1;
            continue;
        }
        if arg == "-L" && index + 1 < args.len() {
            if args[index + 1].starts_with("dependency=") {
                index += 2;
                continue;
            }
            out.push(args[index].clone());
            out.push(args[index + 1].clone());
            index += 2;
            continue;
        }
        if arg.starts_with("-Ldependency=") {
            index += 1;
            continue;
        }
        out.push(args[index].clone());
        index += 1;
    }
    for name in extern_names {
        out.push("--extern".to_string());
        out.push(name.to_string());
    }
    out
}

fn is_check_ignored_codegen(value: &str) -> bool {
    let name = value.split_once('=').map_or(value, |(name, _)| name);
    matches!(
        name,
        "metadata"
            | "extra-filename"
            | "incremental"
            | "codegen-units"
            | "embed-bitcode"
            | "split-debuginfo"
            | "debuginfo"
            | "strip"
            | "lto"
            | "linker"
            | "link-arg"
            | "link-args"
    )
}

fn is_check_ignored_unstable(value: &str) -> bool {
    let name = value.split_once('=').map_or(value, |(name, _)| name);
    matches!(name, "embed-metadata")
}

pub struct CheckReuseKeyInput<'a> {
    pub toolchain: &'a str,
    pub args: &'a [String],
    pub cwd: &'a str,
    pub env: &'a [(String, String)],
    pub externs: &'a [(String, Digest)],
    pub inputs: &'a [(String, Digest)],
}

pub fn check_reuse_key(input: &CheckReuseKeyInput<'_>) -> Digest {
    let mut hasher = Sha256::new();
    hasher.field("schema", SCHEMA.as_bytes());
    hasher.field("kind", b"check-reuse-v1");
    hasher.field("toolchain", input.toolchain.as_bytes());
    hasher.field("args", &(input.args.len() as u64).to_le_bytes());
    for arg in input.args {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.field("cwd", input.cwd.as_bytes());
    assert!(input.env.windows(2).all(|pair| pair[0].0 < pair[1].0));
    hasher.field("env", &(input.env.len() as u64).to_le_bytes());
    for (name, value) in input.env {
        hasher.field("env-name", name.as_bytes());
        hasher.field("env-value", value.as_bytes());
    }
    hasher.field("externs", &(input.externs.len() as u64).to_le_bytes());
    for (name, digest) in input.externs {
        hasher.field("extern-name", name.as_bytes());
        hasher.field("extern-digest", &digest.0);
    }
    hasher.field("inputs", &(input.inputs.len() as u64).to_le_bytes());
    for (path, digest) in input.inputs {
        hasher.field("input-path", path.as_bytes());
        hasher.field("input-digest", &digest.0);
    }
    hasher.finish()
}

const CHECK_INDEX_HEADER: &str = "nanorust-check-index v1";

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CheckIndexEntry {
    pub pre_key: Digest,
    pub manifest: Digest,
    pub action_key: Digest,
    pub build_stem: String,
    pub build_out_dir: String,
}

impl CheckIndexEntry {
    pub fn encode(&self) -> String {
        assert!(!self.build_stem.contains('\n') && !self.build_out_dir.contains('\n'));
        format!(
            "{CHECK_INDEX_HEADER}\n{}\n{}\n{}\n{}\n{}\n",
            self.pre_key.hex(),
            self.manifest.hex(),
            self.action_key.hex(),
            self.build_stem,
            self.build_out_dir,
        )
    }

    pub fn decode(text: &str) -> Result<Self, RecordError> {
        let mut lines = text.lines();
        if lines.next() != Some(CHECK_INDEX_HEADER) {
            return Err(RecordError::Header);
        }
        let pre_key = lines.next().and_then(Digest::from_hex).ok_or(RecordError::Digest(2))?;
        let manifest = lines.next().and_then(Digest::from_hex).ok_or(RecordError::Digest(3))?;
        let action_key = lines.next().and_then(Digest::from_hex).ok_or(RecordError::Digest(4))?;
        let build_stem = lines.next().filter(|s| !s.is_empty()).ok_or(RecordError::Line(5))?.to_string();
        let build_out_dir = lines.next().filter(|s| !s.is_empty()).ok_or(RecordError::Line(6))?.to_string();
        Ok(Self {
            pre_key,
            manifest,
            action_key,
            build_stem,
            build_out_dir,
        })
    }
}
