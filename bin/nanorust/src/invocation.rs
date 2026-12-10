use std::fmt;

pub const EXTERN_COUNT_MAX: usize = 4096;
pub const ARGS_COUNT_MAX: usize = 65536;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum CrateType {
    Bin,
    Lib,
    Rlib,
    Dylib,
    Cdylib,
    Staticlib,
    ProcMacro,
}

impl CrateType {
    pub fn parse(text: &str) -> Option<CrateType> {
        match text {
            "bin" => Some(CrateType::Bin),
            "lib" => Some(CrateType::Lib),
            "rlib" => Some(CrateType::Rlib),
            "dylib" => Some(CrateType::Dylib),
            "cdylib" => Some(CrateType::Cdylib),
            "staticlib" => Some(CrateType::Staticlib),
            "proc-macro" => Some(CrateType::ProcMacro),
            _ => None,
        }
    }

    pub fn is_linked(self) -> bool {
        matches!(self, CrateType::Bin | CrateType::Dylib | CrateType::Cdylib | CrateType::ProcMacro)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Emit {
    Link,
    Metadata,
    DepInfo,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Os {
    Linux,
    Macos,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Extern {
    pub name: String,
    pub path: Option<String>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SearchPath {
    pub kind: String,
    pub path: String,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Invocation {
    pub args: Vec<String>,
    pub crate_name: String,
    pub crate_types: Vec<CrateType>,
    pub emits: Vec<Emit>,
    pub out_dir: String,
    pub extra_filename: String,
    pub source: String,
    pub target: Option<String>,
    pub externs: Vec<Extern>,
    pub search_paths: Vec<SearchPath>,
    pub native_libraries: Vec<String>,
    pub linker: Option<String>,
    pub link_args: Vec<String>,
    pub lto: bool,
    pub bitcode_only: bool,
    pub embed_bitcode: bool,
    pub incremental: Option<String>,
    pub split_debuginfo: Option<String>,
    pub test: bool,
    pub codegen_backend: Option<String>,
    pub uncacheable: Option<Uncacheable>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Probe {
    NoCrateName,
    StdinInput,
    Print,
    NoInput,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Uncacheable {
    ArgumentFile,
    OutputPath,
    EmitKind(String),
    EmitPath(String),
    NoOutDir,
    NoDepInfo,
    TargetSpecFile(String),
    LinkArguments,
    ProfileInput(String),
    SplitDebugInfo,
    MultipleInputs,
    TooManyExterns,
    NonUnicode,
    Sysroot,
}

impl fmt::Display for Uncacheable {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Uncacheable::ArgumentFile => write!(formatter, "arguments from an @file"),
            Uncacheable::OutputPath => write!(formatter, "output named with -o"),
            Uncacheable::EmitKind(kind) => write!(formatter, "emits {kind}"),
            Uncacheable::EmitPath(kind) => write!(formatter, "emits {kind} to a named path"),
            Uncacheable::NoOutDir => write!(formatter, "no --out-dir"),
            Uncacheable::NoDepInfo => write!(formatter, "no dep-info emitted"),
            Uncacheable::TargetSpecFile(path) => write!(formatter, "target spec file {path}"),
            Uncacheable::LinkArguments => write!(formatter, "linker arguments"),
            Uncacheable::ProfileInput(option) => write!(formatter, "profile input {option}"),
            Uncacheable::SplitDebugInfo => write!(formatter, "split debuginfo"),
            Uncacheable::MultipleInputs => write!(formatter, "several input files"),
            Uncacheable::TooManyExterns => write!(formatter, "more than {EXTERN_COUNT_MAX} externs"),
            Uncacheable::NonUnicode => write!(formatter, "non-unicode arguments"),
            Uncacheable::Sysroot => write!(formatter, "explicit --sysroot"),
        }
    }
}

fn split_value<'a>(args: &'a [String], index: &mut usize, long: &str, short: Option<&str>) -> Option<&'a str> {
    let arg = args[*index].as_str();
    if arg == long || Some(arg) == short {
        let value = args.get(*index + 1)?;
        *index += 1;
        return Some(value.as_str());
    }
    if let Some(rest) = arg.strip_prefix(long).and_then(|rest| rest.strip_prefix('=')) {
        return Some(rest);
    }
    if let Some(short) = short
        && let Some(rest) = arg.strip_prefix(short)
        && !rest.is_empty()
    {
        return Some(rest.strip_prefix('=').unwrap_or(rest));
    }
    None
}

pub fn probe(args: &[String]) -> Option<Probe> {
    let mut has_name = false;
    let mut inputs = 0usize;
    let mut index = 0usize;
    while index < args.len() {
        let arg = args[index].as_str();
        if arg == "-" {
            return Some(Probe::StdinInput);
        }
        if arg == "--print" || arg.starts_with("--print=") || arg == "-vV" || arg == "-V" || arg == "--version" {
            return Some(Probe::Print);
        }
        if arg == "--crate-name" || arg.starts_with("--crate-name=") {
            has_name = true;
        }
        if takes_value(arg) {
            index += 2;
            continue;
        }
        if !arg.starts_with('-') {
            inputs += 1;
        }
        index += 1;
    }
    if !has_name {
        return Some(Probe::NoCrateName);
    }
    if inputs == 0 {
        return Some(Probe::NoInput);
    }
    None
}

const VALUE_OPTIONS: [&str; 27] = [
    "--crate-name",
    "--crate-type",
    "--edition",
    "--emit",
    "--out-dir",
    "-o",
    "-C",
    "--codegen",
    "-Z",
    "--extern",
    "-L",
    "-l",
    "--target",
    "--cfg",
    "--check-cfg",
    "--cap-lints",
    "--error-format",
    "--json",
    "--diagnostic-width",
    "-A",
    "-W",
    "-D",
    "-F",
    "--sysroot",
    "--remap-path-prefix",
    "--explain",
    "--color",
];

fn takes_value(arg: &str) -> bool {
    VALUE_OPTIONS.contains(&arg)
        || matches!(
            arg,
            "--allow" | "--warn" | "--deny" | "--forbid" | "--force-warn" | "--print" | "--env-set"
        )
}

pub fn parse(args: &[String]) -> Result<Invocation, Probe> {
    assert!(args.len() <= ARGS_COUNT_MAX);
    if let Some(probe) = probe(args) {
        return Err(probe);
    }
    let mut invocation = Invocation {
        args: args.to_vec(),
        crate_name: String::new(),
        crate_types: Vec::new(),
        emits: Vec::new(),
        out_dir: String::new(),
        extra_filename: String::new(),
        source: String::new(),
        target: None,
        externs: Vec::new(),
        search_paths: Vec::new(),
        native_libraries: Vec::new(),
        linker: None,
        link_args: Vec::new(),
        lto: false,
        bitcode_only: false,
        embed_bitcode: true,
        incremental: None,
        split_debuginfo: None,
        test: false,
        codegen_backend: None,
        uncacheable: None,
    };
    let mut uncacheable: Option<Uncacheable> = None;
    let mut note = |reason: Uncacheable| {
        if uncacheable.is_none() {
            uncacheable = Some(reason);
        }
    };
    let mut emit_seen = false;
    let mut index = 0usize;
    while index < args.len() {
        let arg = args[index].as_str();
        if arg.starts_with('@') {
            note(Uncacheable::ArgumentFile);
        } else if let Some(value) = split_value(args, &mut index, "--crate-name", None) {
            invocation.crate_name = value.to_string();
        } else if let Some(value) = split_value(args, &mut index, "--crate-type", None) {
            for part in value.split(',') {
                match CrateType::parse(part) {
                    Some(kind) => invocation.crate_types.push(kind),
                    None => note(Uncacheable::EmitKind(format!("crate type {part}"))),
                }
            }
        } else if let Some(value) = split_value(args, &mut index, "--emit", None) {
            emit_seen = true;
            for part in value.split(',') {
                let (kind, path) = match part.split_once('=') {
                    Some((kind, path)) => (kind, Some(path)),
                    None => (part, None),
                };
                if path.is_some() {
                    note(Uncacheable::EmitPath(kind.to_string()));
                }
                match kind {
                    "link" => invocation.emits.push(Emit::Link),
                    "metadata" => invocation.emits.push(Emit::Metadata),
                    "dep-info" => invocation.emits.push(Emit::DepInfo),
                    other => note(Uncacheable::EmitKind(other.to_string())),
                }
            }
        } else if let Some(value) = split_value(args, &mut index, "--out-dir", None) {
            invocation.out_dir = value.to_string();
        } else if split_value(args, &mut index, "-o", Some("-o")).is_some() {
            note(Uncacheable::OutputPath);
        } else if let Some(value) = split_value(args, &mut index, "--codegen", Some("-C")) {
            let (name, setting) = value.split_once('=').unwrap_or((value, ""));
            match name.replace('_', "-").as_str() {
                "extra-filename" => invocation.extra_filename = setting.to_string(),
                "incremental" => invocation.incremental = Some(setting.to_string()),
                "linker" => invocation.linker = Some(setting.to_string()),
                "link-arg" | "link-args" => invocation.link_args.push(setting.to_string()),
                "lto" => invocation.lto = !matches!(setting, "off" | "no" | "n" | "false"),
                "embed-bitcode" => invocation.embed_bitcode = !matches!(setting, "off" | "no" | "n" | "false"),
                "linker-plugin-lto" => invocation.bitcode_only = !matches!(setting, "off" | "no" | "n" | "false"),
                "pre-link-arg" | "pre-link-args" => note(Uncacheable::LinkArguments),
                "profile-use" | "profile-generate" => note(Uncacheable::ProfileInput(name.to_string())),
                "split-debuginfo" => invocation.split_debuginfo = Some(setting.to_string()),
                _ => {}
            }
        } else if let Some(value) = split_value(args, &mut index, "-Z", Some("-Z")) {
            let (name, setting) = value.split_once('=').unwrap_or((value, ""));
            match name.replace('_', "-").as_str() {
                "codegen-backend" => invocation.codegen_backend = Some(setting.to_string()),
                "profile-sample-use" | "pre-link-arg" | "pre-link-args" | "self-profile" | "dump-mir" => {
                    note(Uncacheable::ProfileInput(name.to_string()))
                }
                "split-dwarf-kind" => note(Uncacheable::SplitDebugInfo),
                _ => {}
            }
        } else if let Some(value) = split_value(args, &mut index, "--extern", None) {
            let value = value
                .split_once(':')
                .filter(|(modifiers, _)| !modifiers.contains('='))
                .map_or(value, |(_, rest)| rest);
            let (name, path) = match value.split_once('=') {
                Some((name, path)) => (name.to_string(), Some(path.to_string())),
                None => (value.to_string(), None),
            };
            invocation.externs.push(Extern { name, path });
        } else if let Some(value) = split_value(args, &mut index, "-L", Some("-L")) {
            let (kind, path) = match value.split_once('=') {
                Some((kind, path)) if matches!(kind, "native" | "crate" | "dependency" | "framework" | "all") => (kind, path),
                _ => ("all", value),
            };
            invocation.search_paths.push(SearchPath {
                kind: kind.to_string(),
                path: path.to_string(),
            });
        } else if let Some(value) = split_value(args, &mut index, "-l", Some("-l")) {
            invocation.native_libraries.push(value.to_string());
        } else if let Some(value) = split_value(args, &mut index, "--target", None) {
            if value.ends_with(".json") {
                note(Uncacheable::TargetSpecFile(value.to_string()));
            }
            invocation.target = Some(value.to_string());
        } else if split_value(args, &mut index, "--sysroot", None).is_some() {
            note(Uncacheable::Sysroot);
        } else if arg == "--test" {
            invocation.test = true;
        } else if takes_value(arg) {
            index += 1;
        } else if !arg.starts_with('-') {
            if !invocation.source.is_empty() {
                note(Uncacheable::MultipleInputs);
            }
            invocation.source = arg.to_string();
        }
        index += 1;
    }
    if invocation.crate_types.is_empty() {
        invocation.crate_types.push(CrateType::Bin);
    }
    if !emit_seen {
        invocation.emits.push(Emit::Link);
    }
    invocation.crate_types.sort();
    invocation.crate_types.dedup();
    invocation.emits.sort();
    invocation.emits.dedup();
    if invocation.out_dir.is_empty() {
        note(Uncacheable::NoOutDir);
    }
    if !invocation.emits.contains(&Emit::DepInfo) {
        note(Uncacheable::NoDepInfo);
    }
    if let Some(setting) = invocation.split_debuginfo.as_deref()
        && setting != "off"
        && !(setting == "unpacked" && invocation.os() == Os::Linux)
    {
        note(Uncacheable::SplitDebugInfo);
    }
    if invocation.externs.len() > EXTERN_COUNT_MAX {
        note(Uncacheable::TooManyExterns);
    }
    invocation.uncacheable = uncacheable;
    assert!(!invocation.crate_name.is_empty());
    Ok(invocation)
}

impl Invocation {
    pub fn codegen_option(&self, name: &str) -> Option<String> {
        let mut found = None;
        let mut index = 0usize;
        while index < self.args.len() {
            let arg = self.args[index].as_str();
            let value = if arg == "-C" || arg == "--codegen" {
                index += 1;
                self.args.get(index).map(String::as_str)
            } else {
                arg.strip_prefix("-C").or_else(|| arg.strip_prefix("--codegen="))
            };
            if let Some((key, setting)) = value.and_then(|value| value.split_once('='))
                && key.replace('_', "-") == name
            {
                found = Some(setting.to_string());
            }
            index += 1;
        }
        found
    }

    pub fn is_build_script(&self) -> bool {
        self.crate_name.starts_with("build_script_")
    }

    pub fn is_proc_macro(&self) -> bool {
        self.crate_types.contains(&CrateType::ProcMacro)
    }

    pub fn generates_code(&self) -> bool {
        self.emits.contains(&Emit::Link)
    }

    pub fn links(&self) -> bool {
        self.generates_code() && self.crate_types.iter().any(|kind| kind.is_linked())
    }

    pub fn os(&self) -> Os {
        let target = self.target.as_deref().unwrap_or(host_triple());
        if target.contains("apple") { Os::Macos } else { Os::Linux }
    }

    pub fn stem(&self) -> String {
        format!("{}{}", self.crate_name, self.extra_filename)
    }

    pub fn outputs(&self) -> Vec<(Emit, String)> {
        let stem = self.stem();
        let dynamic = match self.os() {
            Os::Linux => "so",
            Os::Macos => "dylib",
        };
        let mut outputs = Vec::new();
        for emit in &self.emits {
            match emit {
                Emit::DepInfo => outputs.push((Emit::DepInfo, format!("{stem}.d"))),
                Emit::Metadata => outputs.push((Emit::Metadata, format!("lib{stem}.rmeta"))),
                Emit::Link => {
                    for kind in &self.crate_types {
                        let name = match kind {
                            CrateType::Bin => stem.clone(),
                            CrateType::Lib | CrateType::Rlib => format!("lib{stem}.rlib"),
                            CrateType::Staticlib => format!("lib{stem}.a"),
                            CrateType::Dylib | CrateType::Cdylib | CrateType::ProcMacro => format!("lib{stem}.{dynamic}"),
                        };
                        outputs.push((Emit::Link, name));
                    }
                }
            }
        }
        outputs.sort();
        outputs.dedup();
        outputs
    }
}

fn lto_setting(setting: &str) -> bool {
    let name = setting.split('=').next().unwrap_or("").replace('_', "-");
    name == "lto" || name == "linker-plugin-lto"
}

pub fn without_lto(args: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(args.len());
    let mut index = 0usize;
    while index < args.len() {
        let arg = args[index].as_str();
        if (arg == "-C" || arg == "--codegen") && args.get(index + 1).is_some_and(|setting| lto_setting(setting)) {
            index += 2;
            continue;
        }
        let joined = arg.strip_prefix("-C").or_else(|| arg.strip_prefix("--codegen="));
        if joined.is_some_and(|setting| !setting.is_empty() && lto_setting(setting)) {
            index += 1;
            continue;
        }
        out.push(args[index].clone());
        index += 1;
    }
    out
}

pub fn host_triple() -> &'static str {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "aarch64-apple-darwin"
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        "x86_64-apple-darwin"
    } else if cfg!(target_arch = "aarch64") {
        "aarch64-unknown-linux-gnu"
    } else {
        "x86_64-unknown-linux-gnu"
    }
}
