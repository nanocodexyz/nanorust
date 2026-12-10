use crate::programs::{RUN_TIMEOUT_SECONDS, Settings, difference, first_lines};
use crate::rust::stmt::generate;
use crate::toolchain::{Outcome, run_command};
use crate::{Stats, Violation};
use nanorust_sim_core::{Canary, Check, Prng};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

pub const STEPS_MIN: u64 = 4;
pub const STEPS_MAX: u64 = 8;
pub const BUILD_TIMEOUT_SECONDS: u64 = 600;
pub const TEST_LIST_EVERY: u64 = 2;
pub const ENV_KNOB: &str = "SIM_KNOB";
pub const BUILD_ENV_KNOB: &str = "SIM_BUILD_KNOB";
pub const BUILD_SCRIPT: &str = "fn main() {\n    println!(\"cargo:rerun-if-changed=data.txt\");\n    println!(\"cargo:rerun-if-env-changed=SIM_BUILD_KNOB\");\n    let data = std::fs::read_to_string(\"data.txt\").unwrap_or_default();\n    let env = std::env::var(\"SIM_BUILD_KNOB\").unwrap_or_default();\n    let value = data.trim().len() as u64 * 31 + env.len() as u64;\n    let out = std::path::Path::new(&std::env::var(\"OUT_DIR\").unwrap()).join(\"gen.rs\");\n    std::fs::write(out, format!(\"pub const BUILT: u64 = {value};\\n\")).unwrap();\n}\n";
pub const TYPES: [&str; 4] = ["u8", "u16", "u32", "u64"];
pub const NATIVE_RETRY_TABLE_LEVELS: u32 = 10;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Edit {
    Touch,
    Comment,
    Blank,
    Rename,
    Move,
    Literal,
    KnobBody,
    KnobInline,
    KnobGeneric,
    Instantiation,
    Signature,
    Feature,
    Env,
    AddItem,
    RemoveItem,
    Worktree,
    BuildData,
    BuildEnv,
    SameSize,
    DeleteOutput,
    NewBin,
    DeleteBin,
    RenameBack,
    TrailingComment,
    Version,
    LockRewrite,
    ScriptRerun,
    BodyMix,
    BodySameLine,
    PmBody,
    CrossMove,
    CfgFlag,
    Revert,
}

impl Edit {
    const RANDOM: [Edit; 32] = [
        Edit::Touch,
        Edit::Comment,
        Edit::Blank,
        Edit::Rename,
        Edit::Move,
        Edit::Literal,
        Edit::KnobBody,
        Edit::KnobInline,
        Edit::KnobGeneric,
        Edit::Instantiation,
        Edit::Signature,
        Edit::Feature,
        Edit::Env,
        Edit::AddItem,
        Edit::RemoveItem,
        Edit::Worktree,
        Edit::BuildData,
        Edit::BuildEnv,
        Edit::SameSize,
        Edit::DeleteOutput,
        Edit::NewBin,
        Edit::DeleteBin,
        Edit::RenameBack,
        Edit::TrailingComment,
        Edit::Version,
        Edit::LockRewrite,
        Edit::ScriptRerun,
        Edit::BodyMix,
        Edit::BodySameLine,
        Edit::PmBody,
        Edit::CrossMove,
        Edit::CfgFlag,
    ];

    fn neutral(self) -> bool {
        matches!(
            self,
            Edit::Touch | Edit::Comment | Edit::Blank | Edit::Worktree | Edit::RenameBack | Edit::TrailingComment | Edit::LockRewrite
        )
    }

    fn needed(self) -> u64 {
        match self {
            Edit::Touch | Edit::Comment | Edit::Blank | Edit::Worktree | Edit::RenameBack | Edit::TrailingComment | Edit::LockRewrite => 0,
            Edit::Version => 3,
            Edit::ScriptRerun => 1,
            Edit::BodyMix | Edit::BodySameLine => 2,
            Edit::PmBody | Edit::CrossMove => 3,
            Edit::CfgFlag => 4,
            Edit::Revert => 4,
            Edit::DeleteOutput | Edit::NewBin | Edit::DeleteBin => 1,
            Edit::SameSize => 2,
            Edit::Rename | Edit::Move | Edit::Literal => 2,
            Edit::KnobBody | Edit::Env | Edit::AddItem | Edit::RemoveItem => 1,
            Edit::KnobInline | Edit::KnobGeneric | Edit::Signature | Edit::Feature => 2,
            Edit::Instantiation => 1,
            Edit::BuildData | Edit::BuildEnv => 2,
        }
    }
}

#[derive(Clone)]
struct Knobs {
    plain: u64,
    inline: u64,
    generic: u64,
    two_args: bool,
    ty: usize,
    flip: bool,
    env: Option<String>,
    extras: Vec<u64>,
    data: String,
    build_env: Option<String>,
    bin: Option<u64>,
    patch: u64,
    rerun_lines: bool,
    pm: u64,
    moved_in_genlib: bool,
    moved_value: u64,
    cfg_flag: bool,
}

#[derive(Clone)]
struct Workspace {
    knobs: Knobs,
    library: String,
    binary: String,
    knobs_extra: String,
}

impl Knobs {
    fn source(&self, extra: &str) -> String {
        let mut out = String::from(
            "include!(concat!(env!(\"OUT_DIR\"), \"/gen.rs\"));\npub fn knob_version() -> u64 { env!(\"CARGO_PKG_VERSION_PATCH\").parse().unwrap_or(99) }\n",
        );
        let _ = writeln!(out, "pub fn knob() -> u64 {{ {} }}", self.plain);
        let _ = writeln!(out, "#[inline]\npub fn knob_inline() -> u64 {{ {} }}", self.inline);
        let _ = writeln!(
            out,
            "pub fn knob_generic<T: Into<u64>>(x: T) -> u64 {{ x.into().wrapping_mul({}) }}",
            self.generic
        );
        let _ = writeln!(
            out,
            "pub fn knob_env() -> u64 {{ option_env!(\"{ENV_KNOB}\").map_or(1, |v| v.len() as u64 + 2) }}"
        );
        if self.two_args {
            out.push_str("pub fn knob_sig(a: u64, b: u64) -> u64 { a.wrapping_mul(31) ^ b }\n");
        } else {
            out.push_str("pub fn knob_sig(a: u64) -> u64 { a.wrapping_mul(17) }\n");
        }
        for extra in &self.extras {
            let _ = writeln!(out, "pub fn knob_extra_{extra}() -> u64 {{ {extra} }}");
        }
        out.push_str(
            "#[macro_export]
macro_rules! knob_mix {
    ($a:expr, $b:expr) => { ($a as u64).wrapping_mul(33) ^ ($b as u64) };
}
pub trait KnobMetric {
    fn metric(&self) -> u64;
}
#[derive(Clone, Copy)]
pub enum KnobTag {
    Base(u64),
    Pair(u32, u32),
}
impl KnobMetric for KnobTag {
    fn metric(&self) -> u64 {
        match *self {
            KnobTag::Base(v) => v,
            KnobTag::Pair(a, b) => ((a as u64) << 16) ^ (b as u64),
        }
    }
}
pub fn knob_fold_slice<T: KnobMetric>(items: &[T], bias: u64) -> u64 {
    let apply = |acc: u64, item: &T| knob_mix!(acc, item.metric().wrapping_add(bias));
    let mut acc = bias;
    for item in items {
        acc = apply(acc, item);
    }
    acc
}
",
        );
        if !self.moved_in_genlib {
            let _ = writeln!(out, "pub fn moved_value() -> u64 {{ {} }}", self.moved_value);
        }
        out.push_str(extra);
        out
    }

    fn sig_call(&self) -> &'static str {
        if self.two_args {
            "knobs::knob_sig(3, 4)"
        } else {
            "knobs::knob_sig(3)"
        }
    }
}

const SIM_BLOCK_START: &str = "// sim knobs begin\n";
const SIM_BLOCK_END: &str = "// sim knobs end\n";

fn sim_block(knobs: &Knobs) -> String {
    let moved = if knobs.moved_in_genlib {
        format!("pub fn moved_value() -> u64 {{ {} }}\n", knobs.moved_value)
    } else {
        "pub use knobs::moved_value;\n".to_string()
    };
    format!(
        "{SIM_BLOCK_START}{moved}#[cfg(sim_flag)]\npub const SIM_CFG: u64 = 3;\n#[cfg(not(sim_flag))]\npub const SIM_CFG: u64 = 4;\n#[cfg(feature = \"flip\")]\npub const SIM_FLIP: u64 = 11;\n#[cfg(not(feature = \"flip\"))]\npub const SIM_FLIP: u64 = 5;\nstruct SimDrop<'a>(&'a mut u64, u64);
impl Drop for SimDrop<'_> {{ fn drop(&mut self) {{ *self.0 ^= self.1; }} }}
pub fn sim_knob() -> u64 {{ let tags = [knobs::KnobTag::Base(knobs::knob()), knobs::KnobTag::Pair(SIM_FLIP as u32, SIM_CFG as u32)]; let mut acc = knobs::knob_fold_slice(&tags, knobs::knob_inline()); {{ let _d = SimDrop(&mut acc, knobs::knob_mix!(knobs::BUILT, knobs::knob_version())); }} acc ^ knobs::knob() ^ knobs::knob_env().rotate_left(8) ^ SIM_FLIP.rotate_left(16) ^ knobs::BUILT.rotate_left(32) ^ knobs::knob_version().rotate_left(40) ^ pm::sim_const!().rotate_left(44) ^ moved_value().rotate_left(50) ^ SIM_CFG.rotate_left(56) ^ {}.rotate_left(24) }}\n{SIM_BLOCK_END}",
        knobs.sig_call()
    )
}

fn knob_line(knobs: &Knobs) -> String {
    format!(
        "    println!(\"knobs {{}} {{}} {{}}\", genlib::sim_knob(), knobs::knob_inline(), knobs::knob_generic(7 as {}));\n",
        TYPES[knobs.ty]
    )
}

impl Workspace {
    fn new(library: String, binary: String) -> Workspace {
        let knobs = Knobs {
            plain: 1,
            inline: 2,
            generic: 3,
            two_args: false,
            ty: 0,
            flip: false,
            env: None,
            extras: Vec::new(),
            data: "seed".to_string(),
            build_env: None,
            bin: None,
            patch: 0,
            rerun_lines: true,
            pm: 13,
            moved_in_genlib: false,
            moved_value: 21,
            cfg_flag: false,
        };
        let library = format!("{library}\n{}", sim_block(&knobs));
        let binary = binary.replacen("fn main() {\n", &format!("fn main() {{\n{}", knob_line(&knobs)), 1);
        Workspace {
            knobs,
            library,
            binary,
            knobs_extra: String::new(),
        }
    }

    fn refresh(&mut self) {
        let start = self.library.find(SIM_BLOCK_START).expect("sim block");
        let end = self.library.find(SIM_BLOCK_END).expect("sim block end") + SIM_BLOCK_END.len();
        self.library.replace_range(start..end, &sim_block(&self.knobs));
        let line_start = self.binary.find("    println!(\"knobs ").expect("knob line");
        let line_end = line_start + self.binary[line_start..].find('\n').expect("line end") + 1;
        self.binary.replace_range(line_start..line_end, &knob_line(&self.knobs));
    }

    fn write(&self, dir: &Path, optimize: bool, overflow_checks: bool, codegen_units: u32, debuginfo: u32) -> Result<(), String> {
        let profile = if optimize { "release" } else { "dev" };
        let files = [
            (
                "Cargo.toml".to_string(),
                format!(
                    "[workspace]\nmembers = [\"knobs\", \"pm\", \"genlib\", \"main\"]\nresolver = \"2\"\n\n[profile.{profile}]\nopt-level = {}\noverflow-checks = {overflow_checks}\ncodegen-units = {codegen_units}\ndebug = {debuginfo}\n",
                    if optimize { 3 } else { 0 }
                ),
            ),
            (
                "knobs/Cargo.toml".to_string(),
                format!("[package]\nname = \"knobs\"\nversion = \"0.1.{}\"\nedition = \"2024\"\nbuild = \"build.rs\"\n", self.knobs.patch),
            ),
            (
                "knobs/build.rs".to_string(),
                if self.knobs.rerun_lines {
                    BUILD_SCRIPT.to_string()
                } else {
                    BUILD_SCRIPT.lines().filter(|line| !line.contains("cargo:rerun-if")).map(|line| format!("{line}\n")).collect()
                },
            ),
            (
                "knobs/data.txt".to_string(),
                format!("{}\n", self.knobs.data),
            ),
            ("knobs/src/lib.rs".to_string(), self.knobs.source(&self.knobs_extra)),
            (
                "pm/Cargo.toml".to_string(),
                "[package]\nname = \"pm\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nproc-macro = true\n".to_string(),
            ),
            (
                "pm/src/lib.rs".to_string(),
                format!(
                    "use proc_macro::TokenStream;\n\n#[proc_macro]\npub fn sim_const(_input: TokenStream) -> TokenStream {{\n    \"{}u64\".parse().unwrap()\n}}\n",
                    self.knobs.pm
                ),
            ),
            (
                "genlib/Cargo.toml".to_string(),
                "[package]\nname = \"genlib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nknobs = { path = \"../knobs\" }\npm = { path = \"../pm\" }\n\n[features]\nflip = []\n".to_string(),
            ),
            ("genlib/src/lib.rs".to_string(), self.library.clone()),
            (
                "main/Cargo.toml".to_string(),
                format!(
                    "[package]\nname = \"main\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nknobs = {{ path = \"../knobs\" }}\ngenlib = {{ path = \"../genlib\"{} }}\n",
                    if self.knobs.flip { ", features = [\"flip\"]" } else { "" }
                ),
            ),
            ("main/src/main.rs".to_string(), self.binary.clone()),
        ];
        let extra = dir.join("main/src/bin/extra.rs");
        match self.knobs.bin {
            Some(value) => {
                std::fs::create_dir_all(extra.parent().expect("parent")).map_err(|error| format!("mkdir: {error}"))?;
                let text = format!("fn main() {{ println!(\"{{}}\", knobs::knob() ^ {value}); }}\n\n#[test]\nfn extra_{value}() {{}}\n");
                if std::fs::read_to_string(&extra).ok().as_deref() != Some(text.as_str()) {
                    std::fs::write(&extra, text).map_err(|error| format!("write extra: {error}"))?;
                }
            }
            None => {
                let _ = std::fs::remove_file(&extra);
            }
        }
        for (name, text) in files {
            let path = dir.join(&name);
            if std::fs::read_to_string(&path).is_ok_and(|existing| existing == text) {
                continue;
            }
            std::fs::create_dir_all(path.parent().expect("parent")).map_err(|error| format!("mkdir: {error}"))?;
            std::fs::write(&path, text).map_err(|error| format!("write {name}: {error}"))?;
        }
        Ok(())
    }

    fn sources(&self) -> String {
        format!(
            "// knobs/src/lib.rs\n{}\n// genlib/src/lib.rs\n{}\n// main/src/main.rs\n{}",
            self.knobs.source(&self.knobs_extra),
            self.library,
            self.binary
        )
    }
}

fn is_generated_function(line: &str) -> bool {
    let Some(rest) = line.strip_prefix("pub fn f") else { return false };
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    digits > 0 && matches!(rest.as_bytes().get(digits), Some(b'(' | b'<'))
}

fn item_starts(text: &str) -> Vec<usize> {
    let mut starts = Vec::new();
    let mut offset = 0;
    let mut previous = "";
    for line in text.split_inclusive('\n') {
        if is_generated_function(line) && !previous.starts_with("#[") {
            starts.push(offset);
        }
        previous = line;
        offset += line.len();
    }
    starts
}

fn item_end(text: &str, start: usize) -> usize {
    let mut offset = start;
    for line in text[start..].split_inclusive('\n') {
        offset += line.len();
        if line == "}\n" || (offset - line.len() == start && line.trim_end().ends_with('}')) {
            return offset;
        }
    }
    text.len()
}

fn function_names(text: &str) -> Vec<String> {
    let mut names = Vec::new();
    for line in text.lines() {
        let Some(rest) = line.strip_prefix("pub fn f") else { continue };
        let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
        let after = rest[digits.len()..].chars().next();
        if !digits.is_empty() && matches!(after, Some('(' | '<')) {
            names.push(format!("f{digits}"));
        }
    }
    names
}

fn is_ident(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

fn rename(text: &str, from: &str, to: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut index = 0;
    while index < text.len() {
        if text[index..].starts_with(from)
            && (index == 0 || !is_ident(bytes[index - 1]))
            && bytes.get(index + from.len()).is_none_or(|byte| !is_ident(*byte))
        {
            out.push_str(to);
            index += from.len();
        } else {
            let character = text[index..].chars().next().expect("char");
            out.push(character);
            index += character.len_utf8();
        }
    }
    out
}

fn suffixed_literals(text: &str, from: usize) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut index = from;
    while index < bytes.len() {
        if bytes[index].is_ascii_digit() && (index == 0 || !is_ident(bytes[index - 1])) {
            let start = index;
            while index < bytes.len() && bytes[index].is_ascii_digit() {
                index += 1;
            }
            let rest = &text[index..];
            let suffix = ["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64"]
                .iter()
                .find(|suffix| rest.starts_with(**suffix) && rest.as_bytes().get(suffix.len()).is_none_or(|byte| !is_ident(*byte)));
            if suffix.is_some() && index - start <= 3 {
                found.push((start, index));
            }
        } else {
            index += 1;
        }
    }
    found
}

fn apply(edit: Edit, workspace: &mut Workspace, prng: &mut Prng, step: u64) -> bool {
    match edit {
        Edit::Touch | Edit::Worktree | Edit::DeleteOutput | Edit::RenameBack | Edit::LockRewrite | Edit::Revert => true,
        Edit::BodyMix | Edit::BodySameLine => {
            let starts: Vec<usize> = item_starts(&workspace.library)
                .into_iter()
                .filter(|start| {
                    let line_end = workspace.library[*start..]
                        .find('\n')
                        .map_or(workspace.library.len(), |end| start + end);
                    let line = &workspace.library[*start..line_end];
                    line.contains("h: &mut u64") && line.trim_end().ends_with('{')
                })
                .collect();
            if starts.is_empty() {
                return false;
            }
            let start = starts[prng.index(starts.len())];
            let at = start + workspace.library[start..].find('\n').expect("header line");
            if edit == Edit::BodySameLine {
                workspace.library.insert_str(at, &format!(" *h = mix(*h, {});", 1000 + step));
            } else {
                workspace
                    .library
                    .insert_str(at + 1, &format!("    *h = mix(*h, {});\n", 1000 + step));
            }
            true
        }
        Edit::PmBody => {
            workspace.knobs.pm += 1 + prng.below(5);
            true
        }
        Edit::CrossMove => {
            workspace.knobs.moved_in_genlib = !workspace.knobs.moved_in_genlib;
            workspace.knobs.moved_value += 1;
            workspace.refresh();
            true
        }
        Edit::CfgFlag => {
            workspace.knobs.cfg_flag = !workspace.knobs.cfg_flag;
            true
        }
        Edit::Version => {
            workspace.knobs.patch += 1 + prng.below(3);
            true
        }
        Edit::ScriptRerun => {
            workspace.knobs.rerun_lines = !workspace.knobs.rerun_lines;
            true
        }
        Edit::SameSize => {
            workspace.knobs.inline ^= 1;
            true
        }
        Edit::NewBin => {
            workspace.knobs.bin = Some(step);
            true
        }
        Edit::DeleteBin => {
            if workspace.knobs.bin.is_none() {
                return false;
            }
            workspace.knobs.bin = None;
            true
        }
        Edit::BuildData => {
            let extra = "xyz".repeat(1 + prng.index(3));
            workspace.knobs.data = if workspace.knobs.data.len() > 12 {
                "s".to_string()
            } else {
                format!("{}{extra}", workspace.knobs.data)
            };
            true
        }
        Edit::BuildEnv => {
            if !workspace.knobs.rerun_lines {
                return false;
            }
            workspace.knobs.build_env = match workspace.knobs.build_env {
                None => Some("k".to_string()),
                Some(ref value) if value.len() < 4 => Some(format!("{value}kk")),
                Some(_) => None,
            };
            true
        }
        Edit::Comment | Edit::Blank => {
            let in_binary = prng.chance(300);
            let text = if in_binary { &mut workspace.binary } else { &mut workspace.library };
            let starts = if in_binary {
                text.find("fn main() {").into_iter().collect()
            } else {
                item_starts(text)
            };
            let Some(at) = starts.get(prng.index(starts.len().max(1))).copied() else {
                return false;
            };
            let inserted = if edit == Edit::Comment {
                format!("// sim edit {step}\n")
            } else {
                "\n\n".to_string()
            };
            text.insert_str(at, &inserted);
            true
        }
        Edit::TrailingComment => {
            let in_binary = prng.chance(300);
            let text = if in_binary { &mut workspace.binary } else { &mut workspace.library };
            let starts: Vec<usize> = if in_binary {
                text.find("fn main() {").into_iter().collect()
            } else {
                item_starts(text)
            };
            let Some(at) = starts.get(prng.index(starts.len().max(1))).copied() else {
                return false;
            };
            let end = text[at..].find('\n').map_or(text.len(), |offset| at + offset);
            if text[at..end].contains("//") {
                return false;
            }
            text.insert_str(end, &format!(" // sim trailing {step}"));
            true
        }
        Edit::Rename => {
            let names: Vec<String> = function_names(&workspace.library)
                .into_iter()
                .filter(|name| name != "f32" && name != "f64")
                .collect();
            if names.is_empty() {
                return false;
            }
            let from = names[prng.index(names.len())].clone();
            let to = format!("{from}_r{step}");
            workspace.library = rename(&workspace.library, &from, &to);
            workspace.binary = rename(&workspace.binary, &from, &to);
            true
        }
        Edit::Move => {
            let starts = item_starts(&workspace.library);
            if starts.len() < 2 {
                return false;
            }
            let start = starts[prng.index(starts.len() - 1)];
            let end = item_end(&workspace.library, start);
            let item: String = workspace.library[start..end].to_string();
            workspace.library.replace_range(start..end, "");
            let block = workspace.library.find(SIM_BLOCK_START).expect("sim block");
            workspace.library.insert_str(block, &format!("{item}\n"));
            true
        }
        Edit::Literal => {
            let from = item_starts(&workspace.library).first().copied().unwrap_or(workspace.library.len());
            let literals = suffixed_literals(&workspace.library, from);
            if literals.is_empty() {
                return false;
            }
            let (start, end) = literals[prng.index(literals.len())];
            let value: u64 = workspace.library[start..end].parse().unwrap_or(0);
            let next = if value > 0 && prng.chance(500) { value - 1 } else { value + 1 };
            workspace.library.replace_range(start..end, &next.to_string());
            true
        }
        Edit::KnobBody => {
            workspace.knobs.plain = workspace.knobs.plain.wrapping_mul(3) + 1 + prng.below(7);
            true
        }
        Edit::KnobInline => {
            workspace.knobs.inline += 1 + prng.below(5);
            true
        }
        Edit::KnobGeneric => {
            workspace.knobs.generic += 1 + prng.below(5);
            true
        }
        Edit::Instantiation => {
            workspace.knobs.ty = (workspace.knobs.ty + 1 + prng.index(TYPES.len() - 1)) % TYPES.len();
            workspace.refresh();
            true
        }
        Edit::Signature => {
            workspace.knobs.two_args = !workspace.knobs.two_args;
            workspace.refresh();
            true
        }
        Edit::Feature => {
            workspace.knobs.flip = !workspace.knobs.flip;
            true
        }
        Edit::Env => {
            workspace.knobs.env = match workspace.knobs.env {
                None => Some("a".to_string()),
                Some(ref value) if value.len() < 3 => Some(format!("{value}bc")),
                Some(_) => None,
            };
            true
        }
        Edit::AddItem => {
            workspace.knobs.extras.push(step);
            true
        }
        Edit::RemoveItem => {
            if workspace.knobs.extras.is_empty() {
                return false;
            }
            let index = prng.index(workspace.knobs.extras.len());
            workspace.knobs.extras.remove(index);
            true
        }
    }
}

struct Built {
    outcome: Outcome,
    compiled: u64,
    functions: u64,
}

enum BuildError {
    Failed(String),
    Timeout,
}

pub fn toolchain_name(rustc: &Path) -> String {
    rustc
        .parent()
        .and_then(Path::parent)
        .and_then(Path::file_name)
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default()
}

fn fncache_misses(text: &str) -> u64 {
    text.lines()
        .filter(|line| line.starts_with("fncache "))
        .filter_map(|line| line.split_whitespace().find_map(|field| field.strip_prefix("misses=")))
        .filter_map(|value| value.parse::<u64>().ok())
        .sum()
}

pub fn compiled_crates(stderr: &str) -> u64 {
    let Some(line) = stderr
        .lines()
        .rev()
        .find(|line| line.starts_with("nanorust: ") && line.contains(" crates: "))
    else {
        return 0;
    };
    let number_before = |needle: &str| -> u64 {
        line.find(needle)
            .and_then(|at| line[..at].rsplit(' ').next())
            .and_then(|word| word.parse().ok())
            .unwrap_or(0)
    };
    number_before(" compiled and stored") + number_before(" not cacheable")
}

struct Runner<'a> {
    settings: &'a Settings,
    cargo: PathBuf,
    work: PathBuf,
    optimize: bool,
}

impl Runner<'_> {
    fn command(&self, ws: &Path, nanorust: Option<bool>, target: &Path, knobs: &Knobs, pre: &[&str], post: &[&str]) -> Command {
        let mut command = match nanorust {
            None => {
                let mut command = Command::new(&self.cargo);
                command.env("RUSTC", &self.settings.toolchain.rustc);
                command
            }
            Some(store) => {
                let mut command = Command::new(&self.settings.driver);
                command
                    .env("NANORUST_HOME", self.work.join("home"))
                    .env("NANORUST_TOOLCHAIN", toolchain_name(&self.settings.toolchain.rustc))
                    .env("NANORUST_BACKEND_BY_PATH", "1")
                    .env("NANORUST_REMOTE", "off");
                if let Some(backend) = &self.settings.toolchain.nanorust {
                    command.env("NANORUST_BACKEND", backend);
                }
                let canary = nanorust_sim_core::armed_canary();
                if canary != Canary::None {
                    command.env("NANORUST_CANARY", canary.name());
                }
                if store {
                    command.env("NANORUST_DETACHED_RECORD", "all");
                    command.env("NANORUST_FNCACHE", self.work.join("fncache"));
                    let _ = std::fs::remove_file(self.work.join("fnstats"));
                    command.env("NANORUST_FNCACHE_STATS", self.work.join("fnstats"));
                    if let Some(shim) = &self.settings.toolchain.linker {
                        let path = std::env::var_os("PATH").unwrap_or_default();
                        let mut paths = vec![shim.clone()];
                        paths.extend(std::env::split_paths(&path));
                        command
                            .env("PATH", std::env::join_paths(paths).unwrap_or(path))
                            .env("NANORUST_LD_STRICT", "1");
                    }
                } else {
                    command.arg("--no-store");
                }
                command
            }
        };
        command.current_dir(ws).args(pre).env("CARGO_TARGET_DIR", target);
        if self.optimize {
            command.arg("--release");
        }
        if !post.is_empty() {
            command.arg("--").args(post);
        }
        if knobs.cfg_flag {
            command.env("RUSTFLAGS", "--cfg sim_flag");
        } else {
            command.env_remove("RUSTFLAGS");
        }
        for (name, value) in [(ENV_KNOB, &knobs.env), (BUILD_ENV_KNOB, &knobs.build_env)] {
            match value {
                Some(value) => command.env(name, value),
                None => command.env_remove(name),
            };
        }
        command.env_remove("RUSTC_WRAPPER").env_remove("CARGO_BUILD_RUSTC_WRAPPER");
        command
    }

    fn listed(&self, ws: &Path, target: &Path, knobs: &Knobs) -> Result<BTreeSet<String>, BuildError> {
        let mut command = self.command(ws, Some(true), target, knobs, &["test", "--offline"], &["--list"]);
        let listed = run_command(&mut command, Duration::from_secs(BUILD_TIMEOUT_SECONDS)).map_err(BuildError::Failed)?;
        if listed.status == "timeout" {
            return Err(BuildError::Timeout);
        }
        if listed.status != "exit 0" {
            return Err(BuildError::Failed(format!(
                "{}
{}",
                listed.status,
                first_lines(&listed.stderr, 30)
            )));
        }
        Ok(listed
            .stdout
            .lines()
            .filter_map(|line| line.strip_suffix(": test"))
            .filter(|name| name.starts_with("extra_"))
            .map(str::to_string)
            .collect())
    }

    fn build(&self, ws: &Path, nanorust: Option<bool>, target: &Path, knobs: &Knobs) -> Result<Built, BuildError> {
        let mut command = self.command(ws, nanorust, target, knobs, &["build", "--offline"], &[]);
        let built = run_command(&mut command, Duration::from_secs(BUILD_TIMEOUT_SECONDS)).map_err(BuildError::Failed)?;
        if built.status == "timeout" {
            return Err(BuildError::Timeout);
        }
        if built.status != "exit 0" {
            return Err(BuildError::Failed(format!("{}\n{}", built.status, first_lines(&built.stderr, 30))));
        }
        let binary = target.join(if self.optimize { "release" } else { "debug" }).join("main");
        let timeout = Duration::from_secs(RUN_TIMEOUT_SECONDS);
        let mut outcome = self.settings.toolchain.run(&binary, timeout).map_err(BuildError::Failed)?;
        if outcome.status == "timeout" {
            outcome = self
                .settings
                .toolchain
                .run(&binary, timeout * crate::programs::RETRY_TIMEOUT_FACTOR)
                .map_err(BuildError::Failed)?;
        }
        let functions = match nanorust {
            Some(true) => fncache_misses(&std::fs::read_to_string(self.work.join("fnstats")).unwrap_or_default()),
            _ => 0,
        };
        Ok(Built {
            outcome,
            compiled: compiled_crates(&built.stderr),
            functions,
        })
    }
}

fn incremental(kind: &str, seed: u64, detail: String, history: &[String], workspace: &Workspace) -> Violation {
    Violation {
        check: Check::Incremental,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(format!("// edits: {}\n{}", history.join(", "), workspace.sources())),
    }
}

pub fn check(seed: u64, settings: &Settings, stats: &mut Stats) -> Result<(), Violation> {
    if settings.toolchain.nanorust.is_none() || !settings.driver.exists() {
        stats.skipped.insert("incr: no nanorust plugin or driver".to_string());
        return Ok(());
    }
    let program = generate(seed);
    let (library, binary) = program.split_sources();
    let mut prng = Prng::new(seed ^ 0x1c4e_3e17_a1b2_c3d4);
    let optimize = prng.chance(250);
    let work = settings.work.join(format!("incr-{seed}"));
    let _ = std::fs::remove_dir_all(&work);
    let runner = Runner {
        settings,
        cargo: settings.toolchain.rustc.with_file_name("cargo"),
        work: work.clone(),
        optimize,
    };
    let result = check_multi_crate_dep_graph(seed, &runner, stats)
        .and_then(|()| check_native_retry(seed, &runner, stats))
        .and_then(|()| run_steps(seed, &runner, &mut prng, library, binary, &program, stats));
    if result.is_ok() && !settings.keep {
        let _ = std::fs::remove_dir_all(&work);
    }
    result
}

fn write_diamond_workspace(dir: &Path, base_seed: u64, mid_a_salt: u64, mid_b_salt: u64) -> Result<(), String> {
    let files = [
        (
            "Cargo.toml",
            r#"[workspace]
members = ["base", "mid_a", "mid_b", "main"]
resolver = "2"

[profile.dev]
opt-level = 0
codegen-units = 2
"#
            .to_string(),
        ),
        (
            "base/Cargo.toml",
            r#"[package]
name = "base"
version = "0.1.0"
edition = "2024"
"#
            .to_string(),
        ),
        (
            "base/src/lib.rs",
            format!(
                r#"pub const BASE_SEED: u64 = {base_seed}u64;
#[inline]
pub fn mix(x: u64) -> u64 {{ x.wrapping_mul(6364136223846793005u64).wrapping_add(BASE_SEED) }}
pub fn shared(x: u64) -> u64 {{ x ^ BASE_SEED.rotate_left(7) }}
"#
            ),
        ),
        (
            "mid_a/Cargo.toml",
            r#"[package]
name = "mid_a"
version = "0.1.0"
edition = "2024"

[dependencies]
base = { path = "../base" }
"#
            .to_string(),
        ),
        (
            "mid_a/src/lib.rs",
            format!(
                r#"pub fn calc_a(x: u64) -> u64 {{ base::mix(x ^ {mid_a_salt}u64).wrapping_add(base::shared(x)) }}
"#
            ),
        ),
        (
            "mid_b/Cargo.toml",
            r#"[package]
name = "mid_b"
version = "0.1.0"
edition = "2024"

[dependencies]
base = { path = "../base" }
"#
            .to_string(),
        ),
        (
            "mid_b/src/lib.rs",
            format!(
                r#"pub fn calc_b(x: u64) -> u64 {{ base::shared(x.wrapping_add({mid_b_salt}u64)) ^ base::BASE_SEED }}
"#
            ),
        ),
        (
            "main/Cargo.toml",
            r#"[package]
name = "main"
version = "0.1.0"
edition = "2024"

[dependencies]
base = { path = "../base" }
mid_a = { path = "../mid_a" }
mid_b = { path = "../mid_b" }
"#
            .to_string(),
        ),
        (
            "main/src/main.rs",
            r#"fn main() { let x = 0x1234_5678u64; println!("{} {} {}", mid_a::calc_a(x), mid_b::calc_b(x), base::mix(x)); }
"#
            .to_string(),
        ),
    ];
    for (name, text) in files {
        let path = dir.join(name);
        if std::fs::read_to_string(&path).is_ok_and(|existing| existing == text) {
            continue;
        }
        std::fs::create_dir_all(path.parent().expect("parent")).map_err(|error| format!("mkdir: {error}"))?;
        std::fs::write(&path, text).map_err(|error| format!("write {name}: {error}"))?;
    }
    Ok(())
}

fn diamond_expected_stdout(base_seed: u64, mid_a_salt: u64, mid_b_salt: u64) -> String {
    let x = 0x1234_5678u64;
    let mix = |v: u64| v.wrapping_mul(6364136223846793005u64).wrapping_add(base_seed);
    let shared = |v: u64| v ^ base_seed.rotate_left(7);
    let calc_a = mix(x ^ mid_a_salt).wrapping_add(shared(x));
    let calc_b = shared(x.wrapping_add(mid_b_salt)) ^ base_seed;
    format!("{calc_a} {calc_b} {}\n", mix(x))
}

fn check_multi_crate_dep_graph(seed: u64, runner: &Runner<'_>, stats: &mut Stats) -> Result<(), Violation> {
    let ws = runner.work.join("diamond-ws");
    let incr_target = runner.work.join("diamond-incr");
    let knobs = plain_knobs();
    let fail = |kind: &str, detail: String| Violation {
        check: Check::Incremental,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    };

    let base0 = seed.wrapping_mul(131).wrapping_add(17);
    let mid_a0 = seed.wrapping_mul(257).wrapping_add(31);
    let mid_b0 = seed.wrapping_mul(521).wrapping_add(47);
    write_diamond_workspace(&ws, base0, mid_a0, mid_b0).map_err(|error| fail("DiamondHarness", error))?;

    let build_step = || -> Result<Built, Violation> {
        match runner.build(&ws, Some(true), &incr_target, &knobs) {
            Ok(built) => Ok(built),
            Err(BuildError::Timeout) => Err(fail("DiamondTimeout", "multi-crate diamond build timed out".to_string())),
            Err(BuildError::Failed(detail)) => Err(fail("DiamondFailed", first_lines(&detail, 12))),
        }
    };
    let check_out = |kind: &str, built: &Built, expected: String| -> Result<(), Violation> {
        if built.outcome.stdout != expected {
            return Err(fail(
                kind,
                format!(
                    "diamond stdout mismatch: expected {:?}, got {:?}",
                    expected.trim_end(),
                    built.outcome.stdout.trim_end()
                ),
            ));
        }
        Ok(())
    };

    let incr0 = build_step()?;
    stats.runs += 1;
    check_out(
        "MultiCrateDepGraphInitialMismatch",
        &incr0,
        diamond_expected_stdout(base0, mid_a0, mid_b0),
    )?;

    std::thread::sleep(Duration::from_millis(20));
    let mid_a1 = mid_a0.wrapping_add(0x1001);
    write_diamond_workspace(&ws, base0, mid_a1, mid_b0).map_err(|error| fail("DiamondHarness", error))?;
    let incr1 = build_step()?;
    stats.runs += 1;
    stats.incr_steps += 1;
    stats.incr_rebuilt += incr1.compiled;
    check_out(
        "MultiCrateDepGraphLeafMismatch",
        &incr1,
        diamond_expected_stdout(base0, mid_a1, mid_b0),
    )?;

    std::thread::sleep(Duration::from_millis(20));
    let base1 = base0.wrapping_add(0x7777);
    write_diamond_workspace(&ws, base1, mid_a1, mid_b0).map_err(|error| fail("DiamondHarness", error))?;
    let incr2 = if nanorust_sim_core::armed(Canary::IncrMultiCrateDepGraph) {
        incr1
    } else {
        build_step()?
    };
    stats.runs += 1;
    stats.incr_steps += 1;
    stats.incr_rebuilt += incr2.compiled;
    check_out("MultiCrateDepGraphStale", &incr2, diamond_expected_stdout(base1, mid_a1, mid_b0))?;
    Ok(())
}

fn run_steps(
    seed: u64,
    runner: &Runner<'_>,
    prng: &mut Prng,
    library: String,
    binary: String,
    program: &crate::rust::ast::Program,
    stats: &mut Stats,
) -> Result<(), Violation> {
    let mut workspace = Workspace::new(library, binary);
    let initial = workspace.clone();
    let steps = prng.between(STEPS_MIN, STEPS_MAX);
    let mut edits: Vec<Edit> = vec![
        Edit::KnobInline,
        *prng.pick(&[Edit::Env, Edit::BuildEnv]),
        Edit::SameSize,
        Edit::Instantiation,
        Edit::TrailingComment,
    ];
    edits.extend((4..steps).map(|_| *prng.pick(&Edit::RANDOM)));
    for index in 0..edits.len() {
        let other = index + prng.index(edits.len() - index);
        edits.swap(index, other);
    }
    edits.push(Edit::Revert);
    edits.push(*prng.pick(&[Edit::Instantiation, Edit::KnobBody, Edit::BodyMix]));
    edits.push(Edit::BodyMix);
    edits.push(Edit::KnobBody);
    edits.push(Edit::NewBin);
    let mut checkout = 0;
    let mut ws = runner.work.join("ws0");
    let write = |workspace: &Workspace, ws: &Path| {
        workspace
            .write(
                ws,
                runner.optimize,
                program.overflow_checks,
                program.codegen_units,
                program.debuginfo,
            )
            .map_err(|error| incremental("Harness", seed, error, &[], workspace))
    };
    write(&workspace, &ws)?;
    let mut incremental_target = runner.work.join("incremental0");
    let mut history: Vec<String> = vec!["initial".to_string()];
    let mut step = 0;
    let mut pending: Option<Edit> = None;
    loop {
        let reference_target = runner.work.join("llvm");
        let _ = std::fs::remove_dir_all(&reference_target);
        let reference = match runner.build(&ws, None, &reference_target, &workspace.knobs) {
            Ok(built) => built.outcome,
            Err(BuildError::Timeout) => return Ok(()),
            Err(BuildError::Failed(detail)) => {
                if step == 0 {
                    return Err(incremental(
                        "GeneratorInvalid",
                        seed,
                        format!("cargo rejected the workspace: {detail}"),
                        &history,
                        &workspace,
                    ));
                }
                return Err(incremental(
                    "EditInvalid",
                    seed,
                    format!(
                        "edit {} broke the LLVM build: {}",
                        history.last().expect("edit"),
                        first_lines(&detail, 12)
                    ),
                    &history,
                    &workspace,
                ));
            }
        };
        if reference.status == "timeout" || reference.status.starts_with("signal") {
            return Ok(());
        }
        let _ = std::fs::remove_dir_all(&reference_target);
        stats.runs += 1;
        let incremental_build = match runner.build(&ws, Some(true), &incremental_target, &workspace.knobs) {
            Ok(built) => built,
            Err(BuildError::Timeout) => {
                return Err(incremental(
                    "CompilerTimeout",
                    seed,
                    "the incremental nanorust build did not finish".to_string(),
                    &history,
                    &workspace,
                ));
            }
            Err(BuildError::Failed(detail)) => {
                if detail.contains("unsupported") {
                    *stats.unsupported.entry("incr: nanorust unsupported".to_string()).or_insert(0) += 1;
                    return Ok(());
                }
                return Err(incremental(
                    "IncrementalFailed",
                    seed,
                    first_lines(&detail, 12),
                    &history,
                    &workspace,
                ));
            }
        };
        stats.runs += 1;
        if let Some(edit) = pending {
            stats.incr_steps += 1;
            stats.incr_rebuilt += incremental_build.compiled;
            let entry = stats.edits.entry(format!("{edit:?}")).or_insert((0, 0, 0));
            entry.0 += 1;
            entry.1 += incremental_build.compiled;
            entry.2 += incremental_build.functions;
            let over = incremental_build.compiled.saturating_sub(edit.needed());
            stats.incr_over += over;
            if edit.neutral() {
                stats.incr_neutral_rebuilt += incremental_build.compiled;
            }
        }
        if incremental_build.outcome != reference {
            return Err(incremental(
                "IncrementalMismatch",
                seed,
                format!(
                    "after {}: llvm clean vs nanorust incremental: {}",
                    history.join(" > "),
                    difference(&reference, &incremental_build.outcome)
                ),
                &history,
                &workspace,
            ));
        }
        if seed.is_multiple_of(TEST_LIST_EVERY) {
            let expected: BTreeSet<String> = workspace.knobs.bin.iter().map(|value| format!("extra_{value}")).collect();
            let tests_target = PathBuf::from(format!("{}-tests", incremental_target.display()));
            match runner.listed(&ws, &tests_target, &workspace.knobs) {
                Ok(listed) if listed != expected => {
                    return Err(incremental(
                        "TestListMismatch",
                        seed,
                        format!(
                            "after {}: nanorust test lists {listed:?}, the workspace has {expected:?}",
                            history.join(" > ")
                        ),
                        &history,
                        &workspace,
                    ));
                }
                Ok(_) | Err(BuildError::Timeout) => {}
                Err(BuildError::Failed(detail)) => {
                    if !detail.contains("unsupported") {
                        return Err(incremental(
                            "IncrementalFailed",
                            seed,
                            first_lines(&detail, 12),
                            &history,
                            &workspace,
                        ));
                    }
                }
            }
        }
        let clean_target = runner.work.join("clean");
        let _ = std::fs::remove_dir_all(&clean_target);
        match runner.build(&ws, Some(false), &clean_target, &workspace.knobs) {
            Ok(clean) => {
                stats.runs += 1;
                if clean.outcome != reference {
                    return Err(incremental(
                        "CleanMismatch",
                        seed,
                        format!(
                            "after {}: llvm clean vs nanorust clean: {}",
                            history.join(" > "),
                            difference(&reference, &clean.outcome)
                        ),
                        &history,
                        &workspace,
                    ));
                }
            }
            Err(BuildError::Timeout) => {
                return Err(incremental(
                    "CompilerTimeout",
                    seed,
                    "the clean nanorust build did not finish".to_string(),
                    &history,
                    &workspace,
                ));
            }
            Err(BuildError::Failed(detail)) => {
                return Err(incremental("CleanFailed", seed, first_lines(&detail, 12), &history, &workspace));
            }
        }
        let _ = std::fs::remove_dir_all(&clean_target);
        if step == edits.len() {
            break;
        }
        let edit = edits[step];
        step += 1;
        let applied = if edit == Edit::Revert {
            workspace = initial.clone();
            true
        } else {
            apply(edit, &mut workspace, prng, step as u64)
        };
        let edit = if applied { edit } else { Edit::Touch };
        history.push(format!("{edit:?}"));
        if edit == Edit::Worktree {
            checkout += 1;
            ws = runner.work.join(format!("ws{checkout}"));
            incremental_target = runner.work.join(format!("incremental{checkout}"));
        }
        write(&workspace, &ws)?;
        let harness = |error: std::io::Error| incremental("Harness", seed, error.to_string(), &history, &workspace);
        match edit {
            Edit::LockRewrite => {
                let lock = ws.join("Cargo.lock");
                let bytes = std::fs::read(&lock).map_err(harness)?;
                std::thread::sleep(Duration::from_millis(20));
                std::fs::write(&lock, bytes).map_err(harness)?;
            }
            Edit::DeleteOutput => {
                let binary = incremental_target
                    .join(if runner.optimize { "release" } else { "debug" })
                    .join("main");
                let _ = std::fs::remove_file(binary);
            }
            Edit::RenameBack => {
                let source = ws.join("genlib/src/lib.rs");
                let away = ws.join("genlib/src/lib.rs.away");
                std::fs::rename(&source, &away).map_err(harness)?;
                std::fs::rename(&away, &source).map_err(harness)?;
            }
            _ => {}
        }
        if edit == Edit::Touch {
            let target = ws.join(["knobs/src/lib.rs", "genlib/src/lib.rs", "main/src/main.rs"][prng.index(3)]);
            let bytes =
                std::fs::read(&target).map_err(|error| incremental("Harness", seed, format!("read: {error}"), &history, &workspace))?;
            std::thread::sleep(Duration::from_millis(20));
            std::fs::write(&target, bytes)
                .map_err(|error| incremental("Harness", seed, format!("touch: {error}"), &history, &workspace))?;
        }
        pending = Some(edit);
    }
    stats.programs += 1;
    Ok(())
}

fn plain_knobs() -> Knobs {
    Knobs {
        plain: 0,
        inline: 0,
        generic: 0,
        two_args: false,
        ty: 0,
        flip: false,
        env: None,
        extras: Vec::new(),
        data: String::new(),
        build_env: None,
        bin: None,
        patch: 0,
        rerun_lines: false,
        pm: 0,
        moved_in_genlib: false,
        moved_value: 0,
        cfg_flag: false,
    }
}

fn write_native_retry_workspace(dir: &Path, mul: u64, add: u64, input: u64) -> Result<(), String> {
    let mut source = String::from("#ifdef SIM_FIRST_ATTEMPT\n#define SIM_T1 1,\n");
    for level in 2..=NATIVE_RETRY_TABLE_LEVELS {
        let below = level - 1;
        let _ = writeln!(source, "#define SIM_T{level} SIM_T{below} SIM_T{below} SIM_T{below} SIM_T{below}");
    }
    let _ = write!(
        source,
        "static const int sim_table[] = {{ SIM_T{NATIVE_RETRY_TABLE_LEVELS} 0 }};\nint sim_late_error(void) {{ return sim_table[0] + sim_missing_symbol; }}\n#endif\nunsigned long long sim_c_value(unsigned long long x) {{ return x * {mul}ull + {add}ull; }}\n"
    );
    let files = [
        (
            "Cargo.toml",
            "[workspace]\nmembers = [\"simc\", \"main\"]\nresolver = \"2\"\n\n[profile.dev]\nopt-level = 0\n".to_string(),
        ),
        (
            "simc/Cargo.toml",
            "[package]\nname = \"simc\"\nversion = \"0.1.0\"\nedition = \"2024\"\nlinks = \"simc\"\n".to_string(),
        ),
        ("simc/csrc/simc.c", source),
        (
            "simc/build.rs",
            r#"use std::path::Path;
use std::process::Command;

fn attempt(out: &Path, first: bool) -> bool {
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let ar = std::env::var("AR").unwrap_or_else(|_| "ar".to_string());
    let object = out.join("5157a7c0de0a11ce-simc.o");
    let archive = out.join("libsimc.a");
    let _ = std::fs::remove_file(&archive);
    let mut compile = Command::new(cc);
    compile.args(["-O0", "-fPIC"]);
    if first {
        compile.arg("-DSIM_FIRST_ATTEMPT");
    }
    compile.arg("-o").arg(&object).args(["-c", "csrc/simc.c"]);
    compile.status().is_ok_and(|status| status.success())
        && Command::new(ar).arg("crs").arg(&archive).arg(&object).status().is_ok_and(|status| status.success())
}

fn main() {
    println!("cargo:rerun-if-changed=csrc/simc.c");
    let out = std::env::var("OUT_DIR").unwrap();
    let out = Path::new(&out);
    if !attempt(out, true) {
        assert!(attempt(out, false), "simc: the retry failed");
    }
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=simc");
}
"#
            .to_string(),
        ),
        (
            "simc/src/lib.rs",
            "unsafe extern \"C\" {\n    fn sim_c_value(x: u64) -> u64;\n}\n\npub fn value(x: u64) -> u64 {\n    unsafe { sim_c_value(x) }\n}\n".to_string(),
        ),
        (
            "main/Cargo.toml",
            "[package]\nname = \"main\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nsimc = { path = \"../simc\" }\n".to_string(),
        ),
        ("main/src/main.rs", format!("fn main() {{\n    println!(\"{{}}\", simc::value({input}));\n}}\n")),
    ];
    for (name, text) in files {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().expect("parent")).map_err(|error| format!("mkdir: {error}"))?;
        std::fs::write(&path, text).map_err(|error| format!("write {name}: {error}"))?;
    }
    Ok(())
}

fn check_native_retry(seed: u64, runner: &Runner<'_>, stats: &mut Stats) -> Result<(), Violation> {
    if !Command::new("cc")
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success())
    {
        stats
            .skipped
            .insert("incr: no C compiler for the native retry workspace".to_string());
        return Ok(());
    }
    let fail = |kind: &str, detail: String| Violation {
        check: Check::Incremental,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    };
    let mul = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    let add = seed ^ 0x5bd1_e995;
    let input = seed.wrapping_add(7);
    let ws = runner.work.join("native-retry-ws");
    write_native_retry_workspace(&ws, mul, add, input).map_err(|error| fail("NativeRetryHarness", error))?;
    let expected = format!("{}\n", input.wrapping_mul(mul).wrapping_add(add));
    let knobs = plain_knobs();
    for (store, target) in [(true, "native-retry-store"), (false, "native-retry-no-store")] {
        let built = match runner.build(&ws, Some(store), &runner.work.join(target), &knobs) {
            Ok(built) => built,
            Err(BuildError::Timeout) => return Err(fail("NativeRetryTimeout", format!("{target}: build timed out"))),
            Err(BuildError::Failed(detail)) => return Err(fail("NativeRetryFailed", format!("{target}: {}", first_lines(&detail, 12)))),
        };
        stats.runs += 1;
        if built.outcome.stdout != expected {
            return Err(fail(
                "NativeRetryMismatch",
                format!(
                    "{target}: expected {:?}, got {:?}",
                    expected.trim_end(),
                    built.outcome.stdout.trim_end()
                ),
            ));
        }
    }
    Ok(())
}
