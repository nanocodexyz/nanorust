use crate::invocation::Invocation;
use crate::key::Backend;

pub const REASON_BYTES_MAX: usize = 240;
pub const UNSUPPORTED_MARKER: &str = "nanorust: unsupported: ";
pub const WARNING_PREFIX: &str = "nanorust: warning: ";

pub const UNTRACKED_PROC_MACROS: [&str; 9] = [
    "rust_embed_impl",
    "include_dir_macros",
    "include_dir_impl",
    "sqlx_macros",
    "git_version_macro",
    "include_flate_codegen",
    "built",
    "const_random_macro",
    "build_time",
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Auto,
    Llvm,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Choice {
    Nanorust,
    Llvm(LlvmReason),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LlvmReason {
    Requested,
    NoBackend,
    BuildScript,
    ProcMacro,
    Listed,
    NoCodegen,
}

impl Choice {
    pub fn backend(&self) -> Backend {
        match self {
            Choice::Nanorust => Backend::Nanorust,
            Choice::Llvm(_) => Backend::Llvm,
        }
    }
}

pub fn choose(invocation: &Invocation, mode: Mode, backend_available: bool, llvm_crates: &[String], host_units_llvm: bool) -> Choice {
    if !invocation.generates_code() {
        return Choice::Llvm(LlvmReason::NoCodegen);
    }
    if mode == Mode::Llvm {
        return Choice::Llvm(LlvmReason::Requested);
    }
    if host_units_llvm && invocation.is_build_script() {
        return Choice::Llvm(LlvmReason::BuildScript);
    }
    if host_units_llvm && invocation.is_proc_macro() {
        return Choice::Llvm(LlvmReason::ProcMacro);
    }
    if llvm_crates.iter().any(|name| name == &invocation.crate_name || name == "*") {
        return Choice::Llvm(LlvmReason::Listed);
    }
    if !backend_available {
        return Choice::Llvm(LlvmReason::NoBackend);
    }
    Choice::Nanorust
}

pub fn untracked_proc_macro(invocation: &Invocation) -> Option<&str> {
    invocation
        .externs
        .iter()
        .map(|item| item.name.as_str())
        .find(|name| UNTRACKED_PROC_MACROS.contains(name))
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Failure {
    Unsupported(String),
    Backend(String),
    Source,
}

fn clip(text: &str) -> String {
    let text = text.trim();
    let mut out = String::new();
    for c in text.chars() {
        if c == '\n' || c == '\r' {
            break;
        }
        if out.len() + c.len_utf8() > REASON_BYTES_MAX {
            out.push_str("...");
            break;
        }
        out.push(c);
    }
    out
}

fn unescape_json_fragment(text: &str) -> String {
    let end = text.find('"').unwrap_or(text.len());
    let fragment = &text[..end];
    let mut out = String::with_capacity(fragment.len());
    let mut chars = fragment.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => break,
                Some(other) => out.push(other),
                None => break,
            }
        } else {
            out.push(c);
        }
    }
    out
}

pub fn classify(exit_code: Option<i32>, stderr: &str) -> Failure {
    if let Some(at) = stderr.find(UNSUPPORTED_MARKER) {
        let rest = &stderr[at + UNSUPPORTED_MARKER.len()..];
        return Failure::Unsupported(clip(&unescape_json_fragment(rest)));
    }
    let lines: Vec<&str> = stderr.lines().collect();
    let panicked = lines
        .iter()
        .enumerate()
        .find_map(|(index, line)| line.split_once(" panicked at ").map(|(_, at)| (index, at)));
    if let Some((index, at)) = panicked {
        let (location, next) = match at.split_once("\\n") {
            Some((location, rest)) => (unescape_json_fragment(location), unescape_json_fragment(rest)),
            None => (
                unescape_json_fragment(at),
                lines.get(index + 1).map_or(String::new(), |line| line.to_string()),
            ),
        };
        let location = location.trim().trim_end_matches(':');
        let message =
            Some(next.trim()).filter(|line| !line.is_empty() && !line.starts_with("note:") && !line.starts_with("stack backtrace:"));
        let reason = match message {
            Some(message) => format!("backend panicked at {location}: {message}"),
            None => format!("backend panicked at {location}"),
        };
        return Failure::Backend(clip(&reason));
    }
    match exit_code {
        None => return Failure::Backend("backend killed by a signal".to_string()),
        Some(1) => {}
        Some(code) => return Failure::Backend(format!("backend exited with status {code}")),
    }
    for marker in ["error: linking with", "internal compiler error"] {
        if let Some(at) = stderr.find(marker) {
            return Failure::Backend(clip(&unescape_json_fragment(&stderr[at..])));
        }
    }
    Failure::Source
}

pub fn warning_line(crate_name: &str, reason: &str) -> String {
    format!("{WARNING_PREFIX}{crate_name} built with LLVM: {}", clip(reason))
}
