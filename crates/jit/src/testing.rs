use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

const WORKER_STACK_BYTES: usize = 8 * 1024 * 1024;
const ENV_FORK_TESTS: &str = "NANORUST_JIT_FORK_TESTS";
#[cfg(target_os = "linux")]
const FORK_DETAIL_BYTES_MAX: usize = 16 * 1024;
#[cfg(target_os = "linux")]
const O_CLOEXEC: i32 = 0o2000000;

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn fork() -> i32;
    fn pipe2(fds: *mut i32, flags: i32) -> i32;
    fn read(fd: i32, buf: *mut std::ffi::c_void, count: usize) -> isize;
    fn write(fd: i32, buf: *const std::ffi::c_void, count: usize) -> isize;
    fn close(fd: i32) -> i32;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn _exit(status: i32) -> !;
}

fn fork_tests_enabled() -> bool {
    #[cfg(target_os = "linux")]
    {
        std::env::var(ENV_FORK_TESTS).is_ok_and(|value| value == "1" || value.eq_ignore_ascii_case("true"))
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = ENV_FORK_TESTS;
        false
    }
}

#[cfg(target_os = "linux")]
fn write_all_fd(fd: i32, bytes: &[u8]) {
    let mut written = 0usize;
    while written < bytes.len() {
        let n = unsafe { write(fd, bytes[written..].as_ptr().cast::<std::ffi::c_void>(), bytes.len() - written) };
        if n > 0 {
            written += n as usize;
        } else if n < 0 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
            continue;
        } else {
            break;
        }
    }
}

#[cfg(target_os = "linux")]
fn read_all_fd(fd: i32, max_bytes: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(64);
    let mut buf = [0u8; 512];
    while out.len() < max_bytes {
        let want = buf.len().min(max_bytes - out.len());
        let n = unsafe { read(fd, buf.as_mut_ptr().cast::<std::ffi::c_void>(), want) };
        if n > 0 {
            out.extend_from_slice(&buf[..n as usize]);
        } else if n == 0 {
            break;
        } else if io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
            continue;
        } else {
            break;
        }
    }
    out
}

#[cfg(target_os = "linux")]
fn encode_fork_outcome(outcome: &CallOutcome) -> Vec<u8> {
    let (tag, msg): (u8, &str) = match outcome {
        CallOutcome::Ok => (0, ""),
        CallOutcome::Panicked(message) => (1, message.as_str()),
        CallOutcome::ReturnedErr(message) => (2, message.as_str()),
    };
    let mut cut = msg.len().min(FORK_DETAIL_BYTES_MAX);
    while cut > 0 && !msg.is_char_boundary(cut) {
        cut -= 1;
    }
    let slice = &msg.as_bytes()[..cut];
    let mut frame = Vec::with_capacity(5 + slice.len());
    frame.push(tag);
    frame.extend_from_slice(&(slice.len() as u32).to_le_bytes());
    frame.extend_from_slice(slice);
    frame
}

#[cfg(target_os = "linux")]
fn decode_fork_outcome(frame: &[u8], wait_status: i32) -> CallOutcome {
    if frame.len() >= 5 {
        let tag = frame[0];
        let len = u32::from_le_bytes([frame[1], frame[2], frame[3], frame[4]]) as usize;
        if frame.len() >= 5 + len {
            let text = String::from_utf8_lossy(&frame[5..5 + len]).into_owned();
            return match tag {
                0 => CallOutcome::Ok,
                1 => CallOutcome::Panicked(text),
                2 => CallOutcome::ReturnedErr(text),
                _ => CallOutcome::Panicked(format!("corrupt fork test status tag {tag}")),
            };
        }
    }
    let term_sig = wait_status & 0x7f;
    if term_sig != 0 {
        CallOutcome::Panicked(format!("forked test child terminated by signal {term_sig}"))
    } else {
        let exit_code = (wait_status >> 8) & 0xff;
        CallOutcome::Panicked(format!("forked test child exited without status (code {exit_code})"))
    }
}

use nanorust_backend::{OptLevel, Target};
use nanorust_fncache::{Key, KeyContext, Keyer, SALT_BYTES, StreamDigest, digest};
use nanorust_index::DenseBitSet;
use nanorust_ir::{DataInit, FuncId, Module, SymbolRef, Type};
use std::hash::Hasher;

use crate::archive::{self, Archive};
use crate::eh::{CallOutcome, catch_jit_call, catch_jit_call_result_with_eh, catch_jit_call_with_eh};
use crate::elf::{
    CompactGroup, CompactSym, ELF_MAGIC, ElfModule, LoadUnit, ParsedObject, ParsedRef, ParsedRela, ParsedSection, ParsedSymbol,
    PatchReport, SHN_COMMON, SHN_UNDEF, SHT_NOBITS, STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC, parse_elf,
};
use crate::index_cache::{self, PersistentDepIndex};
use crate::table::{StrMap, StrSet, fx_hash_bytes};
use crate::{Engine, JitError};

pub const CACHE_HEADER: &str = "nanorust-jit-test-cache v1";
pub const CACHE_HEADER_V2: &str = "nanorust-jit-test-cache v2";
pub const TEST_PREFIX: &str = "test_";
pub const SHOULD_PANIC_MARK: &str = "should_panic";

const SHN_LORESERVE: u32 = 0xff00;
const SHF_MERGE: u64 = 0x10;
const SHF_STRINGS: u64 = 0x20;
const PC_RELATIVE_RELOCS: [u32; 5] = [2, 4, 9, 41, 42];
const PC_RELATIVE_BIAS: i64 = 4;
const EH_CIE_ID: u32 = 0;
const EH_LENGTH_64: u32 = 0xffff_ffff;
const EH_PC_BEGIN_OFFSET: usize = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestCase {
    pub name: String,
    pub should_panic: bool,
    pub expected_panic: Option<String>,
    pub ignored: bool,
    pub ignore_message: Option<String>,
    pub reach: Key,
    pub reached: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TestCallAbi {
    Void,
    RustTestFn,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TestOutcome {
    pub name: String,
    pub passed: bool,
    pub ignored: bool,
    pub detail: String,
    pub micros: f64,
}

pub fn is_test_name(name: &str) -> bool {
    name.starts_with(TEST_PREFIX)
}

pub fn expects_panic(name: &str) -> bool {
    name.contains(SHOULD_PANIC_MARK)
}

fn judge(case: &TestCase, result: Result<(), String>, started: Instant) -> TestOutcome {
    let outcome = match result {
        Ok(()) => CallOutcome::Ok,
        Err(msg) => CallOutcome::Panicked(msg),
    };
    judge_outcome(case, outcome, started)
}

fn judge_outcome(case: &TestCase, outcome: CallOutcome, started: Instant) -> TestOutcome {
    let micros = started.elapsed().as_secs_f64() * 1e6;
    let (passed, detail) = match (outcome, case.should_panic) {
        (CallOutcome::Ok, false) => (true, "ok".to_string()),
        (CallOutcome::Ok, true) => (false, "test did not panic as expected".to_string()),
        (CallOutcome::ReturnedErr(message), false) => (false, format!("Error: {message}")),
        (CallOutcome::ReturnedErr(message), true) => (false, format!("returned Err without panicking: {message}")),
        (CallOutcome::Panicked(message), true) => match &case.expected_panic {
            Some(expected) if !message.contains(expected.as_str()) => (
                false,
                format!("panic did not contain expected string '{expected}': got '{message}'"),
            ),
            _ => (true, format!("panicked as expected: {message}")),
        },
        (CallOutcome::Panicked(message), false) => (false, message),
    };
    TestOutcome {
        name: case.name.clone(),
        passed,
        ignored: false,
        detail,
        micros,
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HashCache {
    entries: BTreeMap<String, (String, bool)>,
    inputs: BTreeMap<String, (u64, u64)>,
    reach_symbols: BTreeMap<String, Vec<String>>,
    reach_inputs: BTreeMap<String, Vec<String>>,
    raw_reach: String,
}

impl HashCache {
    pub fn parse(text: &str) -> HashCache {
        let mut lines = text.lines();
        let Some(header) = lines.next() else {
            return HashCache::default();
        };
        if header == CACHE_HEADER {
            let mut entries = BTreeMap::new();
            for line in lines {
                let mut parts = line.splitn(3, ' ');
                let (Some(hash), Some(verdict), Some(name)) = (parts.next(), parts.next(), parts.next()) else {
                    continue;
                };
                entries.insert(name.to_string(), (hash.to_string(), verdict == "pass"));
            }
            return HashCache {
                entries,
                inputs: BTreeMap::new(),
                reach_symbols: BTreeMap::new(),
                reach_inputs: BTreeMap::new(),
                raw_reach: String::new(),
            };
        }
        if header != CACHE_HEADER_V2 {
            return HashCache::default();
        }
        let mut entries = BTreeMap::new();
        let mut inputs = BTreeMap::new();
        let mut reach_symbols = BTreeMap::new();
        let mut reach_inputs = BTreeMap::new();
        for line in lines {
            if let Some(rest) = line.strip_prefix("T ") {
                let mut parts = rest.splitn(3, ' ');
                if let (Some(hash), Some(verdict), Some(name)) = (parts.next(), parts.next(), parts.next()) {
                    entries.insert(name.to_string(), (hash.to_string(), verdict == "pass"));
                }
            } else if let Some(rest) = line.strip_prefix("I ") {
                let mut parts = rest.splitn(3, ' ');
                if let (Some(size_s), Some(mtime_s), Some(path)) = (parts.next(), parts.next(), parts.next())
                    && let (Ok(size), Ok(mtime)) = (size_s.parse::<u64>(), mtime_s.parse::<u64>())
                {
                    inputs.insert(path.to_string(), (size, mtime));
                }
            } else if let Some(rest) = line.strip_prefix("R ") {
                if let Some((name, list)) = rest.split_once('\t') {
                    let syms: Vec<String> = list.split(',').filter(|s| !s.is_empty()).map(str::to_string).collect();
                    reach_symbols.insert(name.to_string(), syms);
                }
            } else if let Some(rest) = line.strip_prefix("U ")
                && let Some((name, list)) = rest.split_once('\t')
            {
                let ins: Vec<String> = list.split(',').filter(|s| !s.is_empty()).map(str::to_string).collect();
                reach_inputs.insert(name.to_string(), ins);
            }
        }
        HashCache {
            entries,
            inputs,
            reach_symbols,
            reach_inputs,
            raw_reach: String::new(),
        }
    }

    fn parse_with_reach_mode(text: &str, parse_reach: bool) -> HashCache {
        if parse_reach {
            return HashCache::parse(text);
        }
        let Some(first_nl) = text.find('\n') else {
            return HashCache::default();
        };
        let header = text[..first_nl].trim_end_matches('\r');
        if header == CACHE_HEADER {
            return HashCache::parse(text);
        }
        if header != CACHE_HEADER_V2 {
            return HashCache::default();
        }
        let mut entries = BTreeMap::new();
        let mut inputs = BTreeMap::new();
        let mut raw_reach = String::new();
        let mut pos = first_nl + 1;
        while pos < text.len() {
            let rest_all = &text[pos..];
            if rest_all.starts_with("R ") || rest_all.starts_with("U ") {
                raw_reach.push_str(rest_all);
                break;
            }
            let line_end = rest_all.find('\n').map_or(text.len(), |n| pos + n);
            let line = text[pos..line_end].trim_end_matches('\r');
            if let Some(rest) = line.strip_prefix("T ") {
                let mut parts = rest.splitn(3, ' ');
                if let (Some(hash), Some(verdict), Some(name)) = (parts.next(), parts.next(), parts.next()) {
                    entries.insert(name.to_string(), (hash.to_string(), verdict == "pass"));
                }
            } else if let Some(rest) = line.strip_prefix("I ") {
                let mut parts = rest.splitn(3, ' ');
                if let (Some(size_s), Some(mtime_s), Some(path)) = (parts.next(), parts.next(), parts.next())
                    && let (Ok(size), Ok(mtime)) = (size_s.parse::<u64>(), mtime_s.parse::<u64>())
                {
                    inputs.insert(path.to_string(), (size, mtime));
                }
            }
            pos = if line_end < text.len() { line_end + 1 } else { text.len() };
        }
        HashCache {
            entries,
            inputs,
            reach_symbols: BTreeMap::new(),
            reach_inputs: BTreeMap::new(),
            raw_reach,
        }
    }

    fn materialize_raw_reach(&mut self) {
        if self.raw_reach.is_empty() {
            return;
        }
        let raw = std::mem::take(&mut self.raw_reach);
        for line in raw.lines() {
            if let Some(rest) = line.strip_prefix("R ") {
                if let Some((name, list)) = rest.split_once('\t') {
                    let syms: Vec<String> = list.split(',').filter(|s| !s.is_empty()).map(str::to_string).collect();
                    self.reach_symbols.entry(name.to_string()).or_insert(syms);
                }
            } else if let Some(rest) = line.strip_prefix("U ")
                && let Some((name, list)) = rest.split_once('\t')
            {
                let ins: Vec<String> = list.split(',').filter(|s| !s.is_empty()).map(str::to_string).collect();
                self.reach_inputs.entry(name.to_string()).or_insert(ins);
            }
        }
    }

    pub fn render(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::with_capacity(128 + self.entries.len() * 160 + self.raw_reach.len());
        out.push_str(CACHE_HEADER_V2);
        out.push('\n');
        for (path, &(size, mtime)) in &self.inputs {
            let _ = writeln!(out, "I {size} {mtime} {path}");
        }
        for (name, (hash, passed)) in &self.entries {
            out.push_str("T ");
            out.push_str(hash);
            out.push_str(if *passed { " pass " } else { " fail " });
            out.push_str(name);
            out.push('\n');
        }
        for (name, syms) in &self.reach_symbols {
            out.push_str("R ");
            out.push_str(name);
            out.push('\t');
            for (idx, sym) in syms.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                out.push_str(sym);
            }
            out.push('\n');
        }
        for (name, ins) in &self.reach_inputs {
            out.push_str("U ");
            out.push_str(name);
            out.push('\t');
            for (idx, item) in ins.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                out.push_str(item);
            }
            out.push('\n');
        }
        if !self.raw_reach.is_empty() {
            out.push_str(&self.raw_reach);
            if !out.ends_with('\n') {
                out.push('\n');
            }
        }
        out
    }

    pub fn check_unchanged_file(path: &Path, stamps: &BTreeMap<String, (u64, u64)>, filter: Option<&str>) -> Option<(usize, usize)> {
        use std::io::Read as _;
        if stamps.is_empty() {
            return None;
        }
        let mut file = std::fs::File::open(path).ok()?;
        let mut stack_buf = [0u8; 16384];
        let n = file.read(&mut stack_buf).ok()?;
        let owned;
        let text = if n < stack_buf.len() || stack_buf[..n].windows(3).any(|w| w == b"\nR " || w == b"\nU ") {
            std::str::from_utf8(&stack_buf[..n]).ok()?
        } else {
            let mut full = Vec::with_capacity(n * 2);
            full.extend_from_slice(&stack_buf[..n]);
            file.read_to_end(&mut full).ok()?;
            owned = String::from_utf8(full).ok()?;
            owned.as_str()
        };
        let mut lines = text.lines();
        if lines.next()? != CACHE_HEADER_V2 {
            return None;
        }
        let mut matched_inputs = 0usize;
        let mut matching_tests = 0usize;
        let mut total_tests = 0usize;
        for line in lines {
            if let Some(rest) = line.strip_prefix("I ") {
                let mut parts = rest.splitn(3, ' ');
                let (Some(size_s), Some(mtime_s), Some(p)) = (parts.next(), parts.next(), parts.next()) else {
                    return None;
                };
                let (Ok(size), Ok(mtime)) = (size_s.parse::<u64>(), mtime_s.parse::<u64>()) else {
                    return None;
                };
                if stamps.get(p) != Some(&(size, mtime)) {
                    return None;
                }
                matched_inputs += 1;
            } else if let Some(rest) = line.strip_prefix("T ") {
                let mut parts = rest.splitn(3, ' ');
                let (Some(_hash), Some(verdict), Some(name)) = (parts.next(), parts.next(), parts.next()) else {
                    continue;
                };
                total_tests += 1;
                if filter.is_some_and(|needle| !name.contains(needle)) {
                    continue;
                }
                if verdict != "pass" {
                    return None;
                }
                matching_tests += 1;
            } else if line.starts_with("R ") || line.starts_with("U ") {
                break;
            }
        }
        if matched_inputs == stamps.len() {
            Some((matching_tests, total_tests))
        } else {
            None
        }
    }

    pub fn load(path: &Path) -> HashCache {
        std::fs::read_to_string(path)
            .map(|text| HashCache::parse(&text))
            .unwrap_or_default()
    }

    pub fn load_for_run(path: &Path, parse_reach: bool) -> HashCache {
        std::fs::read_to_string(path)
            .map(|text| HashCache::parse_with_reach_mode(&text, parse_reach))
            .unwrap_or_default()
    }

    pub fn store(&self, path: &Path) -> io::Result<()> {
        let mut tmp = path.as_os_str().to_owned();
        tmp.push(".tmp");
        std::fs::write(&tmp, self.render())?;
        std::fs::rename(&tmp, path)
    }

    pub fn needs_run(&self, case: &TestCase) -> bool {
        match self.entries.get(&case.name) {
            Some((hash, passed)) => {
                if !*passed || hash.len() != 32 {
                    return true;
                }
                const HEX: &[u8; 16] = b"0123456789abcdef";
                let hb = hash.as_bytes();
                for (w, &word) in case.reach.0.iter().enumerate() {
                    let base = w * 16;
                    for nib in 0..16 {
                        let v = ((word >> ((15 - nib) * 4)) & 0xf) as usize;
                        if hb[base + nib] != HEX[v] {
                            return true;
                        }
                    }
                }
                false
            }
            None => true,
        }
    }

    pub fn record(&mut self, case: &TestCase, passed: bool) {
        self.entries.insert(case.name.clone(), (case.reach.hex(), passed));
    }

    pub fn has_reach(&self, name: &str) -> bool {
        (!self.raw_reach.is_empty() && self.entries.contains_key(name))
            || (self.reach_symbols.contains_key(name) && self.reach_inputs.contains_key(name))
    }

    pub fn retain_tests(&mut self, cases: &[TestCase]) {
        if self.entries.len() == cases.len()
            && self.reach_symbols.len() <= cases.len()
            && self.reach_inputs.len() <= cases.len()
            && cases.iter().all(|case| self.entries.contains_key(&case.name))
        {
            return;
        }
        self.materialize_raw_reach();
        let names: BTreeSet<&str> = cases.iter().map(|case| case.name.as_str()).collect();
        self.entries.retain(|name, _| names.contains(name.as_str()));
        self.reach_symbols.retain(|name, _| names.contains(name.as_str()));
        self.reach_inputs.retain(|name, _| names.contains(name.as_str()));
    }

    pub fn set_inputs(&mut self, inputs: BTreeMap<String, (u64, u64)>) {
        self.inputs = inputs;
    }

    pub fn inputs_unchanged(&self, stamps: &BTreeMap<String, (u64, u64)>) -> bool {
        !self.inputs.is_empty() && self.inputs == *stamps
    }

    pub fn record_reach(&mut self, name: &str, mut symbols: Vec<String>, mut inputs: Vec<String>) {
        symbols.sort();
        symbols.dedup();
        inputs.sort();
        inputs.dedup();
        self.reach_symbols.insert(name.to_string(), symbols);
        self.reach_inputs.insert(name.to_string(), inputs);
    }

    pub fn record_reach_sorted(&mut self, name: &str, symbols: Vec<String>, inputs: Vec<String>) {
        self.reach_symbols.insert(name.to_string(), symbols);
        self.reach_inputs.insert(name.to_string(), inputs);
    }

    pub fn all_matching_passed(&self, filter: Option<&str>) -> Option<(usize, usize)> {
        if self.inputs.is_empty() && self.entries.is_empty() {
            return None;
        }
        let mut matching = 0usize;
        for (name, &(_, passed)) in &self.entries {
            if filter.is_some_and(|needle| !name.contains(needle)) {
                continue;
            }
            if !passed {
                return None;
            }
            matching += 1;
        }
        Some((matching, self.entries.len()))
    }

    pub fn affected_tests(&self, changed_inputs: &BTreeSet<String>, changed_symbols: &BTreeSet<String>) -> Option<BTreeSet<String>> {
        if self.entries.is_empty() || (self.reach_inputs.is_empty() && self.reach_symbols.is_empty()) {
            return None;
        }
        let mut affected = BTreeSet::new();
        for (name, &(_, passed)) in &self.entries {
            if !passed {
                affected.insert(name.clone());
                continue;
            }
            let input_hit = !changed_inputs.is_empty()
                && self.reach_inputs.get(name).is_some_and(|ins| {
                    ins.iter().any(|item| {
                        changed_inputs.contains(item)
                            || changed_inputs
                                .iter()
                                .any(|c| item.ends_with(c.as_str()) || c.ends_with(item.as_str()))
                    })
                });
            let sym_hit = !changed_symbols.is_empty()
                && self
                    .reach_symbols
                    .get(name)
                    .is_some_and(|syms| syms.iter().any(|s| changed_symbols.contains(s)));
            if input_hit || sym_hit {
                affected.insert(name.clone());
            }
        }
        Some(affected)
    }

    pub fn test_names(&self) -> Vec<String> {
        self.entries.keys().cloned().collect()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

fn combine(name: &str, mut keys: Vec<Key>, mut leaves: Vec<&str>) -> Key {
    let mut buf = Vec::new();
    combine_with_buf(name, &mut keys, &mut leaves, &mut buf)
}

fn combine_with_buf(name: &str, keys: &mut [Key], leaves: &mut Vec<&str>, _buf: &mut Vec<u8>) -> Key {
    keys.sort_unstable();
    leaves.sort_unstable();
    leaves.dedup();
    let mut hasher = StreamDigest::new();
    hasher.write(name.as_bytes());
    hasher.write(&[0]);
    for key in keys.iter() {
        hasher.write(&key.to_bytes());
    }
    for leaf in leaves.iter() {
        hasher.write(leaf.as_bytes());
        hasher.write(&[0]);
    }
    hasher.finish_key()
}

pub struct IrTestSuite {
    tests: Vec<TestCase>,
    funcs: Vec<FuncId>,
    returns: Vec<Option<Type>>,
}

impl IrTestSuite {
    pub fn discover(module: &Module) -> IrTestSuite {
        let context = KeyContext {
            target: Target::X86_64Linux,
            opt: OptLevel::Template,
            salt: [0; SALT_BYTES],
        };
        let mut keyer = Keyer::new();
        let mut nodes: BTreeMap<SymbolRef, (Option<Key>, Vec<SymbolRef>)> = BTreeMap::new();
        let mut tests = Vec::new();
        let mut funcs = Vec::new();
        let mut returns = Vec::new();
        for (idx, func) in module.funcs.iter_enumerated() {
            if func.body.is_none() || !is_test_name(&func.name) || !func.sig.params.is_empty() {
                continue;
            }
            let root = SymbolRef::Func(idx);
            let mut seen: BTreeSet<SymbolRef> = BTreeSet::new();
            let mut queue = VecDeque::from([root]);
            let mut keys = Vec::new();
            let mut leaves = Vec::new();
            seen.insert(root);
            while let Some(node) = queue.pop_front() {
                let (key, edges) = nodes
                    .entry(node)
                    .or_insert_with(|| ir_node(module, node, &mut keyer, &context))
                    .clone();
                match key {
                    Some(key) => keys.push(key),
                    None => leaves.push(ir_symbol_name(module, node)),
                }
                for edge in edges {
                    if seen.insert(edge) {
                        queue.push_back(edge);
                    }
                }
            }
            tests.push(TestCase {
                name: func.name.clone(),
                should_panic: expects_panic(&func.name),
                expected_panic: None,
                ignored: false,
                ignore_message: None,
                reach: combine(&func.name, keys, leaves),
                reached: seen.len(),
            });
            funcs.push(idx);
            returns.push(func.sig.returns.first().map(|param| param.ty));
        }
        IrTestSuite { tests, funcs, returns }
    }

    pub fn tests(&self) -> &[TestCase] {
        &self.tests
    }

    pub fn run(&self, engine: &Engine, idx: usize) -> TestOutcome {
        let case = &self.tests[idx];
        let func = self.funcs[idx];
        let ret = self.returns[idx];
        let started = Instant::now();
        let result = match catch_jit_call(|| engine.call(func, &[])) {
            Ok(Ok(values)) => match (ret, values.first()) {
                (Some(ty), Some(&value)) if value & ty.mask() != 0 => Err(format!("returned {}", value & ty.mask())),
                _ => Ok(()),
            },
            Ok(Err(error)) => Err(error.to_string()),
            Err(message) => Err(message),
        };
        judge(case, result, started)
    }
}

fn ir_symbol_name(module: &Module, node: SymbolRef) -> &str {
    match node {
        SymbolRef::Func(func) => &module.func(func).name,
        SymbolRef::Data(data) => &module.data(data).name,
    }
}

fn ir_node(module: &Module, node: SymbolRef, keyer: &mut Keyer, context: &KeyContext) -> (Option<Key>, Vec<SymbolRef>) {
    match node {
        SymbolRef::Func(func) => {
            if module.func(func).body.is_none() {
                return (None, Vec::new());
            }
            let key = keyer.key(module, func, context);
            let refs = keyer.refs().to_vec();
            let mut buf = Vec::with_capacity(16 + refs.len() * 16);
            buf.extend_from_slice(&key.to_bytes());
            for target in &refs {
                buf.extend_from_slice(ir_symbol_name(module, *target).as_bytes());
                buf.push(0);
            }
            (Some(digest(&buf)), refs)
        }
        SymbolRef::Data(data) => {
            let data = module.data(data);
            let mut buf = Vec::new();
            buf.extend_from_slice(data.name.as_bytes());
            buf.push(0);
            buf.extend_from_slice(&data.align.to_le_bytes());
            buf.push(u8::from(data.mutable) | (u8::from(data.tls) << 1));
            let mut edges = Vec::new();
            match &data.init {
                None => buf.push(0),
                Some(DataInit::Zeros(size)) => {
                    buf.push(1);
                    buf.extend_from_slice(&size.to_le_bytes());
                }
                Some(DataInit::Alias(target)) => {
                    buf.push(3);
                    buf.extend_from_slice(ir_symbol_name(module, SymbolRef::Data(*target)).as_bytes());
                    buf.push(0);
                    edges.push(SymbolRef::Data(*target));
                }
                Some(DataInit::Bytes { bytes, relocs }) => {
                    buf.push(2);
                    buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
                    buf.extend_from_slice(bytes);
                    for reloc in relocs {
                        buf.extend_from_slice(&reloc.offset.to_le_bytes());
                        buf.extend_from_slice(&reloc.addend.to_le_bytes());
                        buf.extend_from_slice(ir_symbol_name(module, reloc.target).as_bytes());
                        buf.push(0);
                        edges.push(reloc.target);
                    }
                }
            }
            (Some(digest(&buf)), edges)
        }
    }
}

type Node = (u32, u32);

#[derive(Clone, Copy)]
enum Edge<'a> {
    Node(Node),
    Leaf(&'a str),
}

const UNIT_CACHE_MIN_BYTES: usize = 8 * 1024;
const UNIT_CACHE_MAX_ENTRIES: usize = 16;

#[derive(Clone, Copy)]
struct GlobalSlot {
    hash: u64,
    name_off: u32,
    name_len: u32,
    shndx: u32,
    strong: bool,
}

const EMPTY_GLOBAL_SLOT: GlobalSlot = GlobalSlot {
    hash: 0,
    name_off: u32::MAX,
    name_len: 0,
    shndx: 0,
    strong: false,
};

struct CachedUnitMeta {
    bytes_len: usize,
    shoff: usize,
    shnum: usize,
    digest: (u64, u64),
    sections: Vec<ParsedSection>,
    symbols: Vec<CompactSym>,
    first_global: usize,
    shstrtab_range: (usize, usize),
    strtab_range: (usize, usize),
    rela_for_sec: Vec<u32>,
    extra_rela_secs: Vec<(u32, u32)>,
    rela_secs: Vec<u32>,
    groups: Vec<CompactGroup>,
    eh_extra_offsets: Vec<u32>,
    eh_extra_syms: Vec<u32>,
    sec_syms: (Vec<u32>, Vec<u32>),
    sec_local_syms: (Vec<u32>, Vec<u32>),
    global_slots: Vec<GlobalSlot>,
    has_common: bool,
    has_abs: bool,
    eh_frame_sec: Option<u32>,
}

static UNIT_META_CACHE: Mutex<Vec<Arc<CachedUnitMeta>>> = Mutex::new(Vec::new());

#[inline]
fn hash_slice_into(bytes: &[u8], h0: &mut u64, h1: &mut u64) {
    let mut a0 = *h0;
    let mut a1 = *h1;
    let mut a2 = a0 ^ 0xbf58476d1ce4e5b9;
    let mut a3 = a1 ^ 0x94d049bb133111eb;
    let (chunks, mut rem) = bytes.as_chunks::<32>();
    for chunk in chunks {
        let w0 = u64::from_le_bytes(chunk[0..8].try_into().expect("8"));
        let w1 = u64::from_le_bytes(chunk[8..16].try_into().expect("8"));
        let w2 = u64::from_le_bytes(chunk[16..24].try_into().expect("8"));
        let w3 = u64::from_le_bytes(chunk[24..32].try_into().expect("8"));
        a0 = (a0.rotate_left(5) ^ w0).wrapping_mul(0x517cc1b727220a95);
        a1 = (a1.rotate_left(7) ^ w1).wrapping_mul(0x9e3779b97f4a7c15);
        a2 = (a2.rotate_left(11) ^ w2).wrapping_mul(0xbf58476d1ce4e5b9);
        a3 = (a3.rotate_left(13) ^ w3).wrapping_mul(0x94d049bb133111eb);
    }
    while rem.len() >= 8 {
        let w = u64::from_le_bytes(rem[0..8].try_into().expect("8"));
        a0 = (a0.rotate_left(5) ^ w).wrapping_mul(0x517cc1b727220a95);
        rem = &rem[8..];
    }
    for &b in rem {
        a1 = (a1.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x9e3779b97f4a7c15);
    }
    *h0 = a0 ^ a2.rotate_left(17);
    *h1 = a1 ^ a3.rotate_right(19);
}

fn fast_elf_meta_key(bytes: &[u8]) -> Option<(usize, usize, usize, (u64, u64))> {
    if bytes.len() < 64 || bytes[0..4] != ELF_MAGIC {
        return None;
    }
    let shoff = u64::from_le_bytes(bytes[40..48].try_into().expect("8")) as usize;
    let shentsize = u16::from_le_bytes(bytes[58..60].try_into().expect("2")) as usize;
    let mut shnum = u16::from_le_bytes(bytes[60..62].try_into().expect("2")) as usize;
    if shentsize < 64 || shoff == 0 || shoff + 64 > bytes.len() {
        return None;
    }
    if shnum == 0 {
        shnum = u64::from_le_bytes(bytes[shoff + 32..shoff + 40].try_into().expect("8")) as usize;
    }
    let sht_end = shoff.checked_add(shnum.checked_mul(shentsize)?)?;
    if sht_end > bytes.len() {
        return None;
    }
    let mut h0 = 0x517cc1b727220a95u64 ^ (bytes.len() as u64);
    let mut h1 = 0x9e3779b97f4a7c15u64 ^ (shnum as u64);
    hash_slice_into(&bytes[..64], &mut h0, &mut h1);
    hash_slice_into(&bytes[shoff..sht_end], &mut h0, &mut h1);
    for idx in 0..shnum {
        let base = shoff + idx * shentsize;
        let kind = u32::from_le_bytes(bytes[base + 4..base + 8].try_into().expect("4"));
        if kind == 2 {
            let off = u64::from_le_bytes(bytes[base + 24..base + 32].try_into().expect("8")) as usize;
            let sz = u64::from_le_bytes(bytes[base + 32..base + 40].try_into().expect("8")) as usize;
            let link = u32::from_le_bytes(bytes[base + 40..base + 44].try_into().expect("4")) as usize;
            if let Some(s) = bytes.get(off..off.saturating_add(sz)) {
                hash_slice_into(s, &mut h0, &mut h1);
            }
            if link < shnum {
                let lb = shoff + link * shentsize;
                let loff = u64::from_le_bytes(bytes[lb + 24..lb + 32].try_into().expect("8")) as usize;
                let lsz = u64::from_le_bytes(bytes[lb + 32..lb + 40].try_into().expect("8")) as usize;
                if let Some(s) = bytes.get(loff..loff.saturating_add(lsz)) {
                    hash_slice_into(s, &mut h0, &mut h1);
                }
            }
        }
    }
    h0 ^= h1.rotate_left(23);
    h1 ^= h0.rotate_right(19);
    Some((bytes.len(), shoff, shnum, (h0, h1)))
}

fn build_sec_global_syms(parsed: &ParsedObject<'_>) -> (Vec<u32>, Vec<u32>) {
    let sec_count = parsed.sections.len();
    let mut counts = vec![0u32; sec_count];
    let mut total_syms = 0usize;
    for sym in &parsed.symbols[parsed.first_global..] {
        if matches!(sym.bind, STB_GLOBAL | STB_WEAK)
            && sym.shndx != SHN_UNDEF
            && sym.shndx < SHN_LORESERVE
            && !sym.name.is_empty()
            && let Some(c) = counts.get_mut(sym.shndx as usize)
        {
            *c += 1;
            total_syms += 1;
        }
    }
    let mut offsets = Vec::with_capacity(sec_count + 1);
    let mut sum = 0u32;
    for &c in &counts {
        offsets.push(sum);
        sum += c;
    }
    offsets.push(sum);
    let mut data = vec![0u32; total_syms];
    counts.copy_from_slice(&offsets[..sec_count]);
    for (rel_idx, sym) in parsed.symbols[parsed.first_global..].iter().enumerate() {
        let idx = parsed.first_global + rel_idx;
        if matches!(sym.bind, STB_GLOBAL | STB_WEAK)
            && sym.shndx != SHN_UNDEF
            && sym.shndx < SHN_LORESERVE
            && !sym.name.is_empty()
            && let Some(pos) = counts.get_mut(sym.shndx as usize)
        {
            data[*pos as usize] = idx as u32;
            *pos += 1;
        }
    }
    (offsets, data)
}

fn build_global_slots(parsed: &ParsedObject<'_>) -> Vec<GlobalSlot> {
    let globals = &parsed.symbols[parsed.first_global..];
    let mut count = 0usize;
    for sym in globals {
        if matches!(sym.bind, STB_GLOBAL | STB_WEAK)
            && sym.shndx != SHN_UNDEF
            && sym.shndx != SHN_COMMON
            && sym.shndx < SHN_LORESERVE
            && !sym.name.is_empty()
        {
            count += 1;
        }
    }
    if count == 0 {
        return Vec::new();
    }
    let cap = (count * 2).next_power_of_two().max(16);
    let mask = cap - 1;
    let mut slots = vec![EMPTY_GLOBAL_SLOT; cap];
    let strtab_base = parsed.strtab.as_ptr() as usize;
    for sym in globals {
        if !matches!(sym.bind, STB_GLOBAL | STB_WEAK)
            || sym.shndx == SHN_UNDEF
            || sym.shndx == SHN_COMMON
            || sym.shndx >= SHN_LORESERVE
            || sym.name.is_empty()
        {
            continue;
        }
        let name_bytes = sym.name.as_bytes();
        let name_off = (name_bytes.as_ptr() as usize).saturating_sub(strtab_base) as u32;
        let name_len = name_bytes.len() as u32;
        let hash = fx_hash_bytes(name_bytes);
        let strong = sym.bind == STB_GLOBAL;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = &mut slots[idx];
            if slot.name_off == u32::MAX {
                *slot = GlobalSlot {
                    hash,
                    name_off,
                    name_len,
                    shndx: sym.shndx,
                    strong,
                };
                break;
            }
            if slot.hash == hash && slot.name_len == name_len {
                let s = slot.name_off as usize;
                if &parsed.strtab[s..s + slot.name_len as usize] == name_bytes {
                    if !slot.strong && strong {
                        slot.shndx = sym.shndx;
                        slot.strong = true;
                    }
                    break;
                }
            }
            idx = (idx + 1) & mask;
        }
    }
    slots
}

enum UnitParsed<'a> {
    Owned(ParsedObject<'a>),
    Cached {
        meta: Arc<CachedUnitMeta>,
        shstrtab: &'a [u8],
        strtab: &'a [u8],
    },
}

fn build_sec_local_syms(parsed: &ParsedObject<'_>) -> (Vec<u32>, Vec<u32>) {
    let sec_count = parsed.sections.len();
    let local_end = if parsed.first_global > 0 {
        parsed.first_global
    } else {
        parsed.symbols.len()
    };
    let mut counts = vec![0u32; sec_count];
    let mut total_syms = 0usize;
    for sym in &parsed.symbols[..local_end] {
        if sym.bind == STB_LOCAL
            && sym.shndx != SHN_UNDEF
            && sym.shndx < SHN_LORESERVE
            && sym.name_off != 0
            && sym.kind != 3
            && sym.kind != 4
            && let Some(c) = counts.get_mut(sym.shndx as usize)
        {
            *c += 1;
            total_syms += 1;
        }
    }
    let mut offsets = Vec::with_capacity(sec_count + 1);
    let mut sum = 0u32;
    for &c in &counts {
        offsets.push(sum);
        sum += c;
    }
    offsets.push(sum);
    let mut data = vec![0u32; total_syms];
    counts.copy_from_slice(&offsets[..sec_count]);
    for (idx, sym) in parsed.symbols[..local_end].iter().enumerate() {
        if sym.bind == STB_LOCAL
            && sym.shndx != SHN_UNDEF
            && sym.shndx < SHN_LORESERVE
            && sym.name_off != 0
            && sym.kind != 3
            && sym.kind != 4
            && let Some(pos) = counts.get_mut(sym.shndx as usize)
        {
            data[*pos as usize] = idx as u32;
            *pos += 1;
        }
    }
    (offsets, data)
}

struct Unit<'a> {
    bytes: &'a [u8],
    storage: UnitParsed<'a>,
    sec_syms: OnceCell<(Vec<u32>, Vec<u32>)>,
    eh_indexed: bool,
    eh_extra_offsets: Vec<u32>,
    eh_extra_syms: Vec<u32>,
}

impl<'a> Unit<'a> {
    fn new(bytes: &'a [u8]) -> Result<Unit<'a>, JitError> {
        if bytes.len() >= UNIT_CACHE_MIN_BYTES
            && let Some((blen, shoff, shnum, digest)) = fast_elf_meta_key(bytes)
        {
            if let Ok(cache) = UNIT_META_CACHE.lock()
                && let Some(hit) = cache
                    .iter()
                    .find(|m| m.bytes_len == blen && m.shoff == shoff && m.shnum == shnum && m.digest == digest)
            {
                let meta = Arc::clone(hit);
                let shstrtab = &bytes[meta.shstrtab_range.0..meta.shstrtab_range.1];
                let strtab = &bytes[meta.strtab_range.0..meta.strtab_range.1];
                return Ok(Unit {
                    bytes,
                    storage: UnitParsed::Cached { meta, shstrtab, strtab },
                    sec_syms: OnceCell::new(),
                    eh_indexed: true,
                    eh_extra_offsets: Vec::new(),
                    eh_extra_syms: Vec::new(),
                });
            }
            let parsed = parse_elf(bytes)?;
            let mut unit = Unit {
                bytes,
                storage: UnitParsed::Owned(parsed),
                sec_syms: OnceCell::new(),
                eh_indexed: false,
                eh_extra_offsets: Vec::new(),
                eh_extra_syms: Vec::new(),
            };
            unit.ensure_eh_indexed();
            let UnitParsed::Owned(parsed) = unit.storage else { unreachable!() };
            let sec_syms = build_sec_global_syms(&parsed);
            let sec_local_syms = build_sec_local_syms(&parsed);
            let global_slots = build_global_slots(&parsed);
            let base_ptr = bytes.as_ptr() as usize;
            let shstrtab_start = if parsed.shstrtab.is_empty() {
                0
            } else {
                (parsed.shstrtab.as_ptr() as usize) - base_ptr
            };
            let strtab_start = if parsed.strtab.is_empty() {
                0
            } else {
                (parsed.strtab.as_ptr() as usize) - base_ptr
            };
            let strtab_ptr = parsed.strtab.as_ptr() as usize;
            let cached_syms: Vec<CompactSym> = parsed
                .symbols
                .iter()
                .map(|s| CompactSym {
                    name_off: if s.name.is_empty() {
                        s.name_off
                    } else {
                        ((s.name.as_ptr() as usize) - strtab_ptr) as u32
                    },
                    name_len: s.name.len() as u32,
                    bind: s.bind,
                    kind: s.kind,
                    shndx: s.shndx,
                    value: s.value,
                    size: s.size,
                })
                .collect();
            let cached_groups: Vec<CompactGroup> = parsed
                .groups
                .iter()
                .map(|g| CompactGroup {
                    sig_off: if g.signature.is_empty() {
                        0
                    } else {
                        ((g.signature.as_ptr() as usize) - strtab_ptr) as u32
                    },
                    sig_len: g.signature.len() as u32,
                    is_comdat: g.is_comdat,
                    members: g.members.clone(),
                })
                .collect();
            let shstrtab = parsed.shstrtab;
            let strtab = parsed.strtab;
            let meta = Arc::new(CachedUnitMeta {
                bytes_len: blen,
                shoff,
                shnum,
                digest,
                sections: parsed.sections,
                symbols: cached_syms,
                first_global: parsed.first_global,
                shstrtab_range: (shstrtab_start, shstrtab_start + shstrtab.len()),
                strtab_range: (strtab_start, strtab_start + strtab.len()),
                rela_for_sec: parsed.rela_for_sec,
                extra_rela_secs: parsed.extra_rela_secs,
                rela_secs: parsed.rela_secs,
                groups: cached_groups,
                eh_extra_offsets: unit.eh_extra_offsets,
                eh_extra_syms: unit.eh_extra_syms,
                sec_syms,
                sec_local_syms,
                global_slots,
                has_common: parsed.has_common,
                has_abs: parsed.has_abs,
                eh_frame_sec: parsed.eh_frame_sec,
            });
            if let Ok(mut cache) = UNIT_META_CACHE.lock() {
                if cache.len() >= UNIT_CACHE_MAX_ENTRIES {
                    cache.remove(0);
                }
                cache.push(Arc::clone(&meta));
            }
            return Ok(Unit {
                bytes,
                storage: UnitParsed::Cached { meta, shstrtab, strtab },
                sec_syms: OnceCell::new(),
                eh_indexed: true,
                eh_extra_offsets: Vec::new(),
                eh_extra_syms: Vec::new(),
            });
        }
        let parsed = parse_elf(bytes)?;
        Ok(Unit {
            bytes,
            storage: UnitParsed::Owned(parsed),
            sec_syms: OnceCell::new(),
            eh_indexed: false,
            eh_extra_offsets: Vec::new(),
            eh_extra_syms: Vec::new(),
        })
    }

    #[inline]
    fn as_parsed_ref(&'a self) -> ParsedRef<'a> {
        match &self.storage {
            UnitParsed::Owned(p) => ParsedRef::Owned(p),
            UnitParsed::Cached { meta, strtab, .. } => ParsedRef::Compact {
                strtab,
                sections: &meta.sections,
                symbols: &meta.symbols,
                first_global: meta.first_global,
                rela_for_sec: &meta.rela_for_sec,
                extra_rela_secs: &meta.extra_rela_secs,
                rela_secs: &meta.rela_secs,
                groups: &meta.groups,
                sec_syms_off: &meta.sec_syms.0,
                sec_syms_idx: &meta.sec_syms.1,
                sec_local_off: &meta.sec_local_syms.0,
                sec_local_idx: &meta.sec_local_syms.1,
                has_common: meta.has_common,
                has_abs: meta.has_abs,
                eh_frame_sec: meta.eh_frame_sec,
            },
        }
    }

    #[inline]
    fn has_lazy_index(&self) -> bool {
        matches!(self.storage, UnitParsed::Cached { .. })
    }

    #[inline]
    fn sections(&self) -> &[ParsedSection] {
        match &self.storage {
            UnitParsed::Owned(p) => &p.sections,
            UnitParsed::Cached { meta, .. } => &meta.sections,
        }
    }

    #[inline]
    fn first_global(&self) -> usize {
        match &self.storage {
            UnitParsed::Owned(p) => p.first_global,
            UnitParsed::Cached { meta, .. } => meta.first_global,
        }
    }

    #[inline]
    fn sym_count(&self) -> usize {
        match &self.storage {
            UnitParsed::Owned(p) => p.symbols.len(),
            UnitParsed::Cached { meta, .. } => meta.symbols.len(),
        }
    }

    #[inline]
    fn sym_at(&self, idx: usize) -> Option<ParsedSymbol<'a>> {
        match &self.storage {
            UnitParsed::Owned(p) => p.symbols.get(idx).copied(),
            UnitParsed::Cached { meta, strtab, .. } => {
                let s = meta.symbols.get(idx)?;
                let name = if s.name_len == 0 {
                    ""
                } else {
                    let start = s.name_off as usize;
                    unsafe { std::str::from_utf8_unchecked(&strtab[start..start + s.name_len as usize]) }
                };
                Some(ParsedSymbol {
                    name,
                    name_off: s.name_off,
                    bind: s.bind,
                    kind: s.kind,
                    shndx: s.shndx,
                    value: s.value,
                    size: s.size,
                })
            }
        }
    }

    #[inline]
    fn sym_name_of(&self, sym: &ParsedSymbol<'a>) -> &'a str {
        if !sym.name.is_empty() || sym.name_off == 0 {
            return sym.name;
        }
        let table = match &self.storage {
            UnitParsed::Owned(p) => p.strtab,
            UnitParsed::Cached { strtab, .. } => strtab,
        };
        let off = sym.name_off as usize;
        if off >= table.len() {
            return "";
        }
        let rest = &table[off..];
        let len = crate::table::find_nul(rest).unwrap_or(rest.len());
        std::str::from_utf8(&rest[..len]).unwrap_or("")
    }

    #[inline]
    fn section_name(&self, sec_idx: usize) -> &'a str {
        match &self.storage {
            UnitParsed::Owned(p) => p.section_name(sec_idx),
            UnitParsed::Cached { meta, shstrtab, .. } => {
                let off = meta.sections[sec_idx].name_off as usize;
                if off == 0 || off >= shstrtab.len() {
                    return "";
                }
                let rest = &shstrtab[off..];
                let len = crate::table::find_nul(rest).unwrap_or(rest.len());
                std::str::from_utf8(&rest[..len]).unwrap_or("")
            }
        }
    }

    #[inline]
    fn rela_secs(&self) -> &[u32] {
        match &self.storage {
            UnitParsed::Owned(p) => &p.rela_secs,
            UnitParsed::Cached { meta, .. } => &meta.rela_secs,
        }
    }

    #[inline]
    fn for_each_rela_in_sec<E>(&self, rela_sec_idx: usize, mut f: impl FnMut(ParsedRela) -> Result<(), E>) -> Result<(), E> {
        let sec = &self.sections()[rela_sec_idx];
        let count = sec.size / 24;
        let base = sec.offset;
        for entry in 0..count {
            let at = base + entry * 24;
            let offset = u64::from_le_bytes(self.bytes[at..at + 8].try_into().expect("u64")) as usize;
            let r_info = u64::from_le_bytes(self.bytes[at + 8..at + 16].try_into().expect("u64"));
            let addend = u64::from_le_bytes(self.bytes[at + 16..at + 24].try_into().expect("u64")) as i64;
            let sym_idx = (r_info >> 32) as usize;
            let r_type = (r_info & 0xffff_ffff) as u32;
            f(ParsedRela {
                offset,
                sym_idx,
                r_type,
                addend,
            })?;
        }
        Ok(())
    }

    #[inline]
    fn for_each_section_rela<E>(&self, target_sec: usize, mut f: impl FnMut(ParsedRela) -> Result<(), E>) -> Result<(), E> {
        let (rela_for_sec, extra_rela_secs) = match &self.storage {
            UnitParsed::Owned(p) => (&p.rela_for_sec[..], &p.extra_rela_secs[..]),
            UnitParsed::Cached { meta, .. } => (&meta.rela_for_sec[..], &meta.extra_rela_secs[..]),
        };
        let primary = rela_for_sec.get(target_sec).copied().unwrap_or(u32::MAX);
        if primary == u32::MAX {
            return Ok(());
        }
        self.for_each_rela_in_sec(primary as usize, &mut f)?;
        if !extra_rela_secs.is_empty() {
            for &(t, r) in extra_rela_secs {
                if t as usize == target_sec {
                    self.for_each_rela_in_sec(r as usize, &mut f)?;
                }
            }
        }
        Ok(())
    }

    #[inline]
    fn section_rela_count(&self, target_sec: usize) -> usize {
        let (sections, rela_for_sec, extra_rela_secs) = match &self.storage {
            UnitParsed::Owned(p) => (&p.sections[..], &p.rela_for_sec[..], &p.extra_rela_secs[..]),
            UnitParsed::Cached { meta, .. } => (&meta.sections[..], &meta.rela_for_sec[..], &meta.extra_rela_secs[..]),
        };
        let primary = rela_for_sec.get(target_sec).copied().unwrap_or(u32::MAX);
        if primary == u32::MAX {
            return 0;
        }
        let mut total = sections[primary as usize].size / 24;
        if !extra_rela_secs.is_empty() {
            for &(t, r) in extra_rela_secs {
                if t as usize == target_sec {
                    total += sections[r as usize].size / 24;
                }
            }
        }
        total
    }

    #[inline]
    fn for_each_comdat_group(&self, mut f: impl FnMut(&'a str, &[usize])) {
        match &self.storage {
            UnitParsed::Owned(p) => {
                for g in &p.groups {
                    if g.is_comdat && !g.signature.is_empty() {
                        f(g.signature, &g.members);
                    }
                }
            }
            UnitParsed::Cached { meta, strtab, .. } => {
                for g in &meta.groups {
                    if g.is_comdat && g.sig_len > 0 {
                        let s = g.sig_off as usize;
                        let sig = unsafe { std::str::from_utf8_unchecked(&strtab[s..s + g.sig_len as usize]) };
                        f(sig, &g.members);
                    }
                }
            }
        }
    }

    #[inline]
    fn find_global_def(&self, name: &str) -> Option<(&'a str, u32, bool)> {
        let UnitParsed::Cached { meta, strtab, .. } = &self.storage else {
            return None;
        };
        let slots = &meta.global_slots;
        if slots.is_empty() {
            return None;
        }
        let target = name.as_bytes();
        let hash = fx_hash_bytes(target);
        let mask = slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = slots[idx];
            if slot.name_off == u32::MAX {
                return None;
            }
            if slot.hash == hash && slot.name_len as usize == target.len() {
                let s = slot.name_off as usize;
                let slice = &strtab[s..s + target.len()];
                if slice == target {
                    let sym_name = unsafe { std::str::from_utf8_unchecked(slice) };
                    return Some((sym_name, slot.shndx, slot.strong));
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    fn sec_global_syms(&self, sec: usize) -> &[u32] {
        let (offsets, data) = match &self.storage {
            UnitParsed::Cached { meta, .. } => (&meta.sec_syms.0, &meta.sec_syms.1),
            UnitParsed::Owned(parsed) => {
                let pair = self.sec_syms.get_or_init(|| build_sec_global_syms(parsed));
                (&pair.0, &pair.1)
            }
        };
        let start = offsets[sec] as usize;
        let end = offsets[sec + 1] as usize;
        &data[start..end]
    }

    #[inline]
    fn eh_extra_for(&self, sec: usize) -> &[u32] {
        let (offsets, syms) = match &self.storage {
            UnitParsed::Cached { meta, .. } => (&meta.eh_extra_offsets, &meta.eh_extra_syms),
            UnitParsed::Owned(_) => (&self.eh_extra_offsets, &self.eh_extra_syms),
        };
        if offsets.is_empty() {
            return &[];
        }
        let start = offsets[sec] as usize;
        let end = offsets[sec + 1] as usize;
        &syms[start..end]
    }

    fn section_bytes(&self, sec: usize) -> &'a [u8] {
        let section = &self.sections()[sec];
        if section.kind == SHT_NOBITS {
            return &[];
        }
        self.bytes.get(section.offset..section.offset + section.size).unwrap_or(&[])
    }

    fn symbol_section(&self, sym_idx: usize) -> Option<usize> {
        let shndx = match &self.storage {
            UnitParsed::Owned(p) => p.symbols.get(sym_idx)?.shndx,
            UnitParsed::Cached { meta, .. } => meta.symbols.get(sym_idx)?.shndx,
        };
        if shndx == SHN_UNDEF || shndx >= SHN_LORESERVE {
            return None;
        }
        Some(shndx as usize)
    }

    fn ensure_eh_indexed(&mut self) {
        if self.eh_indexed {
            return;
        }
        self.eh_indexed = true;
        let sec_count = self.sections().len();
        let mut pairs: Vec<(u32, u32)> = Vec::new();
        let mut eh_relas: Vec<(usize, u32)> = Vec::new();
        for sec in 0..sec_count {
            if !self.sections()[sec].is_eh_frame {
                continue;
            }
            if self.section_rela_count(sec) == 0 {
                continue;
            }
            eh_relas.clear();
            let _: Result<(), ()> = self.for_each_section_rela(sec, |rela| {
                eh_relas.push((rela.offset, rela.sym_idx as u32));
                Ok(())
            });
            if eh_relas.is_empty() {
                continue;
            }
            if eh_relas.len() > 1 && !eh_relas.is_sorted_by_key(|&(off, _)| off) {
                eh_relas.sort_unstable_by_key(|&(off, _)| off);
            }
            let data = self.section_bytes(sec);
            let mut cie_spans: Vec<(usize, usize, usize)> = Vec::new();
            let mut rela_cursor = 0usize;
            let mut at = 0usize;
            while at + 8 <= data.len() {
                let len = u32::from_le_bytes(data[at..at + 4].try_into().expect("eh length"));
                if len == 0 || len == EH_LENGTH_64 {
                    break;
                }
                let start = at;
                let end = (at + 4 + len as usize).min(data.len());
                let is_cie = u32::from_le_bytes(data[at + 4..at + 8].try_into().expect("eh id")) == EH_CIE_ID;
                at += 4 + len as usize;
                while rela_cursor < eh_relas.len() && eh_relas[rela_cursor].0 < start {
                    rela_cursor += 1;
                }
                let r_start = rela_cursor;
                while rela_cursor < eh_relas.len() && eh_relas[rela_cursor].0 < end {
                    rela_cursor += 1;
                }
                let r_end = rela_cursor;
                if r_start == r_end {
                    continue;
                }
                if is_cie {
                    cie_spans.push((start, r_start, r_end));
                } else {
                    let Some(owner_pos) = (r_start..r_end).find(|&pos| eh_relas[pos].0 == start + EH_PC_BEGIN_OFFSET) else {
                        continue;
                    };
                    let Some(owner) = self.symbol_section(eh_relas[owner_pos].1 as usize) else {
                        continue;
                    };
                    let pointer = u32::from_le_bytes(data[start + 4..start + 8].try_into().expect("cie pointer")) as usize;
                    let cie_start = (start + 4).wrapping_sub(pointer);
                    for (offset_in_slice, &(_, sym_idx)) in eh_relas[r_start..r_end].iter().enumerate() {
                        if r_start + offset_in_slice != owner_pos {
                            pairs.push((owner as u32, sym_idx));
                        }
                    }
                    for &(cs, cr_start, cr_end) in &cie_spans {
                        if cs == cie_start {
                            for &(_, sym_idx) in &eh_relas[cr_start..cr_end] {
                                pairs.push((owner as u32, sym_idx));
                            }
                            break;
                        }
                    }
                }
            }
        }
        if pairs.is_empty() {
            return;
        }
        let mut counts = vec![0u32; sec_count];
        for &(owner, _) in &pairs {
            counts[owner as usize] += 1;
        }
        let mut offsets = Vec::with_capacity(sec_count + 1);
        let mut sum = 0u32;
        for &c in &counts {
            offsets.push(sum);
            sum += c;
        }
        offsets.push(sum);
        let mut syms = vec![0u32; pairs.len()];
        let mut write_pos = offsets[..sec_count].to_vec();
        for &(owner, sym) in &pairs {
            let p = &mut write_pos[owner as usize];
            syms[*p as usize] = sym;
            *p += 1;
        }
        self.eh_extra_offsets = offsets;
        self.eh_extra_syms = syms;
    }
}

#[derive(Clone, Copy)]
struct Def {
    node: Node,
    strong: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ElfSuiteStats {
    pub units: usize,
    pub members_pulled: usize,
    pub sections_keyed: usize,
}

struct SuiteBuildScratch {
    unit_sec_base: Vec<usize>,
    discard_gen: Vec<u32>,
    edge_gen: Vec<u32>,
    edge_span: Vec<(u32, u32)>,
    content_gen: Vec<u32>,
    content: Vec<Key>,
    own_gen: Vec<u32>,
    own: Vec<Key>,
    seen_stamp: Vec<u32>,
    seen_gen: u32,
    build_gen: u32,
    scratch_bytes: Vec<u8>,
    scratch_keys: Vec<Key>,
    scratch_queue: Vec<Node>,
    scratch_relas: Vec<ParsedRela>,
    pulled: Vec<Vec<Option<usize>>>,
}

impl SuiteBuildScratch {
    fn new() -> Self {
        Self {
            unit_sec_base: Vec::new(),
            discard_gen: Vec::new(),
            edge_gen: Vec::new(),
            edge_span: Vec::new(),
            content_gen: Vec::new(),
            content: Vec::new(),
            own_gen: Vec::new(),
            own: Vec::new(),
            seen_stamp: Vec::new(),
            seen_gen: 0,
            build_gen: 0,
            scratch_bytes: Vec::new(),
            scratch_keys: Vec::with_capacity(128),
            scratch_queue: Vec::with_capacity(128),
            scratch_relas: Vec::with_capacity(64),
            pulled: Vec::new(),
        }
    }

    fn begin(&mut self) -> u32 {
        self.unit_sec_base.clear();
        for v in &mut self.pulled {
            v.clear();
        }
        self.build_gen = self.build_gen.wrapping_add(1);
        if self.build_gen == 0 {
            self.discard_gen.fill(0);
            self.edge_gen.fill(0);
            self.content_gen.fill(0);
            self.own_gen.fill(0);
            self.build_gen = 1;
        }
        self.build_gen
    }

    fn reserve_unit(&mut self, base: usize, sec_count: usize) {
        let need = base + sec_count;
        self.unit_sec_base.push(base);
        if self.seen_stamp.len() < need {
            let zero_key = Key([0, 0]);
            self.seen_stamp.resize(need, 0);
            self.discard_gen.resize(need, 0);
            self.edge_gen.resize(need, 0);
            self.edge_span.resize(need, (0, 0));
            self.content_gen.resize(need, 0);
            self.content.resize(need, zero_key);
            self.own_gen.resize(need, 0);
            self.own.resize(need, zero_key);
        }
    }
}

thread_local! {
    static SUITE_BUILD_SCRATCH: RefCell<Option<SuiteBuildScratch>> = const { RefCell::new(None) };
}

struct SuiteScratchGuard(Option<SuiteBuildScratch>);

impl SuiteScratchGuard {
    fn take() -> Self {
        let s = SUITE_BUILD_SCRATCH
            .try_with(|cell| cell.borrow_mut().take())
            .ok()
            .flatten()
            .unwrap_or_else(SuiteBuildScratch::new);
        Self(Some(s))
    }

    fn get_mut(&mut self) -> &mut SuiteBuildScratch {
        self.0.as_mut().expect("suite scratch")
    }
}

impl Drop for SuiteScratchGuard {
    fn drop(&mut self) {
        if let Some(s) = self.0.take() {
            let _ = SUITE_BUILD_SCRATCH.try_with(|cell| {
                *cell.borrow_mut() = Some(s);
            });
        }
    }
}

struct SuiteBuilder<'a, 's, 'i> {
    units: Vec<Unit<'a>>,
    unit_labels: Vec<String>,
    archives: Vec<Archive<'a>>,
    archive_raw: Vec<&'a [u8]>,
    archive_labels: Vec<String>,
    dep_index: Option<&'i PersistentDepIndex>,
    pulled_by_index: BTreeSet<(usize, u32)>,
    shared_libs: Vec<PathBuf>,
    pulled_archive_units: Vec<usize>,
    pulled_count: usize,
    defs: StrMap<'a, Def>,
    comdat_seen: StrSet<'a>,
    init_nodes: Vec<Node>,
    total_secs: usize,
    build_gen: u32,
    edge_pool: Vec<Edge<'a>>,
    own_count: usize,
    scratch_leaves: Vec<&'a str>,
    scratch_targets: Vec<(&'a str, Option<usize>, bool)>,
    tests: Vec<TestCase>,
    test_symbols: Vec<String>,
    test_abis: Vec<TestCallAbi>,
    reached_nodes: Vec<Node>,
    reached_spans: Vec<(u32, u32)>,
    scratch: &'s mut SuiteBuildScratch,
}

pub struct ElfTestSuite<'a> {
    units: Vec<Unit<'a>>,
    unit_labels: Vec<String>,
    shared_libs: Vec<PathBuf>,
    pulled_count: usize,
    own_count: usize,
    tests: Vec<TestCase>,
    test_symbols: Vec<String>,
    test_abis: Vec<TestCallAbi>,
    reached_nodes: Vec<Node>,
    reached_spans: Vec<(u32, u32)>,
    reached_symbols: OnceCell<Vec<Vec<String>>>,
    reached_inputs: OnceCell<Vec<Vec<String>>>,
}

fn extract_rust_crate_prefix(sym: &str) -> Option<&str> {
    if let Some(rest) = sym.strip_prefix("_ZN") {
        let bytes = rest.as_bytes();
        let mut len = 0usize;
        let mut digits = 0usize;
        while digits < bytes.len() && bytes[digits].is_ascii_digit() {
            len = len.saturating_mul(10).saturating_add((bytes[digits] - b'0') as usize);
            digits += 1;
        }
        if digits > 0 && len > 0 && digits + len <= bytes.len() {
            return std::str::from_utf8(&bytes[digits..digits + len]).ok();
        }
    }
    if let Some(rest) = sym.strip_prefix("_R") {
        let bytes = rest.as_bytes();
        let mut pos = 0usize;
        while pos < bytes.len() {
            if bytes[pos] == b'C' {
                pos += 1;
                if pos < bytes.len() && bytes[pos] == b's' {
                    pos += 1;
                    while pos < bytes.len() && bytes[pos] != b'_' {
                        pos += 1;
                    }
                    if pos < bytes.len() {
                        pos += 1;
                    }
                }
                let mut len = 0usize;
                let mut digits = 0usize;
                while pos + digits < bytes.len() && bytes[pos + digits].is_ascii_digit() {
                    len = len.saturating_mul(10).saturating_add((bytes[pos + digits] - b'0') as usize);
                    digits += 1;
                }
                if digits > 0 && len > 0 && pos + digits + len <= bytes.len() {
                    return std::str::from_utf8(&bytes[pos + digits..pos + digits + len]).ok();
                }
            }
            pos += 1;
        }
    }
    None
}

fn disambiguate_rustc_test_names(tests: &mut [DiscoveredRustcTest], unit_labels: &[String]) {
    let mut i = 0usize;
    while i < tests.len() {
        let mut j = i + 1;
        while j < tests.len() && tests[j].name == tests[i].name {
            j += 1;
        }
        if j - i > 1 {
            for item in &mut tests[i..j] {
                let prefix = extract_rust_crate_prefix(&item.sym_name)
                    .filter(|s| !s.is_empty())
                    .map(str::to_string)
                    .or_else(|| {
                        unit_labels
                            .get(item.node.0 as usize)
                            .and_then(|l| Path::new(l).file_stem().and_then(|s| s.to_str()))
                            .map(str::to_string)
                    })
                    .unwrap_or_else(|| format!("unit{}", item.node.0));
                item.name = format!("{prefix}::{}", item.name);
            }
        }
        i = j;
    }
}

fn demangle_rust_leaf(sym: &str) -> String {
    if let Some(rest) = sym.strip_prefix("_ZN") {
        let mut bytes = rest.as_bytes();
        let mut parts: Vec<&str> = Vec::new();
        while !bytes.is_empty() && bytes[0] != b'E' {
            let mut len = 0usize;
            let mut digits = 0usize;
            while digits < bytes.len() && bytes[digits].is_ascii_digit() {
                len = len.saturating_mul(10).saturating_add((bytes[digits] - b'0') as usize);
                digits += 1;
            }
            if digits == 0 || digits + len > bytes.len() {
                break;
            }
            if let Ok(seg) = std::str::from_utf8(&bytes[digits..digits + len]) {
                parts.push(seg);
            }
            bytes = &bytes[digits + len..];
        }
        if parts.last().is_some_and(|s| s.len() == 17 && s.starts_with('h')) {
            parts.pop();
        }
        if parts.len() > 1 {
            return parts[1..].join("::");
        }
        if let Some(last) = parts.last() {
            return (*last).to_string();
        }
    }
    if let Some(rest) = sym.strip_prefix("_R") {
        let bytes = rest.as_bytes();
        let mut pos = 0usize;
        let mut idents: Vec<&str> = Vec::new();
        while pos < bytes.len() {
            if bytes[pos].is_ascii_digit() {
                let start_digits = pos;
                let mut len = 0usize;
                while pos < bytes.len() && bytes[pos].is_ascii_digit() {
                    len = len.saturating_mul(10).saturating_add((bytes[pos] - b'0') as usize);
                    pos += 1;
                }
                if pos < bytes.len() && bytes[pos] == b'_' {
                    pos += 1;
                }
                if len > 0
                    && pos + len <= bytes.len()
                    && let Ok(seg) = std::str::from_utf8(&bytes[pos..pos + len])
                    && seg.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    idents.push(seg);
                    pos += len;
                    continue;
                }
                pos = start_digits + 1;
            } else {
                pos += 1;
            }
        }
        if let Some(last) = idents.last() {
            return (*last).to_string();
        }
    }
    sym.to_string()
}

struct DiscoveredRustcTest {
    name: String,
    sym_name: String,
    node: Node,
    should_panic: bool,
    expected_panic: Option<String>,
    ignored: bool,
    ignore_message: Option<String>,
    abi: TestCallAbi,
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let slice = bytes.get(off..off + 8)?;
    Some(u64::from_le_bytes(slice.try_into().ok()?))
}

fn resolve_rela_node(units: &[Unit<'_>], defs: &StrMap<'_, Def>, src_u: usize, rela: &ParsedRela) -> Option<(Node, i64)> {
    let unit = &units[src_u];
    let sym = unit.sym_at(rela.sym_idx)?;
    if !sym.name.is_empty()
        && (sym.bind != STB_LOCAL || sym.kind == STT_FUNC)
        && let Some(def) = defs.get(sym.name)
    {
        return Some((def.node, rela.addend));
    }
    if let Some(local_sec) = unit.symbol_section(rela.sym_idx) {
        return Some(((src_u as u32, local_sec as u32), sym.value as i64 + rela.addend));
    }
    if !sym.name.is_empty()
        && let Some(def) = defs.get(sym.name)
    {
        return Some((def.node, rela.addend));
    }
    None
}

fn read_rodata_str(
    units: &[Unit<'_>],
    defs: &StrMap<'_, Def>,
    src_u: usize,
    desc_sec: usize,
    ptr_off: usize,
    len_off: usize,
) -> Option<String> {
    let desc_bytes = units[src_u].section_bytes(desc_sec);
    let len = read_u64_le(desc_bytes, len_off)? as usize;
    if len == 0 || len > 4096 {
        return None;
    }
    let mut target: Option<(Node, i64)> = None;
    let _: Result<(), ()> = units[src_u].for_each_section_rela(desc_sec, |rela| {
        if target.is_none() && rela.offset == ptr_off {
            target = resolve_rela_node(units, defs, src_u, &rela);
        }
        Ok(())
    });
    let ((tu, ts), off) = target?;
    let start = usize::try_from(off).ok()?;
    let sec_bytes = units[tu as usize].section_bytes(ts as usize);
    let slice = sec_bytes.get(start..start.checked_add(len)?)?;
    std::str::from_utf8(slice).ok().map(str::to_string)
}

fn decode_test_desc_and_fn(
    units: &[Unit<'_>],
    defs: &StrMap<'_, Def>,
    sec_func_syms: &[Vec<Option<&str>>],
    desc_node: Node,
) -> Option<DiscoveredRustcTest> {
    let u = desc_node.0 as usize;
    let s = desc_node.1 as usize;
    let unit = &units[u];
    let desc_bytes = unit.section_bytes(s);
    let mut text_reloc_at_88: Option<Node> = None;
    let mut any_text_reloc: Option<Node> = None;
    let _: Result<(), ()> = unit.for_each_section_rela(s, |rela| {
        if let Some((target, _)) = resolve_rela_node(units, defs, u, &rela) {
            let tname = units[target.0 as usize].section_name(target.1 as usize);
            if tname.starts_with(".text.") {
                if rela.offset == 0x88 {
                    text_reloc_at_88 = Some(target);
                }
                if any_text_reloc.is_none() {
                    any_text_reloc = Some(target);
                }
            }
        }
        Ok(())
    });
    let fn_node = text_reloc_at_88.or(any_text_reloc)?;
    let fn_sym = sec_func_syms[fn_node.0 as usize][fn_node.1 as usize]?;

    let mut name: Option<String> = None;
    let mut should_panic = false;
    let mut expected_panic: Option<String> = None;
    let mut ignored = false;
    let mut ignore_message: Option<String> = None;

    if desc_bytes.len() >= 0x90 {
        let name_tag = read_u64_le(desc_bytes, 0x18).unwrap_or(0);
        if (name_tag == 0x8000_0000_0000_0000 || name_tag == 0)
            && let Some(decoded) = read_rodata_str(units, defs, u, s, 0x20, 0x28)
            && !decoded.is_empty()
            && decoded.bytes().all(|b| b.is_ascii_graphic())
        {
            name = Some(decoded);
        }
        match read_u64_le(desc_bytes, 0x00) {
            Some(1) => {
                should_panic = true;
            }
            Some(2) => {
                should_panic = true;
                expected_panic = read_rodata_str(units, defs, u, s, 0x08, 0x10);
            }
            _ => {}
        }
        if desc_bytes[0x78] == 1 {
            ignored = true;
            ignore_message = read_rodata_str(units, defs, u, s, 0x48, 0x50);
        }
    }

    let abi = if fn_sym.contains("call_once") {
        TestCallAbi::RustTestFn
    } else {
        TestCallAbi::Void
    };
    let display = name.unwrap_or_else(|| demangle_rust_leaf(fn_sym));
    if !should_panic && abi == TestCallAbi::Void && expects_panic(&display) {
        should_panic = true;
    }

    Some(DiscoveredRustcTest {
        name: display,
        sym_name: fn_sym.to_string(),
        node: fn_node,
        should_panic,
        expected_panic,
        ignored,
        ignore_message,
        abi,
    })
}

fn discover_rustc_tests_all(units: &[Unit<'_>], object_count: usize, defs: &StrMap<'_, Def>) -> Vec<DiscoveredRustcTest> {
    let mut main_nodes: Vec<Node> = Vec::new();
    for (unit_idx, unit) in units.iter().enumerate().take(object_count) {
        let mut has_test_main_sym = false;
        for idx in unit.first_global()..unit.sym_count() {
            if let Some(sym) = unit.sym_at(idx)
                && (sym.name.contains("test_main_env_args") || sym.name.contains("test_main_static"))
            {
                has_test_main_sym = true;
                break;
            }
        }
        if !has_test_main_sym {
            continue;
        }
        for &rela_sec_idx in unit.rela_secs() {
            let target_sec = unit.sections()[rela_sec_idx as usize].info as usize;
            let mut is_test_main = false;
            let _: Result<(), ()> = unit.for_each_rela_in_sec(rela_sec_idx as usize, |rela| {
                if !is_test_main
                    && unit
                        .sym_at(rela.sym_idx)
                        .is_some_and(|sym| sym.name.contains("test_main_env_args") || sym.name.contains("test_main_static"))
                {
                    is_test_main = true;
                }
                Ok(())
            });
            if is_test_main {
                main_nodes.push((unit_idx as u32, target_sec as u32));
            }
        }
    }
    if main_nodes.is_empty() {
        return Vec::new();
    }
    let mut sec_func_syms: Vec<Vec<Option<&str>>> = Vec::with_capacity(object_count);
    for unit in units.iter().take(object_count) {
        let mut table: Vec<Option<&str>> = vec![None; unit.sections().len()];
        for idx in 0..unit.sym_count() {
            let Some(sym) = unit.sym_at(idx) else { continue };
            if sym.kind == STT_FUNC
                && sym.shndx != SHN_UNDEF
                && sym.shndx < SHN_LORESERVE
                && sym.name_off != 0
                && sym.value == 0
                && table[sym.shndx as usize].is_none()
            {
                let name = unit.sym_name_of(&sym);
                if !name.is_empty() {
                    table[sym.shndx as usize] = Some(name);
                }
            }
        }
        sec_func_syms.push(table);
    }

    let mut visited_data: BTreeSet<Node> = BTreeSet::new();
    let mut queue: VecDeque<(Node, u8)> = VecDeque::new();
    for (u, s) in main_nodes {
        let _: Result<(), ()> = units[u as usize].for_each_section_rela(s as usize, |rela| {
            if let Some((target, _)) = resolve_rela_node(units, defs, u as usize, &rela)
                && (target.0 as usize) < object_count
            {
                let name = units[target.0 as usize].section_name(target.1 as usize);
                if (name.starts_with(".data.rel.ro") || name.starts_with(".rodata")) && visited_data.insert(target) {
                    queue.push_back((target, 0));
                }
            }
            Ok(())
        });
    }

    let mut found = Vec::new();
    while let Some((node, depth)) = queue.pop_front() {
        if let Some(test) = decode_test_desc_and_fn(units, defs, &sec_func_syms, node) {
            found.push(test);
            continue;
        }
        if depth >= 2 {
            continue;
        }
        let u = node.0 as usize;
        let s = node.1 as usize;
        let _: Result<(), ()> = units[u].for_each_section_rela(s, |rela| {
            if let Some((target, _)) = resolve_rela_node(units, defs, u, &rela)
                && (target.0 as usize) < object_count
            {
                let name = units[target.0 as usize].section_name(target.1 as usize);
                if (name.starts_with(".data.rel.ro") || name.starts_with(".rodata")) && visited_data.insert(target) {
                    queue.push_back((target, depth + 1));
                }
            }
            Ok(())
        });
    }
    found
}

impl<'a> ElfTestSuite<'a> {
    pub fn build(objects: &[&'a [u8]], archives: &[&'a [u8]]) -> Result<ElfTestSuite<'a>, JitError> {
        let labeled_objects: Vec<(&str, &'a [u8])> = objects.iter().map(|&b| ("", b)).collect();
        let labeled_archives: Vec<(&str, &'a [u8])> = archives.iter().map(|&b| ("", b)).collect();
        Self::build_with_options(&labeled_objects, &labeled_archives, &[])
    }

    pub fn build_with_options(
        objects: &[(&str, &'a [u8])],
        archives: &[(&str, &'a [u8])],
        shared_libs: &[PathBuf],
    ) -> Result<ElfTestSuite<'a>, JitError> {
        Self::build_with_dep_index(objects, archives, None, shared_libs)
    }

    pub fn build_with_dep_index(
        objects: &[(&str, &'a [u8])],
        archives: &[(&str, &'a [u8])],
        dep_index: Option<&PersistentDepIndex>,
        shared_libs: &[PathBuf],
    ) -> Result<ElfTestSuite<'a>, JitError> {
        let mut scratch_guard = SuiteScratchGuard::take();
        let scratch = scratch_guard.get_mut();
        let build_gen = scratch.begin();
        let mut builder = SuiteBuilder {
            units: Vec::with_capacity(objects.len()),
            unit_labels: Vec::with_capacity(objects.len()),
            archives: Vec::with_capacity(if dep_index.is_some() { 0 } else { archives.len() }),
            archive_raw: archives.iter().map(|&(_, b)| b).collect(),
            archive_labels: archives.iter().map(|&(l, _)| l.to_string()).collect(),
            dep_index,
            pulled_by_index: BTreeSet::new(),
            shared_libs: shared_libs.to_vec(),
            pulled_archive_units: Vec::new(),
            pulled_count: 0,
            defs: if objects.len() > 1 {
                StrMap::with_capacity(256)
            } else {
                StrMap::new()
            },
            comdat_seen: StrSet::new(),
            init_nodes: Vec::new(),
            total_secs: 0,
            build_gen,
            edge_pool: Vec::with_capacity(256),
            own_count: 0,
            scratch_leaves: Vec::with_capacity(64),
            scratch_targets: Vec::with_capacity(64),
            tests: Vec::new(),
            test_symbols: Vec::new(),
            test_abis: Vec::new(),
            reached_nodes: Vec::with_capacity(1024),
            reached_spans: Vec::with_capacity(64),
            scratch,
        };
        if objects.len() == 1 {
            let (label, bytes) = objects[0];
            let unit = Unit::new(bytes)?;
            if unit.has_lazy_index() {
                let unit_idx = builder.push_unit_storage(unit, label.to_string());
                builder.register_unit_comdat_only(unit_idx);
                builder.pulled_archive_units.push(unit_idx);
            } else {
                builder.push_unit(unit, label.to_string());
            }
        } else {
            for &(label, bytes) in objects {
                builder.push_unit(Unit::new(bytes)?, label.to_string());
            }
        }
        if dep_index.is_none() {
            for &(_, bytes) in archives {
                let mut parsed = archive::parse_archive_indexed(bytes)?;
                if !parsed.indexed {
                    let mut syms: Vec<(&'a [u8], usize)> = Vec::new();
                    for (member_idx, member) in parsed.members.iter().enumerate() {
                        if !member.bytes.starts_with(&ELF_MAGIC) {
                            continue;
                        }
                        let object = parse_elf(member.bytes)?;
                        for sym in &object.symbols {
                            if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && sym.shndx != SHN_UNDEF && !sym.name.is_empty() {
                                syms.push((sym.name.as_bytes(), member_idx));
                            }
                        }
                    }
                    for (key, member_idx) in syms {
                        parsed.insert_symbol(key, member_idx);
                    }
                    parsed.indexed = true;
                }
                let arch_i = builder.archives.len();
                if builder.scratch.pulled.len() <= arch_i {
                    builder.scratch.pulled.resize_with(arch_i + 1, Vec::new);
                }
                builder.scratch.pulled[arch_i].resize(parsed.members.len(), None);
                builder.archives.push(parsed);
            }
        }
        let mut init_roots: Vec<Node> = Vec::new();
        for (unit_idx, unit) in builder.units.iter().enumerate().take(objects.len()) {
            let base = builder.scratch.unit_sec_base[unit_idx];
            for (sec_idx, sec) in unit.sections().iter().enumerate() {
                if builder.scratch.discard_gen[base + sec_idx] != build_gen && (sec.is_init_array || sec.is_fini_array) && sec.size > 0 {
                    init_roots.push((unit_idx as u32, sec_idx as u32));
                }
            }
        }
        builder.init_nodes = init_roots;

        let mut rustc_tests: Vec<DiscoveredRustcTest> = discover_rustc_tests_all(&builder.units, objects.len(), &builder.defs)
            .into_iter()
            .filter(|t| {
                let base = builder.scratch.unit_sec_base[t.node.0 as usize];
                builder.scratch.discard_gen[base + t.node.1 as usize] != build_gen
            })
            .collect();

        if !rustc_tests.is_empty() {
            rustc_tests.sort_by(|a, b| a.name.cmp(&b.name).then_with(|| a.sym_name.cmp(&b.sym_name)));
            rustc_tests.dedup_by(|a, b| a.name == b.name && a.sym_name == b.sym_name);
            disambiguate_rustc_test_names(&mut rustc_tests, &builder.unit_labels);
            rustc_tests.sort_by(|a, b| a.name.cmp(&b.name).then_with(|| a.sym_name.cmp(&b.sym_name)));
            builder.tests.reserve(rustc_tests.len());
            builder.test_symbols.reserve(rustc_tests.len());
            builder.test_abis.reserve(rustc_tests.len());
            builder.reached_spans.reserve(rustc_tests.len());
            for t in rustc_tests {
                let (reach, span) = builder.reach(&t.name, t.node)?;
                builder.tests.push(TestCase {
                    name: t.name,
                    should_panic: t.should_panic,
                    expected_panic: t.expected_panic,
                    ignored: t.ignored,
                    ignore_message: t.ignore_message,
                    reach,
                    reached: span.1 as usize,
                });
                builder.test_symbols.push(t.sym_name);
                builder.test_abis.push(t.abi);
                builder.reached_spans.push(span);
            }
        } else {
            let mut borrowed_roots: Vec<(&'a str, Node)> = Vec::new();
            for (unit_idx, unit) in builder.units.iter().enumerate().take(objects.len()) {
                let base = builder.scratch.unit_sec_base[unit_idx];
                for idx in unit.first_global()..unit.sym_count() {
                    let Some(sym) = unit.sym_at(idx) else { continue };
                    if sym.bind == STB_GLOBAL
                        && sym.kind == STT_FUNC
                        && is_test_name(sym.name)
                        && sym.shndx != SHN_UNDEF
                        && sym.shndx < SHN_LORESERVE
                        && builder.scratch.discard_gen[base + sym.shndx as usize] != build_gen
                    {
                        borrowed_roots.push((sym.name, (unit_idx as u32, sym.shndx)));
                    }
                }
            }
            borrowed_roots.sort_unstable();
            borrowed_roots.dedup_by(|a, b| a.0 == b.0);
            builder.tests.reserve(borrowed_roots.len());
            builder.test_symbols.reserve(borrowed_roots.len());
            builder.test_abis.reserve(borrowed_roots.len());
            builder.reached_spans.reserve(borrowed_roots.len());
            for (sym_name, root) in borrowed_roots {
                let (reach, span) = builder.reach(sym_name, root)?;
                let name = sym_name.to_string();
                builder.test_symbols.push(name.clone());
                builder.test_abis.push(TestCallAbi::Void);
                builder.tests.push(TestCase {
                    should_panic: expects_panic(&name),
                    expected_panic: None,
                    ignored: false,
                    ignore_message: None,
                    name,
                    reach,
                    reached: span.1 as usize,
                });
                builder.reached_spans.push(span);
            }
        }
        Ok(ElfTestSuite {
            units: builder.units,
            unit_labels: builder.unit_labels,
            shared_libs: builder.shared_libs,
            pulled_count: builder.pulled_count,
            own_count: builder.own_count,
            tests: builder.tests,
            test_symbols: builder.test_symbols,
            test_abis: builder.test_abis,
            reached_nodes: builder.reached_nodes,
            reached_spans: builder.reached_spans,
            reached_symbols: OnceCell::new(),
            reached_inputs: OnceCell::new(),
        })
    }

    #[inline]
    fn reached_slice(&self, idx: usize) -> &[Node] {
        let (start, len) = self.reached_spans[idx];
        &self.reached_nodes[start as usize..(start + len) as usize]
    }

    pub fn tests(&self) -> &[TestCase] {
        &self.tests
    }

    pub fn symbol_name(&self, idx: usize) -> &str {
        &self.test_symbols[idx]
    }

    pub fn reached_symbols_for(&self, idx: usize) -> Vec<String> {
        if let Some(all) = self.reached_symbols.get() {
            return all[idx].clone();
        }
        let mut scratch: Vec<&str> = Vec::new();
        for &(u, sec) in self.reached_slice(idx) {
            let unit = &self.units[u as usize];
            for &sym_idx in unit.sec_global_syms(sec as usize) {
                if let Some(sym) = unit.sym_at(sym_idx as usize) {
                    scratch.push(sym.name);
                }
            }
        }
        scratch.sort_unstable();
        scratch.dedup();
        scratch.iter().map(|s| (*s).to_string()).collect()
    }

    pub fn reached_inputs_for(&self, idx: usize) -> Vec<String> {
        if let Some(all) = self.reached_inputs.get() {
            return all[idx].clone();
        }
        let mut unit_seen = DenseBitSet::new_empty(self.units.len());
        let mut scratch: Vec<&str> = Vec::new();
        for &(u, _) in self.reached_slice(idx) {
            let u = u as usize;
            if unit_seen.insert(u)
                && let Some(label) = self.unit_labels.get(u)
                && !label.is_empty()
            {
                scratch.push(label.as_str());
            }
        }
        scratch.sort_unstable();
        scratch.dedup();
        scratch.iter().map(|s| (*s).to_string()).collect()
    }

    pub fn reached_symbols(&self, idx: usize) -> &[String] {
        let all = self.reached_symbols.get_or_init(|| {
            let mut out = Vec::with_capacity(self.reached_spans.len());
            let mut scratch: Vec<&str> = Vec::new();
            for i in 0..self.reached_spans.len() {
                scratch.clear();
                for &(u, sec) in self.reached_slice(i) {
                    let unit = &self.units[u as usize];
                    for &sym_idx in unit.sec_global_syms(sec as usize) {
                        if let Some(sym) = unit.sym_at(sym_idx as usize) {
                            scratch.push(sym.name);
                        }
                    }
                }
                scratch.sort_unstable();
                scratch.dedup();
                out.push(scratch.iter().map(|s| (*s).to_string()).collect());
            }
            out
        });
        &all[idx]
    }

    pub fn reached_inputs(&self, idx: usize) -> &[String] {
        let all = self.reached_inputs.get_or_init(|| {
            let mut out = Vec::with_capacity(self.reached_spans.len());
            let mut unit_seen = vec![0u32; self.units.len()];
            let mut stamp = 0u32;
            let mut scratch: Vec<&str> = Vec::new();
            for i in 0..self.reached_spans.len() {
                stamp += 1;
                scratch.clear();
                for &(u, _) in self.reached_slice(i) {
                    let u = u as usize;
                    if unit_seen[u] != stamp {
                        unit_seen[u] = stamp;
                        if let Some(label) = self.unit_labels.get(u)
                            && !label.is_empty()
                        {
                            scratch.push(label.as_str());
                        }
                    }
                }
                scratch.sort_unstable();
                scratch.dedup();
                out.push(scratch.iter().map(|s| (*s).to_string()).collect());
            }
            out
        });
        &all[idx]
    }

    pub fn tests_reaching_symbols(&self, changed: &BTreeSet<String>) -> Vec<usize> {
        let mut out = Vec::new();
        for idx in 0..self.reached_spans.len() {
            let mut hit = false;
            'nodes: for &(u, sec) in self.reached_slice(idx) {
                let unit = &self.units[u as usize];
                for &sym_idx in unit.sec_global_syms(sec as usize) {
                    if unit.sym_at(sym_idx as usize).is_some_and(|sym| changed.contains(sym.name)) {
                        hit = true;
                        break 'nodes;
                    }
                }
            }
            if hit {
                out.push(idx);
            }
        }
        out
    }

    pub fn stats(&self) -> ElfSuiteStats {
        ElfSuiteStats {
            units: self.units.len(),
            members_pulled: self.pulled_count,
            sections_keyed: self.own_count,
        }
    }
}

impl<'a, 's, 'i> SuiteBuilder<'a, 's, 'i> {
    fn push_unit_storage(&mut self, unit: Unit<'a>, label: String) -> usize {
        let sec_count = unit.sections().len();
        let base = self.total_secs;
        self.total_secs += sec_count;
        self.scratch.reserve_unit(base, sec_count);
        self.units.push(unit);
        self.unit_labels.push(label);
        self.units.len() - 1
    }

    fn push_unit(&mut self, unit: Unit<'a>, label: String) -> usize {
        let unit_idx = self.push_unit_storage(unit, label);
        self.register_unit_comdat_and_defs(unit_idx);
        unit_idx
    }

    fn register_unit_comdat_only(&mut self, unit_idx: usize) {
        let base = self.scratch.unit_sec_base[unit_idx];
        let sec_count = self.units[unit_idx].sections().len();
        let build_gen = self.build_gen;
        let comdat_seen = &mut self.comdat_seen;
        let discard_gen = &mut self.scratch.discard_gen;
        self.units[unit_idx].for_each_comdat_group(|sig, members| {
            if !comdat_seen.insert(sig) {
                for &member in members {
                    if member < sec_count {
                        discard_gen[base + member] = build_gen;
                    }
                }
            }
        });
    }

    fn register_unit_comdat_and_defs(&mut self, unit_idx: usize) {
        self.register_unit_comdat_only(unit_idx);
        let base = self.scratch.unit_sec_base[unit_idx];
        let build_gen = self.build_gen;
        let unit = &self.units[unit_idx];
        let sec_count = unit.sections().len();
        for idx in unit.first_global()..unit.sym_count() {
            let Some(sym) = unit.sym_at(idx) else { continue };
            if !matches!(sym.bind, STB_GLOBAL | STB_WEAK) || sym.name.is_empty() {
                continue;
            }
            if sym.shndx == SHN_UNDEF || sym.shndx >= SHN_LORESERVE {
                continue;
            }
            let sidx = sym.shndx as usize;
            if sidx < sec_count && self.scratch.discard_gen[base + sidx] == build_gen {
                continue;
            }
            let strong = sym.bind == STB_GLOBAL;
            let def = Def {
                node: (unit_idx as u32, sym.shndx),
                strong,
            };
            match self.defs.get(sym.name) {
                Some(existing) if existing.strong || !strong => {}
                _ => {
                    self.defs.insert(sym.name, def);
                }
            }
        }
    }

    fn resolve(&mut self, name: &str) -> Result<Option<Node>, JitError> {
        if let Some(def) = self.defs.get(name) {
            return Ok(Some(def.node));
        }
        let build_gen = self.build_gen;
        for &unit_idx in &self.pulled_archive_units {
            let base = self.scratch.unit_sec_base[unit_idx];
            if let Some((sym_name, shndx, strong)) = self.units[unit_idx].find_global_def(name)
                && self.scratch.discard_gen[base + shndx as usize] != build_gen
            {
                let node = (unit_idx as u32, shndx);
                self.defs.insert(sym_name, Def { node, strong });
                return Ok(Some(node));
            }
        }
        if let Some(dep_idx) = self.dep_index {
            if let Some((archive_idx, member_off)) = dep_idx.lookup(name.as_bytes())
                && archive_idx < self.archive_raw.len()
                && self.pulled_by_index.insert((archive_idx, member_off))
                && let Some(bytes) = index_cache::extract_member(self.archive_raw[archive_idx], member_off)
            {
                let label = self.archive_labels[archive_idx].clone();
                let unit = Unit::new(bytes)?;
                let has_lazy = unit.has_lazy_index();
                let unit_idx = self.push_unit_storage(unit, label);
                self.pulled_count += 1;
                if has_lazy {
                    self.register_unit_comdat_only(unit_idx);
                    self.pulled_archive_units.push(unit_idx);
                    let base = self.scratch.unit_sec_base[unit_idx];
                    if let Some((sym_name, shndx, strong)) = self.units[unit_idx].find_global_def(name)
                        && self.scratch.discard_gen[base + shndx as usize] != build_gen
                    {
                        let node = (unit_idx as u32, shndx);
                        self.defs.insert(sym_name, Def { node, strong });
                        return Ok(Some(node));
                    }
                } else {
                    self.register_unit_comdat_and_defs(unit_idx);
                    if let Some(def) = self.defs.get(name) {
                        return Ok(Some(def.node));
                    }
                }
            }
            return Ok(None);
        }
        for archive_idx in 0..self.archives.len() {
            let Some(member_idx) = self.archives[archive_idx].lookup(name) else {
                continue;
            };
            if member_idx >= self.scratch.pulled[archive_idx].len() {
                self.scratch.pulled[archive_idx].resize(member_idx + 1, None);
            }
            if self.scratch.pulled[archive_idx][member_idx].is_some() {
                continue;
            }
            let bytes = self.archives[archive_idx].members[member_idx].bytes;
            if !bytes.starts_with(&ELF_MAGIC) {
                self.scratch.pulled[archive_idx][member_idx] = Some(usize::MAX);
                continue;
            }
            let label = self.archive_labels[archive_idx].clone();
            let unit = Unit::new(bytes)?;
            let has_lazy = unit.has_lazy_index();
            let unit_idx = self.push_unit_storage(unit, label);
            self.scratch.pulled[archive_idx][member_idx] = Some(unit_idx);
            self.pulled_count += 1;
            if has_lazy {
                self.register_unit_comdat_only(unit_idx);
                self.pulled_archive_units.push(unit_idx);
                let base = self.scratch.unit_sec_base[unit_idx];
                if let Some((sym_name, shndx, strong)) = self.units[unit_idx].find_global_def(name)
                    && self.scratch.discard_gen[base + shndx as usize] != build_gen
                {
                    let node = (unit_idx as u32, shndx);
                    self.defs.insert(sym_name, Def { node, strong });
                    return Ok(Some(node));
                }
            } else {
                self.register_unit_comdat_and_defs(unit_idx);
                if let Some(def) = self.defs.get(name) {
                    return Ok(Some(def.node));
                }
            }
        }
        Ok(None)
    }

    #[inline]
    fn flat_id(&self, node: Node) -> usize {
        self.scratch.unit_sec_base[node.0 as usize] + node.1 as usize
    }

    fn analyze_node(&mut self, node: Node) -> Result<Key, JitError> {
        let fid = self.flat_id(node);
        let has_own = self.scratch.own_gen[fid] == self.build_gen;
        let has_edges = self.scratch.edge_gen[fid] == self.build_gen;
        if has_own && has_edges {
            return Ok(self.scratch.own[fid]);
        }
        if has_own {
            self.ensure_node_edges(node)?;
            return Ok(self.scratch.own[fid]);
        }
        if has_edges {
            return Ok(self.own_key(node));
        }
        let u = node.0 as usize;
        let s = node.1 as usize;
        if self.is_merge(node) {
            let flags = self.units[u].sections()[s].flags;
            let mut buf = [0u8; 13];
            buf[..5].copy_from_slice(b"merge");
            buf[5..13].copy_from_slice(&flags.to_le_bytes());
            let key = digest(&buf);
            self.scratch.own[fid] = key;
            self.scratch.own_gen[fid] = self.build_gen;
            self.own_count += 1;
            self.ensure_node_edges(node)?;
            return Ok(key);
        }
        self.units[u].ensure_eh_indexed();
        let self_ck = self.content_key(node);
        let mut relas = std::mem::take(&mut self.scratch.scratch_relas);
        relas.clear();
        {
            let unit = &self.units[u];
            let _: Result<(), ()> = unit.for_each_section_rela(s, |rela| {
                relas.push(rela);
                Ok(())
            });
        }
        if relas.len() > 1 && !relas.is_sorted_by_key(|r| r.offset) {
            relas.sort_by_key(|r| r.offset);
        }
        let mut targets = std::mem::take(&mut self.scratch_targets);
        targets.clear();
        let mut hasher = StreamDigest::new();
        hasher.write(&self_ck.to_bytes());
        for rela in &relas {
            let (offset, r_type, addend, sym_idx) = (rela.offset, rela.r_type, rela.addend, rela.sym_idx);
            let mut rhdr = [0u8; 12];
            rhdr[0..8].copy_from_slice(&(offset as u64).to_le_bytes());
            rhdr[8..12].copy_from_slice(&r_type.to_le_bytes());
            hasher.write(&rhdr);
            let unit = &self.units[u];
            let Some(sym) = unit.sym_at(sym_idx) else { continue };
            let local = unit.symbol_section(sym_idx);
            let global = !sym.name.is_empty() && (sym.bind != STB_LOCAL || (sym.kind == STT_FUNC && self.defs.get(sym.name).is_some()));
            if sym.shndx == SHN_COMMON {
                targets.push((sym.name, None, false));
            } else if global {
                targets.push((sym.name, local, true));
            } else if let Some(local_sec) = local {
                targets.push(("", Some(local_sec), false));
            }
            if global {
                let mut tmp = [0u8; 9];
                tmp[0..8].copy_from_slice(&addend.to_le_bytes());
                tmp[8] = b'G';
                hasher.write(&tmp);
                hasher.write(sym.name.as_bytes());
                hasher.write(&[0]);
            } else if let Some(local) = local {
                let target = (node.0, local as u32);
                let bias = if PC_RELATIVE_RELOCS.contains(&r_type) {
                    PC_RELATIVE_BIAS
                } else {
                    0
                };
                let element_offset = (sym.value as i64).wrapping_add(addend).wrapping_add(bias);
                match self.is_merge(target).then(|| self.merge_element(target, element_offset)).flatten() {
                    Some(element) => {
                        let mut tmp = [0u8; 9];
                        tmp[0] = b'E';
                        tmp[1..9].copy_from_slice(&(element.len() as u64).to_le_bytes());
                        hasher.write(&tmp);
                        hasher.write(element);
                    }
                    None => {
                        let sym_val = sym.value;
                        let key = self.content_key(target);
                        let mut tmp = [0u8; 33];
                        tmp[0..8].copy_from_slice(&addend.to_le_bytes());
                        tmp[8] = b'L';
                        tmp[9..17].copy_from_slice(&sym_val.to_le_bytes());
                        tmp[17..33].copy_from_slice(&key.to_bytes());
                        hasher.write(&tmp);
                    }
                }
            } else {
                let mut tmp = [0u8; 17];
                tmp[0..8].copy_from_slice(&addend.to_le_bytes());
                tmp[8] = b'A';
                tmp[9..17].copy_from_slice(&sym.value.to_le_bytes());
                hasher.write(&tmp);
            }
        }
        let key = hasher.finish_key();
        self.scratch.scratch_relas = relas;
        let fid_mid = self.flat_id(node);
        self.scratch.own[fid_mid] = key;
        self.scratch.own_gen[fid_mid] = self.build_gen;
        self.own_count += 1;
        {
            let unit = &self.units[u];
            for &sym_idx in unit.eh_extra_for(s) {
                let sym_idx = sym_idx as usize;
                if let Some(sym) = unit.sym_at(sym_idx) {
                    let local_sec = unit.symbol_section(sym_idx);
                    let global =
                        !sym.name.is_empty() && (sym.bind != STB_LOCAL || (sym.kind == STT_FUNC && self.defs.get(sym.name).is_some()));
                    if sym.shndx == SHN_COMMON {
                        targets.push((sym.name, None, false));
                    } else if global {
                        targets.push((sym.name, local_sec, true));
                    } else if let Some(local) = local_sec {
                        targets.push(("", Some(local), false));
                    }
                }
            }
        }
        let start = self.edge_pool.len() as u32;
        for &(name, local, global) in &targets {
            if global {
                match self.resolve(name)? {
                    Some(target) => self.edge_pool.push(Edge::Node(target)),
                    None => match local {
                        Some(local) => self.edge_pool.push(Edge::Node((node.0, local as u32))),
                        None => self.edge_pool.push(Edge::Leaf(name)),
                    },
                }
            } else if let Some(local) = local {
                if self.units[u].sections().get(local).is_some_and(|sec| sec.group.is_some()) {
                    self.edge_pool.push(Edge::Node((node.0, local as u32)));
                }
            } else {
                self.edge_pool.push(Edge::Leaf(name));
            }
        }
        let len = self.edge_pool.len() as u32 - start;
        let fid_after = self.flat_id(node);
        self.scratch.edge_span[fid_after] = (start, len);
        self.scratch.edge_gen[fid_after] = self.build_gen;
        self.scratch_targets = targets;
        Ok(key)
    }

    fn ensure_node_edges(&mut self, node: Node) -> Result<(), JitError> {
        let fid = self.flat_id(node);
        if self.scratch.edge_gen[fid] == self.build_gen {
            return Ok(());
        }
        let unit_idx = node.0 as usize;
        let sec = node.1 as usize;
        self.units[unit_idx].ensure_eh_indexed();
        let mut targets = std::mem::take(&mut self.scratch_targets);
        targets.clear();
        {
            let unit = &self.units[unit_idx];
            let defs = &self.defs;
            let _: Result<(), ()> = unit.for_each_section_rela(sec, |rela| {
                if let Some(sym) = unit.sym_at(rela.sym_idx) {
                    let local_sec = unit.symbol_section(rela.sym_idx);
                    let global = !sym.name.is_empty() && (sym.bind != STB_LOCAL || (sym.kind == STT_FUNC && defs.get(sym.name).is_some()));
                    if sym.shndx == SHN_COMMON {
                        targets.push((sym.name, None, false));
                    } else if global {
                        targets.push((sym.name, local_sec, true));
                    } else if let Some(local) = local_sec {
                        targets.push(("", Some(local), false));
                    }
                }
                Ok(())
            });
            for &sym_idx in unit.eh_extra_for(sec) {
                let sym_idx = sym_idx as usize;
                if let Some(sym) = unit.sym_at(sym_idx) {
                    let local_sec = unit.symbol_section(sym_idx);
                    let global = !sym.name.is_empty() && (sym.bind != STB_LOCAL || (sym.kind == STT_FUNC && defs.get(sym.name).is_some()));
                    if sym.shndx == SHN_COMMON {
                        targets.push((sym.name, None, false));
                    } else if global {
                        targets.push((sym.name, local_sec, true));
                    } else if let Some(local) = local_sec {
                        targets.push(("", Some(local), false));
                    }
                }
            }
        }
        let start = self.edge_pool.len() as u32;
        for &(name, local, global) in &targets {
            if global {
                match self.resolve(name)? {
                    Some(target) => self.edge_pool.push(Edge::Node(target)),
                    None => match local {
                        Some(local) => self.edge_pool.push(Edge::Node((node.0, local as u32))),
                        None => self.edge_pool.push(Edge::Leaf(name)),
                    },
                }
            } else if let Some(local) = local {
                if self.units[unit_idx].sections().get(local).is_some_and(|s| s.group.is_some()) {
                    self.edge_pool.push(Edge::Node((node.0, local as u32)));
                }
            } else {
                self.edge_pool.push(Edge::Leaf(name));
            }
        }
        let len = self.edge_pool.len() as u32 - start;
        let fid_after = self.flat_id(node);
        self.scratch.edge_span[fid_after] = (start, len);
        self.scratch.edge_gen[fid_after] = self.build_gen;
        self.scratch_targets = targets;
        Ok(())
    }

    fn content_key(&mut self, node: Node) -> Key {
        let fid = self.flat_id(node);
        if self.scratch.content_gen[fid] == self.build_gen {
            return self.scratch.content[fid];
        }
        let u = node.0 as usize;
        let s = node.1 as usize;
        let unit = &self.units[u];
        let section = &unit.sections()[s];
        let mut hdr = [0u8; 28];
        hdr[0..8].copy_from_slice(&section.flags.to_le_bytes());
        hdr[8..12].copy_from_slice(&section.kind.to_le_bytes());
        hdr[12..20].copy_from_slice(&(section.align as u64).to_le_bytes());
        hdr[20..28].copy_from_slice(&(section.size as u64).to_le_bytes());
        let mut hasher = StreamDigest::new();
        hasher.write(&hdr);
        hasher.write(unit.section_bytes(s));
        let key = hasher.finish_key();
        self.scratch.content[fid] = key;
        self.scratch.content_gen[fid] = self.build_gen;
        key
    }

    fn is_merge(&self, node: Node) -> bool {
        self.units[node.0 as usize]
            .sections()
            .get(node.1 as usize)
            .is_some_and(|section| section.flags & SHF_MERGE != 0)
    }

    fn merge_element(&self, node: Node, offset: i64) -> Option<&'a [u8]> {
        let unit = &self.units[node.0 as usize];
        let section = unit.sections().get(node.1 as usize)?;
        let bytes = unit.section_bytes(node.1 as usize);
        let start = usize::try_from(offset).ok().filter(|&start| start < bytes.len())?;
        let rest = &bytes[start..];
        let width = section.entsize.max(1);
        if section.flags & SHF_STRINGS != 0 {
            let len = rest
                .chunks(width)
                .position(|chunk| chunk.iter().all(|&b| b == 0))
                .map_or(rest.len(), |idx| (idx + 1) * width);
            Some(&rest[..len.min(rest.len())])
        } else if section.entsize > 0 {
            rest.get(..width)
        } else {
            Some(rest)
        }
    }

    fn own_key(&mut self, node: Node) -> Key {
        let fid = self.flat_id(node);
        if self.scratch.own_gen[fid] == self.build_gen {
            return self.scratch.own[fid];
        }
        let u = node.0 as usize;
        let s = node.1 as usize;
        if self.is_merge(node) {
            let flags = self.units[u].sections()[s].flags;
            let mut buf = [0u8; 13];
            buf[..5].copy_from_slice(b"merge");
            buf[5..13].copy_from_slice(&flags.to_le_bytes());
            let key = digest(&buf);
            self.scratch.own[fid] = key;
            self.scratch.own_gen[fid] = self.build_gen;
            self.own_count += 1;
            return key;
        }
        let self_ck = self.content_key(node);
        let mut relas = std::mem::take(&mut self.scratch.scratch_relas);
        relas.clear();
        {
            let unit = &self.units[u];
            let _: Result<(), ()> = unit.for_each_section_rela(s, |rela| {
                relas.push(rela);
                Ok(())
            });
        }
        if relas.len() > 1 && !relas.is_sorted_by_key(|r| r.offset) {
            relas.sort_by_key(|r| r.offset);
        }
        let mut hasher = StreamDigest::new();
        hasher.write(&self_ck.to_bytes());
        for rela in &relas {
            let (offset, r_type, addend, sym_idx) = (rela.offset, rela.r_type, rela.addend, rela.sym_idx);
            let mut rhdr = [0u8; 12];
            rhdr[0..8].copy_from_slice(&(offset as u64).to_le_bytes());
            rhdr[8..12].copy_from_slice(&r_type.to_le_bytes());
            hasher.write(&rhdr);
            let unit = &self.units[u];
            let Some(sym) = unit.sym_at(sym_idx) else { continue };
            let local = unit.symbol_section(sym_idx);
            if !sym.name.is_empty() && (sym.bind != STB_LOCAL || (sym.kind == STT_FUNC && self.defs.get(sym.name).is_some())) {
                let mut tmp = [0u8; 9];
                tmp[0..8].copy_from_slice(&addend.to_le_bytes());
                tmp[8] = b'G';
                hasher.write(&tmp);
                hasher.write(sym.name.as_bytes());
                hasher.write(&[0]);
            } else if let Some(local) = local {
                let target = (node.0, local as u32);
                let bias = if PC_RELATIVE_RELOCS.contains(&r_type) {
                    PC_RELATIVE_BIAS
                } else {
                    0
                };
                let element_offset = (sym.value as i64).wrapping_add(addend).wrapping_add(bias);
                match self.is_merge(target).then(|| self.merge_element(target, element_offset)).flatten() {
                    Some(element) => {
                        let mut tmp = [0u8; 9];
                        tmp[0] = b'E';
                        tmp[1..9].copy_from_slice(&(element.len() as u64).to_le_bytes());
                        hasher.write(&tmp);
                        hasher.write(element);
                    }
                    None => {
                        let sym_val = sym.value;
                        let key = self.content_key(target);
                        let mut tmp = [0u8; 33];
                        tmp[0..8].copy_from_slice(&addend.to_le_bytes());
                        tmp[8] = b'L';
                        tmp[9..17].copy_from_slice(&sym_val.to_le_bytes());
                        tmp[17..33].copy_from_slice(&key.to_bytes());
                        hasher.write(&tmp);
                    }
                }
            } else {
                let mut tmp = [0u8; 17];
                tmp[0..8].copy_from_slice(&addend.to_le_bytes());
                tmp[8] = b'A';
                tmp[9..17].copy_from_slice(&sym.value.to_le_bytes());
                hasher.write(&tmp);
            }
        }
        let key = hasher.finish_key();
        self.scratch.scratch_relas = relas;
        self.scratch.own[fid] = key;
        self.scratch.own_gen[fid] = self.build_gen;
        self.own_count += 1;
        key
    }

    fn reach(&mut self, name: &str, root: Node) -> Result<(Key, (u32, u32)), JitError> {
        self.scratch.seen_gen = self.scratch.seen_gen.wrapping_add(1);
        if self.scratch.seen_gen == 0 {
            self.scratch.seen_stamp.fill(0);
            self.scratch.seen_gen = 1;
        }
        let stamp = self.scratch.seen_gen;
        let nodes_start = self.reached_nodes.len() as u32;
        let mut queue = std::mem::take(&mut self.scratch.scratch_queue);
        let mut keys = std::mem::take(&mut self.scratch.scratch_keys);
        let mut leaves = std::mem::take(&mut self.scratch_leaves);
        queue.clear();
        keys.clear();
        leaves.clear();
        let root_fid = self.flat_id(root);
        self.scratch.seen_stamp[root_fid] = stamp;
        self.reached_nodes.push(root);
        queue.push(root);
        for i in 0..self.init_nodes.len() {
            let init_node = self.init_nodes[i];
            let fid = self.flat_id(init_node);
            if self.scratch.seen_stamp[fid] != stamp {
                self.scratch.seen_stamp[fid] = stamp;
                self.reached_nodes.push(init_node);
                queue.push(init_node);
            }
        }
        let mut q_head = 0usize;
        while q_head < queue.len() {
            let node = queue[q_head];
            q_head += 1;
            let key = self.analyze_node(node)?;
            keys.push(key);
            let (start, len) = self.scratch.edge_span[self.flat_id(node)];
            let end = (start + len) as usize;
            for idx in start as usize..end {
                match self.edge_pool[idx] {
                    Edge::Node(next) => {
                        let nfid = self.flat_id(next);
                        if self.scratch.seen_stamp[nfid] != stamp {
                            self.scratch.seen_stamp[nfid] = stamp;
                            self.reached_nodes.push(next);
                            queue.push(next);
                        }
                    }
                    Edge::Leaf(leaf) => leaves.push(leaf),
                }
            }
        }
        let nodes_len = self.reached_nodes.len() as u32 - nodes_start;
        let key = combine_with_buf(name, &mut keys, &mut leaves, &mut self.scratch.scratch_bytes);
        self.scratch.scratch_queue = queue;
        self.scratch.scratch_keys = keys;
        self.scratch_leaves = leaves;
        Ok((key, (nodes_start, nodes_len)))
    }
}

impl<'a> ElfTestSuite<'a> {
    pub fn load(&self, selected: &[usize], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
        self.load_ext(selected, custom_symbols, false)
    }

    pub fn load_patchable(&self, selected: &[usize], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
        self.load_ext(selected, custom_symbols, true)
    }

    fn load_ext(&self, selected: &[usize], custom_symbols: &BTreeMap<String, usize>, patchable: bool) -> Result<ElfModule, JitError> {
        struct LoadLiveScratch {
            unit_base: Vec<usize>,
            seen_gen: Vec<u32>,
            cur_gen: u32,
            live_lists: Vec<Vec<u32>>,
        }
        thread_local! {
            static LOAD_LIVE_SCRATCH: RefCell<LoadLiveScratch> = const {
                RefCell::new(LoadLiveScratch {
                    unit_base: Vec::new(),
                    seen_gen: Vec::new(),
                    cur_gen: 0,
                    live_lists: Vec::new(),
                })
            };
        }
        LOAD_LIVE_SCRATCH.with(|cell| {
            let mut s = cell.borrow_mut();
            let unit_count = self.units.len();
            if s.live_lists.len() < unit_count {
                s.live_lists.resize_with(unit_count, Vec::new);
            }
            s.unit_base.clear();
            let mut total_secs = 0usize;
            for (u_idx, unit) in self.units.iter().enumerate() {
                s.live_lists[u_idx].clear();
                s.unit_base.push(total_secs);
                total_secs += unit.sections().len();
            }
            if s.seen_gen.len() < total_secs {
                s.seen_gen.resize(total_secs, 0);
            }
            s.cur_gen = s.cur_gen.wrapping_add(1);
            if s.cur_gen == 0 {
                s.seen_gen.fill(0);
                s.cur_gen = 1;
            }
            let lgen = s.cur_gen;
            let LoadLiveScratch {
                unit_base,
                seen_gen,
                live_lists,
                ..
            } = &mut *s;
            for &idx in selected {
                for &(u, sec) in self.reached_slice(idx) {
                    let flat = unit_base[u as usize] + sec as usize;
                    if seen_gen[flat] != lgen {
                        seen_gen[flat] = lgen;
                        live_lists[u as usize].push(sec);
                    }
                }
            }
            let mut units: Vec<LoadUnit<'_>> = Vec::with_capacity(unit_count);
            for (u_idx, live) in live_lists.iter().enumerate().take(unit_count) {
                if !live.is_empty() {
                    let unit = &self.units[u_idx];
                    units.push(LoadUnit {
                        bytes: unit.bytes,
                        parsed: unit.as_parsed_ref(),
                        live_secs: Some(live.as_slice()),
                    });
                }
            }
            let lib_refs: Vec<&Path> = self.shared_libs.iter().map(PathBuf::as_path).collect();
            ElfModule::load_units_ext(&units, &lib_refs, custom_symbols, patchable)
        })
    }

    fn invoke_one(module: &ElfModule, sym_name: &str, abi: TestCallAbi) -> CallOutcome {
        let foreign_eh = module.foreign_std_eh();
        match module.symbol_addr(sym_name) {
            Some(addr) => match abi {
                TestCallAbi::Void => {
                    let entry: extern "C-unwind" fn() = unsafe { std::mem::transmute::<usize, extern "C-unwind" fn()>(addr) };
                    match catch_jit_call_with_eh(foreign_eh, entry) {
                        Ok(()) => CallOutcome::Ok,
                        Err(msg) => CallOutcome::Panicked(msg),
                    }
                }
                TestCallAbi::RustTestFn => {
                    let entry: fn() -> Result<(), String> = unsafe { std::mem::transmute::<usize, fn() -> Result<(), String>>(addr) };
                    catch_jit_call_result_with_eh(foreign_eh, entry)
                }
            },
            None => CallOutcome::Panicked(format!("test symbol {} was not loaded", sym_name)),
        }
    }

    fn run_one(module: &ElfModule, case: &TestCase, sym_name: &str, abi: TestCallAbi) -> TestOutcome {
        let started = Instant::now();
        let outcome = Self::invoke_one(module, sym_name, abi);
        judge_outcome(case, outcome, started)
    }

    #[cfg(target_os = "linux")]
    fn spawn_fork_child(module: &ElfModule, sym_name: &str, abi: TestCallAbi) -> Result<(i32, i32), String> {
        let _ = io::Write::flush(&mut io::stdout());
        let _ = io::Write::flush(&mut io::stderr());
        let mut fds = [-1i32; 2];
        if unsafe { pipe2(fds.as_mut_ptr(), O_CLOEXEC) } != 0 {
            return Err(format!("pipe2 failed: {}", io::Error::last_os_error()));
        }
        let pid = unsafe { fork() };
        if pid < 0 {
            let err = io::Error::last_os_error();
            unsafe {
                close(fds[0]);
                close(fds[1]);
            }
            return Err(format!("fork failed: {err}"));
        }
        if pid == 0 {
            unsafe {
                close(fds[0]);
            }
            let outcome = Self::invoke_one(module, sym_name, abi);
            let frame = encode_fork_outcome(&outcome);
            write_all_fd(fds[1], &frame);
            unsafe {
                close(fds[1]);
                _exit(0);
            }
        }
        unsafe {
            close(fds[1]);
        }
        Ok((pid, fds[0]))
    }

    #[cfg(target_os = "linux")]
    fn run_one_forked(module: &ElfModule, case: &TestCase, sym_name: &str, abi: TestCallAbi) -> TestOutcome {
        let started = Instant::now();
        let (pid, read_fd) = match Self::spawn_fork_child(module, sym_name, abi) {
            Ok(pair) => pair,
            Err(err) => return judge_outcome(case, CallOutcome::Panicked(err), started),
        };
        let frame = read_all_fd(read_fd, 5 + FORK_DETAIL_BYTES_MAX);
        unsafe {
            close(read_fd);
        }
        let mut status = 0i32;
        loop {
            let waited = unsafe { waitpid(pid, &mut status, 0) };
            if waited == pid {
                break;
            }
            if waited < 0 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
                continue;
            }
            break;
        }
        let outcome = decode_fork_outcome(&frame, status);
        judge_outcome(case, outcome, started)
    }

    #[cfg(target_os = "linux")]
    fn run_parallel_forked(&self, module: &ElfModule, selected: &[usize], threads: usize) -> Vec<TestOutcome> {
        let max_inflight = threads.max(1).min(selected.len());
        if max_inflight <= 1 {
            return selected
                .iter()
                .map(|&idx| Self::run_one_forked(module, &self.tests[idx], &self.test_symbols[idx], self.test_abis[idx]))
                .collect();
        }
        struct ActiveChild {
            pos: usize,
            idx: usize,
            pid: i32,
            read_fd: i32,
            started: Instant,
        }
        let mut results: Vec<Option<TestOutcome>> = vec![None; selected.len()];
        let mut active: Vec<ActiveChild> = Vec::with_capacity(max_inflight);
        let mut next_pos = 0usize;
        while next_pos < selected.len() || !active.is_empty() {
            while next_pos < selected.len() && active.len() < max_inflight {
                let pos = next_pos;
                let idx = selected[pos];
                next_pos += 1;
                let started = Instant::now();
                match Self::spawn_fork_child(module, &self.test_symbols[idx], self.test_abis[idx]) {
                    Ok((pid, read_fd)) => {
                        active.push(ActiveChild {
                            pos,
                            idx,
                            pid,
                            read_fd,
                            started,
                        });
                    }
                    Err(err) => {
                        results[pos] = Some(judge_outcome(&self.tests[idx], CallOutcome::Panicked(err), started));
                    }
                }
            }
            if active.is_empty() {
                break;
            }
            let mut status = 0i32;
            let waited = loop {
                let res = unsafe { waitpid(-1, &mut status, 0) };
                if res < 0 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                break res;
            };
            if waited <= 0 {
                for child in active.drain(..) {
                    let frame = read_all_fd(child.read_fd, 5 + FORK_DETAIL_BYTES_MAX);
                    unsafe {
                        close(child.read_fd);
                    }
                    let outcome = decode_fork_outcome(&frame, status);
                    results[child.pos] = Some(judge_outcome(&self.tests[child.idx], outcome, child.started));
                }
                break;
            }
            if let Some(slot_idx) = active.iter().position(|c| c.pid == waited) {
                let child = active.swap_remove(slot_idx);
                let frame = read_all_fd(child.read_fd, 5 + FORK_DETAIL_BYTES_MAX);
                unsafe {
                    close(child.read_fd);
                }
                let outcome = decode_fork_outcome(&frame, status);
                results[child.pos] = Some(judge_outcome(&self.tests[child.idx], outcome, child.started));
            }
        }
        results.into_iter().map(|slot| slot.expect("forked outcome populated")).collect()
    }

    pub fn run(&self, module: &ElfModule, idx: usize) -> TestOutcome {
        #[cfg(target_os = "linux")]
        if fork_tests_enabled() {
            return Self::run_one_forked(module, &self.tests[idx], &self.test_symbols[idx], self.test_abis[idx]);
        }
        Self::run_one(module, &self.tests[idx], &self.test_symbols[idx], self.test_abis[idx])
    }

    pub fn run_parallel(&self, module: &ElfModule, selected: &[usize], threads: usize) -> Vec<TestOutcome> {
        if selected.is_empty() {
            return Vec::new();
        }
        #[cfg(target_os = "linux")]
        if fork_tests_enabled() {
            return self.run_parallel_forked(module, selected, threads);
        }
        let worker_count = if module.requires_main_thread() {
            1
        } else {
            threads.max(1).min(selected.len())
        };
        if worker_count <= 1 {
            return selected.iter().map(|&idx| self.run(module, idx)).collect();
        }
        let tests = &self.tests;
        let test_symbols = &self.test_symbols;
        let test_abis = &self.test_abis;
        let mut inline_out: Vec<TestOutcome> = Vec::with_capacity(selected.len());
        let mut inline_pos = 0usize;
        while inline_pos < selected.len() {
            let batch_end = (inline_pos + 8).min(selected.len());
            let batch_started = Instant::now();
            for &idx in &selected[inline_pos..batch_end] {
                inline_out.push(Self::run_one(module, &tests[idx], &test_symbols[idx], test_abis[idx]));
            }
            inline_pos = batch_end;
            if inline_pos >= selected.len() {
                return inline_out;
            }
            if batch_started.elapsed().as_micros() >= 250 {
                break;
            }
        }
        let rem = &selected[inline_pos..];
        let spawn_workers = (worker_count - 1).min(rem.len());
        let cursor = AtomicUsize::new(0);
        let slots: Vec<Mutex<Option<TestOutcome>>> = (0..rem.len()).map(|_| Mutex::new(None)).collect();
        std::thread::scope(|scope| {
            for _ in 0..spawn_workers {
                let cursor = &cursor;
                let slots = &slots;
                std::thread::Builder::new()
                    .stack_size(WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || {
                        loop {
                            let pos = cursor.fetch_add(1, Ordering::Relaxed);
                            if pos >= rem.len() {
                                break;
                            }
                            let idx = rem[pos];
                            let outcome = Self::run_one(module, &tests[idx], &test_symbols[idx], test_abis[idx]);
                            if let Ok(mut guard) = slots[pos].lock() {
                                *guard = Some(outcome);
                            }
                        }
                    })
                    .expect("spawn test worker");
            }
            loop {
                let pos = cursor.fetch_add(1, Ordering::Relaxed);
                if pos >= rem.len() {
                    break;
                }
                let idx = rem[pos];
                let outcome = Self::run_one(module, &tests[idx], &test_symbols[idx], test_abis[idx]);
                if let Ok(mut guard) = slots[pos].lock() {
                    *guard = Some(outcome);
                }
            }
        });
        for slot in slots {
            inline_out.push(slot.into_inner().expect("worker slot").expect("outcome populated"));
        }
        inline_out
    }
}

#[derive(Clone, Debug)]
pub struct HotPatchRunReport {
    pub patch: PatchReport,
    pub outcomes: Vec<TestOutcome>,
    pub affected: usize,
    pub skipped: usize,
    pub patch_us: f64,
    pub run_us: f64,
}

pub struct ElfTestSession<'a> {
    suite: ElfTestSuite<'a>,
    module: ElfModule,
    symbol_to_tests: crate::table::OwnedSymTable<(u32, u32)>,
    symbol_test_pool: Vec<usize>,
    last_passed: DenseBitSet<usize>,
    unpassed_count: usize,
    affected_gen: Vec<u32>,
    cur_gen: u32,
    selected_buf: Vec<usize>,
}

impl<'a> ElfTestSession<'a> {
    pub fn new(
        objects: &[(&str, &'a [u8])],
        archives: &[(&str, &'a [u8])],
        shared_libs: &[PathBuf],
        custom_symbols: &BTreeMap<String, usize>,
    ) -> Result<ElfTestSession<'a>, JitError> {
        Self::new_with_dep_index(objects, archives, None, shared_libs, custom_symbols)
    }

    pub fn new_with_dep_index(
        objects: &[(&str, &'a [u8])],
        archives: &[(&str, &'a [u8])],
        dep_index: Option<&PersistentDepIndex>,
        shared_libs: &[PathBuf],
        custom_symbols: &BTreeMap<String, usize>,
    ) -> Result<ElfTestSession<'a>, JitError> {
        let suite = ElfTestSuite::build_with_dep_index(objects, archives, dep_index, shared_libs)?;
        let total_tests = suite.tests().len();
        let all: Vec<usize> = (0..total_tests).collect();
        let module = suite.load_patchable(&all, custom_symbols)?;
        let mut sym_lists: Vec<Vec<usize>> = Vec::new();
        let mut sym_idx_map: crate::table::OwnedSymTable<u32> =
            crate::table::OwnedSymTable::with_capacity(total_tests.max(16) * 2, total_tests.max(16) * 48);
        for idx in 0..total_tests {
            for &(u, sec) in suite.reached_slice(idx) {
                let unit = &suite.units[u as usize];
                for &sym_idx in unit.sec_global_syms(sec as usize) {
                    if let Some(sym) = unit.sym_at(sym_idx as usize)
                        && !sym.name.is_empty()
                    {
                        if let Some(&list_id) = sym_idx_map.get(sym.name) {
                            let list = &mut sym_lists[list_id as usize];
                            if list.last().copied() != Some(idx) {
                                list.push(idx);
                            }
                        } else {
                            let list_id = sym_lists.len() as u32;
                            sym_idx_map.insert(sym.name, list_id);
                            sym_lists.push(vec![idx]);
                        }
                    }
                }
            }
        }
        let total_refs: usize = sym_lists.iter().map(Vec::len).sum();
        let mut symbol_test_pool = Vec::with_capacity(total_refs);
        let mut symbol_to_tests: crate::table::OwnedSymTable<(u32, u32)> =
            crate::table::OwnedSymTable::with_capacity(sym_lists.len().max(16), sym_lists.len().max(16) * 24);
        for (name, &list_id) in sym_idx_map.iter() {
            let list = &sym_lists[list_id as usize];
            let start = symbol_test_pool.len() as u32;
            symbol_test_pool.extend_from_slice(list);
            symbol_to_tests.insert(name, (start, list.len() as u32));
        }
        let last_passed = DenseBitSet::new_empty(total_tests);
        Ok(ElfTestSession {
            suite,
            module,
            symbol_to_tests,
            symbol_test_pool,
            last_passed,
            unpassed_count: total_tests,
            affected_gen: vec![0; total_tests],
            cur_gen: 0,
            selected_buf: Vec::with_capacity(total_tests.min(64)),
        })
    }

    pub fn suite(&self) -> &ElfTestSuite<'a> {
        &self.suite
    }

    pub fn module(&self) -> &ElfModule {
        &self.module
    }

    pub fn run_all(&mut self, filter: Option<&str>) -> Vec<TestOutcome> {
        let mut outcomes = Vec::with_capacity(self.suite.tests().len());
        for idx in 0..self.suite.tests().len() {
            let name = &self.suite.tests()[idx].name;
            if filter.is_some_and(|needle| !name.contains(needle)) {
                continue;
            }
            let outcome = self.suite.run(&self.module, idx);
            let prev = self.last_passed.contains(idx);
            if prev != outcome.passed {
                self.last_passed.set(idx, outcome.passed);
                if outcome.passed {
                    self.unpassed_count -= 1;
                } else {
                    self.unpassed_count += 1;
                }
            }
            outcomes.push(outcome);
        }
        outcomes
    }

    pub fn patch_and_run_affected(
        &mut self,
        edited_obj: &[u8],
        changed_symbols: &BTreeSet<String>,
        filter: Option<&str>,
    ) -> Result<HotPatchRunReport, JitError> {
        let t_patch = Instant::now();
        let patch = self.module.patch_object(edited_obj, Some(changed_symbols))?;
        let patch_us = t_patch.elapsed().as_secs_f64() * 1e6;
        let total_tests = self.suite.tests().len();
        self.cur_gen = self.cur_gen.wrapping_add(1);
        if self.cur_gen == 0 {
            self.affected_gen.fill(0);
            self.cur_gen = 1;
        }
        let agen = self.cur_gen;
        self.selected_buf.clear();
        let total_matching = if self.unpassed_count == 0 && filter.is_none() {
            for sym in changed_symbols {
                if let Some(&(start, len)) = self.symbol_to_tests.get(sym.as_str()) {
                    let slice = &self.symbol_test_pool[start as usize..(start + len) as usize];
                    for &idx in slice {
                        if idx < total_tests && self.affected_gen[idx] != agen {
                            self.affected_gen[idx] = agen;
                            self.selected_buf.push(idx);
                        }
                    }
                }
            }
            if self.selected_buf.len() > 1 {
                self.selected_buf.sort_unstable();
            }
            total_tests
        } else {
            for sym in changed_symbols {
                if let Some(&(start, len)) = self.symbol_to_tests.get(sym.as_str()) {
                    let slice = &self.symbol_test_pool[start as usize..(start + len) as usize];
                    for &idx in slice {
                        if idx < total_tests {
                            self.affected_gen[idx] = agen;
                        }
                    }
                }
            }
            let mut matching = 0usize;
            for idx in 0..total_tests {
                let name = &self.suite.tests()[idx].name;
                if filter.is_some_and(|needle| !name.contains(needle)) {
                    continue;
                }
                matching += 1;
                if self.affected_gen[idx] == agen || !self.last_passed.contains(idx) {
                    self.selected_buf.push(idx);
                }
            }
            matching
        };
        let t_run = Instant::now();
        let mut outcomes = Vec::with_capacity(self.selected_buf.len());
        for &idx in &self.selected_buf {
            let outcome = self.suite.run(&self.module, idx);
            let prev = self.last_passed.contains(idx);
            if prev != outcome.passed {
                self.last_passed.set(idx, outcome.passed);
                if outcome.passed {
                    self.unpassed_count -= 1;
                } else {
                    self.unpassed_count += 1;
                }
            }
            outcomes.push(outcome);
        }
        let run_us = t_run.elapsed().as_secs_f64() * 1e6;
        let affected = self.selected_buf.len();
        Ok(HotPatchRunReport {
            patch,
            outcomes,
            affected,
            skipped: total_matching.saturating_sub(affected),
            patch_us,
            run_us,
        })
    }
}
