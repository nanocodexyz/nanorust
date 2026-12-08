use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io;
use std::path::{Path, PathBuf};
use std::time::Instant;

use nanorust_backend::{OptLevel, Target};
use nanorust_fncache::{Key, KeyContext, Keyer, SALT_BYTES, StreamDigest, digest};
use nanorust_ir::{DataInit, FuncId, Module, SymbolRef, Type};
use std::hash::Hasher;

use crate::archive::{self, Archive};
use crate::eh::catch_jit_call;
use crate::elf::{
    ELF_MAGIC, ElfModule, LoadUnit, ParsedObject, ParsedRela, PatchReport, SHN_COMMON, SHN_UNDEF, SHT_NOBITS, STB_GLOBAL, STB_LOCAL,
    STB_WEAK, STT_FUNC, parse_elf,
};
use crate::table::{StrMap, StrSet};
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
    pub reach: Key,
    pub reached: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TestOutcome {
    pub name: String,
    pub passed: bool,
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
    let micros = started.elapsed().as_secs_f64() * 1e6;
    let (passed, detail) = match (result, case.should_panic) {
        (Ok(()), false) => (true, "ok".to_string()),
        (Ok(()), true) => (false, "expected a panic".to_string()),
        (Err(message), true) => (true, format!("panicked as expected: {message}")),
        (Err(message), false) => (false, message),
    };
    TestOutcome {
        name: case.name.clone(),
        passed,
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
        }
    }

    pub fn render(&self) -> String {
        let mut out = String::with_capacity(128 + self.entries.len() * 128);
        out.push_str(CACHE_HEADER_V2);
        out.push('\n');
        for (path, &(size, mtime)) in &self.inputs {
            out.push_str(&format!("I {size} {mtime} {path}\n"));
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
            out.push_str(&syms.join(","));
            out.push('\n');
        }
        for (name, ins) in &self.reach_inputs {
            out.push_str("U ");
            out.push_str(name);
            out.push('\t');
            out.push_str(&ins.join(","));
            out.push('\n');
        }
        out
    }

    pub fn load(path: &Path) -> HashCache {
        std::fs::read_to_string(path)
            .map(|text| HashCache::parse(&text))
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
            Some((hash, passed)) => !*passed || *hash != case.reach.hex(),
            None => true,
        }
    }

    pub fn record(&mut self, case: &TestCase, passed: bool) {
        self.entries.insert(case.name.clone(), (case.reach.hex(), passed));
    }

    pub fn retain_tests(&mut self, cases: &[TestCase]) {
        let names: BTreeSet<&str> = cases.iter().map(|case| case.name.as_str()).collect();
        self.entries.retain(|name, _| names.contains(name.as_str()));
        self.reach_symbols.retain(|name, _| names.contains(name.as_str()));
        self.reach_inputs.retain(|name, _| names.contains(name.as_str()));
    }

    pub fn set_inputs(&mut self, inputs: BTreeMap<String, (u64, u64)>) {
        self.inputs = inputs;
    }

    pub fn inputs_unchanged(&self, stamps: &BTreeMap<String, (u64, u64)>) -> bool {
        !self.entries.is_empty() && !self.inputs.is_empty() && self.inputs == *stamps
    }

    pub fn record_reach(&mut self, name: &str, mut symbols: Vec<String>, mut inputs: Vec<String>) {
        symbols.sort();
        symbols.dedup();
        inputs.sort();
        inputs.dedup();
        self.reach_symbols.insert(name.to_string(), symbols);
        self.reach_inputs.insert(name.to_string(), inputs);
    }

    pub fn all_matching_passed(&self, filter: Option<&str>) -> Option<(usize, usize)> {
        if self.entries.is_empty() {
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
        for (idx, func) in module.funcs.iter().enumerate() {
            if func.body.is_none() || !is_test_name(&func.name) || !func.sig.params.is_empty() {
                continue;
            }
            let root = SymbolRef::Func(FuncId::new(idx));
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
                reach: combine(&func.name, keys, leaves),
                reached: seen.len(),
            });
            funcs.push(FuncId::new(idx));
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

struct Unit<'a> {
    bytes: &'a [u8],
    parsed: ParsedObject<'a>,
    sec_syms: OnceCell<(Vec<u32>, Vec<u32>)>,
    eh_indexed: bool,
    eh_extra_offsets: Vec<u32>,
    eh_extra_syms: Vec<u32>,
}

impl<'a> Unit<'a> {
    fn new(bytes: &'a [u8]) -> Result<Unit<'a>, JitError> {
        let parsed = parse_elf(bytes)?;
        Ok(Unit {
            bytes,
            parsed,
            sec_syms: OnceCell::new(),
            eh_indexed: false,
            eh_extra_offsets: Vec::new(),
            eh_extra_syms: Vec::new(),
        })
    }

    #[inline]
    fn sec_global_syms(&self, sec: usize) -> &[u32] {
        let (offsets, data) = self.sec_syms.get_or_init(|| {
            let sec_count = self.parsed.sections.len();
            let mut counts = vec![0u32; sec_count];
            let mut total_syms = 0usize;
            for sym in &self.parsed.symbols {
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
            for (idx, sym) in self.parsed.symbols.iter().enumerate() {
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
        });
        let start = offsets[sec] as usize;
        let end = offsets[sec + 1] as usize;
        &data[start..end]
    }

    #[inline]
    fn eh_extra_for(&self, sec: usize) -> &[u32] {
        if self.eh_extra_offsets.is_empty() {
            return &[];
        }
        let start = self.eh_extra_offsets[sec] as usize;
        let end = self.eh_extra_offsets[sec + 1] as usize;
        &self.eh_extra_syms[start..end]
    }

    fn section_bytes(&self, sec: usize) -> &'a [u8] {
        let section = &self.parsed.sections[sec];
        if section.kind == SHT_NOBITS {
            return &[];
        }
        self.bytes.get(section.offset..section.offset + section.size).unwrap_or(&[])
    }

    fn symbol_section(&self, sym_idx: usize) -> Option<usize> {
        let sym = self.parsed.symbols.get(sym_idx)?;
        if sym.shndx == SHN_UNDEF || sym.shndx >= SHN_LORESERVE {
            return None;
        }
        Some(sym.shndx as usize)
    }

    fn ensure_eh_indexed(&mut self) {
        if self.eh_indexed {
            return;
        }
        self.eh_indexed = true;
        let sec_count = self.parsed.sections.len();
        let mut pairs: Vec<(u32, u32)> = Vec::new();
        let mut eh_relas: Vec<(usize, u32)> = Vec::new();
        for sec in 0..sec_count {
            if !self.parsed.sections[sec].is_eh_frame {
                continue;
            }
            if self.parsed.section_rela_count(sec) == 0 {
                continue;
            }
            eh_relas.clear();
            let _: Result<(), ()> = self.parsed.for_each_section_rela(self.bytes, sec, |rela| {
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

pub struct ElfTestSuite<'a> {
    units: Vec<Unit<'a>>,
    unit_labels: Vec<String>,
    archives: Vec<Archive<'a>>,
    archive_labels: Vec<String>,
    shared_libs: Vec<PathBuf>,
    pulled: Vec<Vec<Option<usize>>>,
    pulled_count: usize,
    defs: StrMap<'a, Def>,
    comdat_seen: StrSet<'a>,
    discarded: Vec<Vec<bool>>,
    init_nodes: Vec<Node>,
    unit_sec_base: Vec<usize>,
    edge_pool: Vec<Edge<'a>>,
    edge_span: Vec<(u32, u32)>,
    content: Vec<Option<Key>>,
    own: Vec<Option<Key>>,
    own_count: usize,
    seen_stamp: Vec<u32>,
    seen_gen: u32,
    scratch_bytes: Vec<u8>,
    scratch_keys: Vec<Key>,
    scratch_leaves: Vec<&'a str>,
    scratch_queue: VecDeque<Node>,
    scratch_targets: Vec<(&'a str, Option<usize>, bool)>,
    scratch_relas: Vec<ParsedRela>,
    tests: Vec<TestCase>,
    test_symbols: Vec<String>,
    reached: Vec<Vec<Node>>,
    reached_symbols: OnceCell<Vec<Vec<String>>>,
    reached_inputs: OnceCell<Vec<Vec<String>>>,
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

fn first_text_target(unit: &Unit<'_>, sec: usize, skip_assert: bool) -> Option<usize> {
    let mut found = None;
    let _: Result<(), ()> = unit.parsed.for_each_section_rela(unit.bytes, sec, |rela| {
        if found.is_some() {
            return Ok(());
        }
        if let Some(target) = unit.symbol_section(rela.sym_idx) {
            let name = unit.parsed.section_name(target);
            if name.starts_with(".text.") && (!skip_assert || !name.contains("assert_test_result")) {
                found = Some(target);
            }
        }
        Ok(())
    });
    found
}

fn discover_rustc_tests(unit: &Unit<'_>, unit_idx: usize) -> Vec<(String, String, Node)> {
    let has_test_main_sym = unit
        .parsed
        .symbols
        .iter()
        .any(|sym| sym.name.contains("test_main_env_args") || sym.name.contains("test_main_static"));
    if !has_test_main_sym {
        return Vec::new();
    }
    let mut main_secs = Vec::new();
    for &rela_sec_idx in &unit.parsed.rela_secs {
        let target_sec = unit.parsed.sections[rela_sec_idx as usize].info as usize;
        let mut is_test_main = false;
        let _: Result<(), ()> = unit.parsed.for_each_rela_in_sec(unit.bytes, rela_sec_idx as usize, |rela| {
            if !is_test_main
                && unit
                    .parsed
                    .symbols
                    .get(rela.sym_idx)
                    .is_some_and(|sym| sym.name.contains("test_main_env_args") || sym.name.contains("test_main_static"))
            {
                is_test_main = true;
            }
            Ok(())
        });
        if is_test_main {
            main_secs.push(target_sec);
        }
    }
    if main_secs.is_empty() {
        return Vec::new();
    }
    let mut sec_func_sym: Vec<Option<&str>> = vec![None; unit.parsed.sections.len()];
    for sym in &unit.parsed.symbols {
        if sym.kind == STT_FUNC
            && sym.shndx != SHN_UNDEF
            && sym.shndx < SHN_LORESERVE
            && sym.name_off != 0
            && sym.value == 0
            && sec_func_sym[sym.shndx as usize].is_none()
        {
            let name = unit.parsed.sym_name(sym);
            if !name.is_empty() {
                sec_func_sym[sym.shndx as usize] = Some(name);
            }
        }
    }
    let mut found = Vec::new();
    for main_sec in main_secs {
        let _: Result<(), ()> = unit.parsed.for_each_section_rela(unit.bytes, main_sec, |rela| {
            let Some(desc_sec) = unit.symbol_section(rela.sym_idx) else {
                return Ok(());
            };
            let desc_name = unit.parsed.section_name(desc_sec);
            if !desc_name.starts_with(".data.rel.ro.") && !desc_name.starts_with(".rodata.") {
                return Ok(());
            }
            let Some(call_once_sec) = first_text_target(unit, desc_sec, false) else {
                return Ok(());
            };
            let closure_sec = first_text_target(unit, call_once_sec, false).unwrap_or(call_once_sec);
            let target_sec = first_text_target(unit, closure_sec, true).unwrap_or(closure_sec);
            if let Some(sym_name) = sec_func_sym[target_sec] {
                let display = demangle_rust_leaf(sym_name);
                found.push((display, sym_name.to_string(), (unit_idx as u32, target_sec as u32)));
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
        let mut suite = ElfTestSuite {
            units: Vec::with_capacity(objects.len()),
            unit_labels: Vec::with_capacity(objects.len()),
            archives: Vec::with_capacity(archives.len()),
            archive_labels: Vec::with_capacity(archives.len()),
            shared_libs: shared_libs.to_vec(),
            pulled: Vec::with_capacity(archives.len()),
            pulled_count: 0,
            defs: StrMap::with_capacity(256),
            comdat_seen: StrSet::new(),
            discarded: Vec::with_capacity(objects.len()),
            init_nodes: Vec::new(),
            unit_sec_base: Vec::with_capacity(objects.len()),
            edge_pool: Vec::with_capacity(512),
            edge_span: Vec::with_capacity(512),
            content: Vec::with_capacity(512),
            own: Vec::with_capacity(512),
            own_count: 0,
            seen_stamp: Vec::with_capacity(512),
            seen_gen: 0,
            scratch_bytes: Vec::new(),
            scratch_keys: Vec::with_capacity(128),
            scratch_leaves: Vec::with_capacity(64),
            scratch_queue: VecDeque::with_capacity(128),
            scratch_targets: Vec::with_capacity(64),
            scratch_relas: Vec::with_capacity(64),
            tests: Vec::new(),
            test_symbols: Vec::new(),
            reached: Vec::new(),
            reached_symbols: OnceCell::new(),
            reached_inputs: OnceCell::new(),
        };
        for &(label, bytes) in objects {
            suite.push_unit(Unit::new(bytes)?, label.to_string());
        }
        for &(label, bytes) in archives {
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
            suite.pulled.push(vec![None; parsed.members.len()]);
            suite.archives.push(parsed);
            suite.archive_labels.push(label.to_string());
        }
        let mut init_roots: Vec<Node> = Vec::new();
        for (unit_idx, unit) in suite.units.iter().enumerate().take(objects.len()) {
            for (sec_idx, sec) in unit.parsed.sections.iter().enumerate() {
                if !suite.discarded[unit_idx][sec_idx] && (sec.is_init_array || sec.is_fini_array) && sec.size > 0 {
                    init_roots.push((unit_idx as u32, sec_idx as u32));
                }
            }
        }
        suite.init_nodes = init_roots;
        let mut roots: Vec<(String, String, Node)> = Vec::new();
        for (unit_idx, unit) in suite.units.iter().enumerate().take(objects.len()) {
            for sym in &unit.parsed.symbols {
                if sym.bind == STB_GLOBAL
                    && sym.kind == STT_FUNC
                    && is_test_name(sym.name)
                    && sym.shndx != SHN_UNDEF
                    && sym.shndx < SHN_LORESERVE
                    && !suite.discarded[unit_idx][sym.shndx as usize]
                {
                    roots.push((sym.name.to_string(), sym.name.to_string(), (unit_idx as u32, sym.shndx)));
                }
            }
        }
        if roots.is_empty() {
            for (unit_idx, unit) in suite.units.iter().enumerate().take(objects.len()) {
                for (display, sym_name, node) in discover_rustc_tests(unit, unit_idx) {
                    if !suite.discarded[unit_idx][node.1 as usize] {
                        roots.push((display, sym_name, node));
                    }
                }
            }
        }
        roots.sort();
        roots.dedup_by(|a, b| a.0 == b.0);
        for (name, sym_name, root) in roots {
            let (reach, nodes) = suite.reach(&name, root)?;
            suite.tests.push(TestCase {
                should_panic: expects_panic(&name),
                name,
                reach,
                reached: nodes.len(),
            });
            suite.test_symbols.push(sym_name);
            suite.reached.push(nodes);
        }
        Ok(suite)
    }

    pub fn tests(&self) -> &[TestCase] {
        &self.tests
    }

    pub fn symbol_name(&self, idx: usize) -> &str {
        &self.test_symbols[idx]
    }

    pub fn reached_symbols(&self, idx: usize) -> &[String] {
        let all = self.reached_symbols.get_or_init(|| {
            let mut out = Vec::with_capacity(self.reached.len());
            let mut scratch: Vec<&str> = Vec::new();
            for nodes in &self.reached {
                scratch.clear();
                for &(u, sec) in nodes {
                    let unit = &self.units[u as usize];
                    for &sym_idx in unit.sec_global_syms(sec as usize) {
                        scratch.push(unit.parsed.symbols[sym_idx as usize].name);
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
            let mut out = Vec::with_capacity(self.reached.len());
            let mut unit_seen = vec![0u32; self.units.len()];
            let mut stamp = 0u32;
            let mut scratch: Vec<&str> = Vec::new();
            for nodes in &self.reached {
                stamp += 1;
                scratch.clear();
                for &(u, _) in nodes {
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
        for (idx, nodes) in self.reached.iter().enumerate() {
            let mut hit = false;
            'nodes: for &(u, sec) in nodes {
                let unit = &self.units[u as usize];
                for &sym_idx in unit.sec_global_syms(sec as usize) {
                    if changed.contains(unit.parsed.symbols[sym_idx as usize].name) {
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

    fn push_unit(&mut self, unit: Unit<'a>, label: String) -> usize {
        let sec_count = unit.parsed.sections.len();
        let base = self.seen_stamp.len();
        self.unit_sec_base.push(base);
        self.seen_stamp.resize(base + sec_count, 0);
        self.edge_span.resize(base + sec_count, (u32::MAX, 0));
        self.content.resize(base + sec_count, None);
        self.own.resize(base + sec_count, None);
        self.units.push(unit);
        self.unit_labels.push(label);
        let unit_idx = self.units.len() - 1;
        self.register_unit_comdat_and_defs(unit_idx);
        unit_idx
    }

    pub fn stats(&self) -> ElfSuiteStats {
        ElfSuiteStats {
            units: self.units.len(),
            members_pulled: self.pulled_count,
            sections_keyed: self.own_count,
        }
    }

    fn register_unit_comdat_and_defs(&mut self, unit_idx: usize) {
        let sec_count = self.units[unit_idx].parsed.sections.len();
        let mut disc = vec![false; sec_count];
        for group in &self.units[unit_idx].parsed.groups {
            if !group.is_comdat || group.signature.is_empty() {
                continue;
            }
            if !self.comdat_seen.insert(group.signature) {
                for &member in &group.members {
                    if let Some(slot) = disc.get_mut(member) {
                        *slot = true;
                    }
                }
            }
        }
        self.discarded.push(disc);
        let unit = &self.units[unit_idx];
        for sym in &unit.parsed.symbols {
            if !matches!(sym.bind, STB_GLOBAL | STB_WEAK) || sym.name.is_empty() {
                continue;
            }
            if sym.shndx == SHN_UNDEF || sym.shndx >= SHN_LORESERVE {
                continue;
            }
            if self.discarded[unit_idx].get(sym.shndx as usize).copied().unwrap_or(false) {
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
        for archive_idx in 0..self.archives.len() {
            let Some(member_idx) = self.archives[archive_idx].lookup(name) else {
                continue;
            };
            if member_idx >= self.pulled[archive_idx].len() {
                self.pulled[archive_idx].resize(member_idx + 1, None);
            }
            if self.pulled[archive_idx][member_idx].is_some() {
                continue;
            }
            let bytes = self.archives[archive_idx].members[member_idx].bytes;
            if !bytes.starts_with(&ELF_MAGIC) {
                self.pulled[archive_idx][member_idx] = Some(usize::MAX);
                continue;
            }
            let label = self.archive_labels[archive_idx].clone();
            let unit_idx = self.push_unit(Unit::new(bytes)?, label);
            self.pulled[archive_idx][member_idx] = Some(unit_idx);
            self.pulled_count += 1;
            if let Some(def) = self.defs.get(name) {
                return Ok(Some(def.node));
            }
        }
        Ok(None)
    }

    #[inline]
    fn flat_id(&self, node: Node) -> usize {
        self.unit_sec_base[node.0 as usize] + node.1 as usize
    }

    fn ensure_node_edges(&mut self, node: Node) -> Result<(), JitError> {
        let fid = self.flat_id(node);
        if self.edge_span[fid].0 != u32::MAX {
            return Ok(());
        }
        let unit_idx = node.0 as usize;
        let sec = node.1 as usize;
        self.units[unit_idx].ensure_eh_indexed();
        let mut targets = std::mem::take(&mut self.scratch_targets);
        targets.clear();
        {
            let unit = &self.units[unit_idx];
            let _: Result<(), ()> = unit.parsed.for_each_section_rela(unit.bytes, sec, |rela| {
                if let Some(sym) = unit.parsed.symbols.get(rela.sym_idx) {
                    let local_sec = unit.symbol_section(rela.sym_idx);
                    let global = sym.bind != STB_LOCAL && !sym.name.is_empty();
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
                if let Some(sym) = unit.parsed.symbols.get(sym_idx) {
                    let local_sec = unit.symbol_section(sym_idx);
                    let global = sym.bind != STB_LOCAL && !sym.name.is_empty();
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
                if self.units[unit_idx].parsed.sections.get(local).is_some_and(|s| s.group.is_some()) {
                    self.edge_pool.push(Edge::Node((node.0, local as u32)));
                }
            } else {
                self.edge_pool.push(Edge::Leaf(name));
            }
        }
        let len = self.edge_pool.len() as u32 - start;
        self.edge_span[fid] = (start, len);
        self.scratch_targets = targets;
        Ok(())
    }

    fn content_key(&mut self, node: Node) -> Key {
        let fid = self.flat_id(node);
        if let Some(key) = self.content[fid] {
            return key;
        }
        let u = node.0 as usize;
        let s = node.1 as usize;
        let unit = &self.units[u];
        let section = &unit.parsed.sections[s];
        let mut hdr = [0u8; 28];
        hdr[0..8].copy_from_slice(&section.flags.to_le_bytes());
        hdr[8..12].copy_from_slice(&section.kind.to_le_bytes());
        hdr[12..20].copy_from_slice(&(section.align as u64).to_le_bytes());
        hdr[20..28].copy_from_slice(&(section.size as u64).to_le_bytes());
        let mut hasher = StreamDigest::new();
        hasher.write(&hdr);
        hasher.write(unit.section_bytes(s));
        let key = hasher.finish_key();
        self.content[fid] = Some(key);
        key
    }

    fn is_merge(&self, node: Node) -> bool {
        self.units[node.0 as usize]
            .parsed
            .sections
            .get(node.1 as usize)
            .is_some_and(|section| section.flags & SHF_MERGE != 0)
    }

    fn merge_element(&self, node: Node, offset: i64) -> Option<&'a [u8]> {
        let unit = &self.units[node.0 as usize];
        let section = unit.parsed.sections.get(node.1 as usize)?;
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
        if let Some(key) = self.own[fid] {
            return key;
        }
        let u = node.0 as usize;
        let s = node.1 as usize;
        if self.is_merge(node) {
            let flags = self.units[u].parsed.sections[s].flags;
            let mut buf = [0u8; 13];
            buf[..5].copy_from_slice(b"merge");
            buf[5..13].copy_from_slice(&flags.to_le_bytes());
            let key = digest(&buf);
            self.own[fid] = Some(key);
            self.own_count += 1;
            return key;
        }
        let self_ck = self.content_key(node);
        let mut relas = std::mem::take(&mut self.scratch_relas);
        relas.clear();
        {
            let unit = &self.units[u];
            let _: Result<(), ()> = unit.parsed.for_each_section_rela(unit.bytes, s, |rela| {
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
            let Some(sym) = unit.parsed.symbols.get(sym_idx) else { continue };
            let local = unit.symbol_section(sym_idx);
            if sym.bind != STB_LOCAL && !sym.name.is_empty() {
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
        self.scratch_relas = relas;
        self.own[fid] = Some(key);
        self.own_count += 1;
        key
    }

    fn reach(&mut self, name: &str, root: Node) -> Result<(Key, Vec<Node>), JitError> {
        self.seen_gen = self.seen_gen.wrapping_add(1);
        if self.seen_gen == 0 {
            self.seen_stamp.fill(0);
            self.seen_gen = 1;
        }
        let stamp = self.seen_gen;
        let mut nodes = Vec::with_capacity(64);
        let mut queue = std::mem::take(&mut self.scratch_queue);
        let mut keys = std::mem::take(&mut self.scratch_keys);
        let mut leaves = std::mem::take(&mut self.scratch_leaves);
        queue.clear();
        keys.clear();
        leaves.clear();
        let root_fid = self.flat_id(root);
        self.seen_stamp[root_fid] = stamp;
        nodes.push(root);
        queue.push_back(root);
        for i in 0..self.init_nodes.len() {
            let init_node = self.init_nodes[i];
            let fid = self.flat_id(init_node);
            if self.seen_stamp[fid] != stamp {
                self.seen_stamp[fid] = stamp;
                nodes.push(init_node);
                queue.push_back(init_node);
            }
        }
        while let Some(node) = queue.pop_front() {
            keys.push(self.own_key(node));
            self.ensure_node_edges(node)?;
            let (start, len) = self.edge_span[self.flat_id(node)];
            let end = (start + len) as usize;
            for idx in start as usize..end {
                match self.edge_pool[idx] {
                    Edge::Node(next) => {
                        let nfid = self.flat_id(next);
                        if self.seen_stamp[nfid] != stamp {
                            self.seen_stamp[nfid] = stamp;
                            nodes.push(next);
                            queue.push_back(next);
                        }
                    }
                    Edge::Leaf(leaf) => leaves.push(leaf),
                }
            }
        }
        nodes.sort_unstable();
        let key = combine_with_buf(name, &mut keys, &mut leaves, &mut self.scratch_bytes);
        self.scratch_queue = queue;
        self.scratch_keys = keys;
        self.scratch_leaves = leaves;
        Ok((key, nodes))
    }

    pub fn load(&self, selected: &[usize], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
        self.load_ext(selected, custom_symbols, false)
    }

    pub fn load_patchable(&self, selected: &[usize], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
        self.load_ext(selected, custom_symbols, true)
    }

    fn load_ext(&self, selected: &[usize], custom_symbols: &BTreeMap<String, usize>, patchable: bool) -> Result<ElfModule, JitError> {
        let mut keep: Vec<Vec<bool>> = self.units.iter().map(|unit| vec![false; unit.parsed.sections.len()]).collect();
        let mut used = vec![false; self.units.len()];
        for &idx in selected {
            for &(unit, sec) in &self.reached[idx] {
                keep[unit as usize][sec as usize] = true;
                used[unit as usize] = true;
            }
        }
        let units: Vec<LoadUnit<'_>> = self
            .units
            .iter()
            .zip(&keep)
            .zip(&used)
            .filter(|(_, used)| **used)
            .map(|((unit, keep), _)| LoadUnit {
                bytes: unit.bytes,
                parsed: &unit.parsed,
                keep: Some(keep.as_slice()),
            })
            .collect();
        let lib_refs: Vec<&Path> = self.shared_libs.iter().map(PathBuf::as_path).collect();
        ElfModule::load_units_ext(&units, &lib_refs, custom_symbols, patchable)
    }

    pub fn run(&self, module: &ElfModule, idx: usize) -> TestOutcome {
        let case = &self.tests[idx];
        let sym_name = &self.test_symbols[idx];
        let started = Instant::now();
        let result = match module.symbol_addr(sym_name) {
            Some(addr) => {
                let entry: extern "C-unwind" fn() = unsafe { std::mem::transmute::<usize, extern "C-unwind" fn()>(addr) };
                catch_jit_call(entry)
            }
            None => Err(format!("test symbol {} was not loaded", sym_name)),
        };
        judge(case, result, started)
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
    symbol_to_tests: BTreeMap<String, Vec<usize>>,
    last_passed: Vec<bool>,
}

impl<'a> ElfTestSession<'a> {
    pub fn new(
        objects: &[(&str, &'a [u8])],
        archives: &[(&str, &'a [u8])],
        shared_libs: &[PathBuf],
        custom_symbols: &BTreeMap<String, usize>,
    ) -> Result<ElfTestSession<'a>, JitError> {
        let suite = ElfTestSuite::build_with_options(objects, archives, shared_libs)?;
        let all: Vec<usize> = (0..suite.tests().len()).collect();
        let module = suite.load_patchable(&all, custom_symbols)?;
        let mut symbol_to_tests: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for idx in 0..suite.tests().len() {
            for sym in suite.reached_symbols(idx) {
                symbol_to_tests.entry(sym.clone()).or_default().push(idx);
            }
        }
        let last_passed = vec![false; suite.tests().len()];
        Ok(ElfTestSession {
            suite,
            module,
            symbol_to_tests,
            last_passed,
        })
    }

    pub fn suite(&self) -> &ElfTestSuite<'a> {
        &self.suite
    }

    pub fn module(&self) -> &ElfModule {
        &self.module
    }

    pub fn run_all(&mut self, filter: Option<&str>) -> Vec<TestOutcome> {
        let mut outcomes = Vec::new();
        for idx in 0..self.suite.tests().len() {
            let name = &self.suite.tests()[idx].name;
            if filter.is_some_and(|needle| !name.contains(needle)) {
                continue;
            }
            let outcome = self.suite.run(&self.module, idx);
            self.last_passed[idx] = outcome.passed;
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
        let mut affected_set: BTreeSet<usize> = BTreeSet::new();
        for sym in changed_symbols {
            if let Some(tests) = self.symbol_to_tests.get(sym) {
                for &idx in tests {
                    affected_set.insert(idx);
                }
            }
        }
        for (idx, &passed) in self.last_passed.iter().enumerate() {
            if !passed {
                affected_set.insert(idx);
            }
        }
        let mut selected = Vec::new();
        let mut total_matching = 0usize;
        for idx in 0..self.suite.tests().len() {
            let name = &self.suite.tests()[idx].name;
            if filter.is_some_and(|needle| !name.contains(needle)) {
                continue;
            }
            total_matching += 1;
            if affected_set.contains(&idx) {
                selected.push(idx);
            }
        }
        let t_run = Instant::now();
        let mut outcomes = Vec::with_capacity(selected.len());
        for &idx in &selected {
            let outcome = self.suite.run(&self.module, idx);
            self.last_passed[idx] = outcome.passed;
            outcomes.push(outcome);
        }
        let run_us = t_run.elapsed().as_secs_f64() * 1e6;
        Ok(HotPatchRunReport {
            patch,
            outcomes,
            affected: selected.len(),
            skipped: total_matching.saturating_sub(selected.len()),
            patch_us,
            run_us,
        })
    }
}
