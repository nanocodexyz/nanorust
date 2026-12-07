use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io;
use std::path::Path;
use std::time::Instant;

use nanorust_backend::{OptLevel, Target};
use nanorust_fncache::{Key, KeyContext, Keyer, SALT_BYTES, digest};
use nanorust_ir::{DataInit, FuncId, Module, SymbolRef, Type};

use crate::archive::{self, Archive};
use crate::eh::catch_jit_call;
use crate::elf::{
    ELF_MAGIC, ElfModule, LoadUnit, ParsedObject, SHN_COMMON, SHN_UNDEF, SHT_NOBITS, STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC, parse_elf,
};
use crate::{Engine, JitError};

pub const CACHE_HEADER: &str = "nanorust-jit-test-cache v1";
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
}

impl HashCache {
    pub fn parse(text: &str) -> HashCache {
        let mut lines = text.lines();
        if lines.next() != Some(CACHE_HEADER) {
            return HashCache::default();
        }
        let mut entries = BTreeMap::new();
        for line in lines {
            let mut parts = line.splitn(3, ' ');
            let (Some(hash), Some(verdict), Some(name)) = (parts.next(), parts.next(), parts.next()) else {
                continue;
            };
            entries.insert(name.to_string(), (hash.to_string(), verdict == "pass"));
        }
        HashCache { entries }
    }

    pub fn render(&self) -> String {
        let mut out = String::with_capacity(64 + self.entries.len() * 64);
        out.push_str(CACHE_HEADER);
        out.push('\n');
        for (name, (hash, passed)) in &self.entries {
            out.push_str(hash);
            out.push_str(if *passed { " pass " } else { " fail " });
            out.push_str(name);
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
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

fn combine(name: &str, mut keys: Vec<Key>, mut leaves: Vec<String>) -> Key {
    keys.sort_unstable();
    leaves.sort_unstable();
    leaves.dedup();
    let mut buf = Vec::with_capacity(name.len() + keys.len() * 16 + leaves.len() * 32);
    buf.extend_from_slice(name.as_bytes());
    buf.push(0);
    for key in &keys {
        buf.extend_from_slice(&key.to_bytes());
    }
    for leaf in &leaves {
        buf.extend_from_slice(leaf.as_bytes());
        buf.push(0);
    }
    digest(&buf)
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
                    None => leaves.push(ir_symbol_name(module, node).to_string()),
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

#[derive(Clone)]
enum Edge {
    Node(Node),
    Leaf(String),
}

struct Unit<'a> {
    bytes: &'a [u8],
    parsed: ParsedObject,
    relas_by_section: Vec<Vec<usize>>,
    eh_extra: BTreeMap<usize, Vec<usize>>,
}

impl<'a> Unit<'a> {
    fn new(bytes: &'a [u8]) -> Result<Unit<'a>, JitError> {
        let parsed = parse_elf(bytes)?;
        let mut relas_by_section = vec![Vec::new(); parsed.sections.len()];
        for (idx, rela) in parsed.relas.iter().enumerate() {
            if let Some(list) = relas_by_section.get_mut(rela.target_section) {
                list.push(idx);
            }
        }
        for list in &mut relas_by_section {
            list.sort_by_key(|&idx| parsed.relas[idx].offset);
        }
        let mut unit = Unit {
            bytes,
            parsed,
            relas_by_section,
            eh_extra: BTreeMap::new(),
        };
        unit.index_eh_frames();
        Ok(unit)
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

    fn index_eh_frames(&mut self) {
        for sec in 0..self.parsed.sections.len() {
            if !self.parsed.sections[sec].is_eh_frame {
                continue;
            }
            let data = self.section_bytes(sec);
            let relas = &self.relas_by_section[sec];
            let mut records: Vec<(usize, usize, bool)> = Vec::new();
            let mut at = 0usize;
            while at + 8 <= data.len() {
                let len = u32::from_le_bytes(data[at..at + 4].try_into().expect("eh length"));
                if len == 0 || len == EH_LENGTH_64 {
                    break;
                }
                let end = at + 4 + len as usize;
                let id = u32::from_le_bytes(data[at + 4..at + 8].try_into().expect("eh id"));
                records.push((at, end.min(data.len()), id == EH_CIE_ID));
                at = end;
            }
            let record_of = |offset: usize| records.iter().position(|&(start, end, _)| offset >= start && offset < end);
            let mut cie_relas: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
            let mut fde_relas: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
            for &rela_idx in relas {
                let offset = self.parsed.relas[rela_idx].offset;
                let Some(record) = record_of(offset) else { continue };
                let start = records[record].0;
                if records[record].2 {
                    cie_relas.entry(start).or_default().push(rela_idx);
                } else {
                    fde_relas.entry(record).or_default().push(rela_idx);
                }
            }
            for (record, list) in fde_relas {
                let (start, _, _) = records[record];
                let Some(&owner_rela) = list
                    .iter()
                    .find(|&&idx| self.parsed.relas[idx].offset == start + EH_PC_BEGIN_OFFSET)
                else {
                    continue;
                };
                let Some(owner) = self.symbol_section(self.parsed.relas[owner_rela].sym_idx) else {
                    continue;
                };
                let pointer = u32::from_le_bytes(data[start + 4..start + 8].try_into().expect("cie pointer")) as usize;
                let cie_start = (start + 4).wrapping_sub(pointer);
                let extra = self.eh_extra.entry(owner).or_default();
                extra.extend(list.iter().copied().filter(|&idx| idx != owner_rela));
                if let Some(cie) = cie_relas.get(&cie_start) {
                    extra.extend(cie.iter().copied());
                }
            }
        }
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
    archives: Vec<Archive<'a>>,
    pulled: BTreeMap<(usize, usize), Option<usize>>,
    defs: BTreeMap<String, Def>,
    edges: BTreeMap<Node, Vec<Edge>>,
    content: BTreeMap<Node, Key>,
    own: BTreeMap<Node, Key>,
    tests: Vec<TestCase>,
    reached: Vec<Vec<Node>>,
}

impl<'a> ElfTestSuite<'a> {
    pub fn build(objects: &[&'a [u8]], archives: &[&'a [u8]]) -> Result<ElfTestSuite<'a>, JitError> {
        let mut suite = ElfTestSuite {
            units: Vec::with_capacity(objects.len()),
            archives: Vec::with_capacity(archives.len()),
            pulled: BTreeMap::new(),
            defs: BTreeMap::new(),
            edges: BTreeMap::new(),
            content: BTreeMap::new(),
            own: BTreeMap::new(),
            tests: Vec::new(),
            reached: Vec::new(),
        };
        for bytes in objects {
            suite.units.push(Unit::new(bytes)?);
            suite.register_defs(suite.units.len() - 1);
        }
        for bytes in archives {
            let mut parsed = archive::parse_archive_indexed(bytes)?;
            if !parsed.indexed {
                let mut index = BTreeMap::new();
                for (member_idx, member) in parsed.members.iter().enumerate() {
                    if !member.bytes.starts_with(&ELF_MAGIC) {
                        continue;
                    }
                    let object = parse_elf(member.bytes)?;
                    for sym in &object.symbols {
                        if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && sym.shndx != SHN_UNDEF && !sym.name.is_empty() {
                            index.entry(sym.name.clone()).or_insert(member_idx);
                        }
                    }
                }
                parsed.index = index;
                parsed.indexed = true;
            }
            suite.archives.push(parsed);
        }
        let mut roots: Vec<(String, Node)> = Vec::new();
        for (unit_idx, unit) in suite.units.iter().enumerate().take(objects.len()) {
            for sym in &unit.parsed.symbols {
                if sym.bind == STB_GLOBAL
                    && sym.kind == STT_FUNC
                    && is_test_name(&sym.name)
                    && sym.shndx != SHN_UNDEF
                    && sym.shndx < SHN_LORESERVE
                {
                    roots.push((sym.name.clone(), (unit_idx as u32, sym.shndx)));
                }
            }
        }
        roots.sort();
        roots.dedup_by(|a, b| a.0 == b.0);
        for (name, root) in roots {
            let (reach, nodes) = suite.reach(&name, root)?;
            suite.tests.push(TestCase {
                should_panic: expects_panic(&name),
                name,
                reach,
                reached: nodes.len(),
            });
            suite.reached.push(nodes);
        }
        Ok(suite)
    }

    pub fn tests(&self) -> &[TestCase] {
        &self.tests
    }

    pub fn stats(&self) -> ElfSuiteStats {
        ElfSuiteStats {
            units: self.units.len(),
            members_pulled: self.pulled.values().filter(|unit| unit.is_some()).count(),
            sections_keyed: self.own.len(),
        }
    }

    fn register_defs(&mut self, unit_idx: usize) {
        let unit = &self.units[unit_idx];
        for sym in &unit.parsed.symbols {
            if !matches!(sym.bind, STB_GLOBAL | STB_WEAK) || sym.name.is_empty() {
                continue;
            }
            if sym.shndx == SHN_UNDEF || sym.shndx >= SHN_LORESERVE {
                continue;
            }
            let strong = sym.bind == STB_GLOBAL;
            let def = Def {
                node: (unit_idx as u32, sym.shndx),
                strong,
            };
            match self.defs.get(&sym.name) {
                Some(existing) if existing.strong || !strong => {}
                _ => {
                    self.defs.insert(sym.name.clone(), def);
                }
            }
        }
    }

    fn resolve(&mut self, name: &str) -> Result<Option<Node>, JitError> {
        if let Some(def) = self.defs.get(name) {
            return Ok(Some(def.node));
        }
        for archive_idx in 0..self.archives.len() {
            let Some(&member_idx) = self.archives[archive_idx].index.get(name) else {
                continue;
            };
            if self.pulled.contains_key(&(archive_idx, member_idx)) {
                continue;
            }
            let bytes = self.archives[archive_idx].members[member_idx].bytes;
            if !bytes.starts_with(&ELF_MAGIC) {
                self.pulled.insert((archive_idx, member_idx), None);
                continue;
            }
            self.units.push(Unit::new(bytes)?);
            let unit_idx = self.units.len() - 1;
            self.pulled.insert((archive_idx, member_idx), Some(unit_idx));
            self.register_defs(unit_idx);
            if let Some(def) = self.defs.get(name) {
                return Ok(Some(def.node));
            }
        }
        Ok(None)
    }

    fn node_edges(&mut self, node: Node) -> Result<Vec<Edge>, JitError> {
        if let Some(edges) = self.edges.get(&node) {
            return Ok(edges.clone());
        }
        let unit_idx = node.0 as usize;
        let sec = node.1 as usize;
        let mut targets: Vec<(String, Option<usize>, bool)> = Vec::new();
        {
            let unit = &self.units[unit_idx];
            let extra = unit.eh_extra.get(&sec).map(Vec::as_slice).unwrap_or(&[]);
            for &rela_idx in unit.relas_by_section.get(sec).map(Vec::as_slice).unwrap_or(&[]).iter().chain(extra) {
                let rela = &unit.parsed.relas[rela_idx];
                let Some(sym) = unit.parsed.symbols.get(rela.sym_idx) else {
                    continue;
                };
                let local_sec = unit.symbol_section(rela.sym_idx);
                let global = sym.bind != STB_LOCAL && !sym.name.is_empty();
                if sym.shndx == SHN_COMMON {
                    targets.push((sym.name.clone(), None, false));
                } else if global {
                    targets.push((sym.name.clone(), local_sec, true));
                } else if let Some(local) = local_sec {
                    targets.push((String::new(), Some(local), false));
                }
            }
        }
        let mut edges = Vec::with_capacity(targets.len());
        for (name, local, global) in targets {
            if global {
                match self.resolve(&name)? {
                    Some(target) => edges.push(Edge::Node(target)),
                    None => match local {
                        Some(local) => edges.push(Edge::Node((node.0, local as u32))),
                        None => edges.push(Edge::Leaf(name)),
                    },
                }
            } else if let Some(local) = local {
                if self.units[unit_idx].parsed.sections.get(local).is_some_and(|s| s.group.is_some()) {
                    edges.push(Edge::Node((node.0, local as u32)));
                }
            } else {
                edges.push(Edge::Leaf(name));
            }
        }
        self.edges.insert(node, edges.clone());
        Ok(edges)
    }

    fn content_key(&mut self, node: Node) -> Key {
        if let Some(&key) = self.content.get(&node) {
            return key;
        }
        let unit = &self.units[node.0 as usize];
        let section = &unit.parsed.sections[node.1 as usize];
        let mut buf = Vec::with_capacity(section.size + 32);
        buf.extend_from_slice(&section.flags.to_le_bytes());
        buf.extend_from_slice(&section.kind.to_le_bytes());
        buf.extend_from_slice(&(section.align as u64).to_le_bytes());
        buf.extend_from_slice(&(section.size as u64).to_le_bytes());
        buf.extend_from_slice(unit.section_bytes(node.1 as usize));
        let key = digest(&buf);
        self.content.insert(node, key);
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
        if let Some(&key) = self.own.get(&node) {
            return key;
        }
        if self.is_merge(node) {
            let flags = self.units[node.0 as usize].parsed.sections[node.1 as usize].flags;
            let mut buf = b"merge".to_vec();
            buf.extend_from_slice(&flags.to_le_bytes());
            let key = digest(&buf);
            self.own.insert(node, key);
            return key;
        }
        let mut buf = Vec::new();
        buf.extend_from_slice(&self.content_key(node).to_bytes());
        let relas = self.units[node.0 as usize].relas_by_section[node.1 as usize].clone();
        for rela_idx in relas {
            let (offset, r_type, addend, sym_idx) = {
                let rela = &self.units[node.0 as usize].parsed.relas[rela_idx];
                (rela.offset, rela.r_type, rela.addend, rela.sym_idx)
            };
            buf.extend_from_slice(&(offset as u64).to_le_bytes());
            buf.extend_from_slice(&r_type.to_le_bytes());
            let unit = &self.units[node.0 as usize];
            let Some(sym) = unit.parsed.symbols.get(sym_idx) else { continue };
            let local = unit.symbol_section(sym_idx);
            if sym.bind != STB_LOCAL && !sym.name.is_empty() {
                buf.extend_from_slice(&addend.to_le_bytes());
                buf.push(b'G');
                buf.extend_from_slice(sym.name.as_bytes());
                buf.push(0);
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
                        buf.push(b'E');
                        buf.extend_from_slice(&(element.len() as u64).to_le_bytes());
                        buf.extend_from_slice(element);
                    }
                    None => {
                        buf.extend_from_slice(&addend.to_le_bytes());
                        buf.push(b'L');
                        buf.extend_from_slice(&sym.value.to_le_bytes());
                        let key = self.content_key(target);
                        buf.extend_from_slice(&key.to_bytes());
                    }
                }
            } else {
                buf.extend_from_slice(&addend.to_le_bytes());
                buf.push(b'A');
                buf.extend_from_slice(&sym.value.to_le_bytes());
            }
        }
        let key = digest(&buf);
        self.own.insert(node, key);
        key
    }

    fn reach(&mut self, name: &str, root: Node) -> Result<(Key, Vec<Node>), JitError> {
        let mut seen: BTreeSet<Node> = BTreeSet::from([root]);
        let mut queue = VecDeque::from([root]);
        let mut keys = Vec::new();
        let mut leaves = Vec::new();
        while let Some(node) = queue.pop_front() {
            keys.push(self.own_key(node));
            for edge in self.node_edges(node)? {
                match edge {
                    Edge::Node(next) => {
                        if seen.insert(next) {
                            queue.push_back(next);
                        }
                    }
                    Edge::Leaf(leaf) => leaves.push(leaf),
                }
            }
        }
        Ok((combine(name, keys, leaves), seen.into_iter().collect()))
    }

    pub fn load(&self, selected: &[usize], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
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
        ElfModule::load_units(&units, custom_symbols)
    }

    pub fn run(&self, module: &ElfModule, idx: usize) -> TestOutcome {
        let case = &self.tests[idx];
        let started = Instant::now();
        let result = match module.symbol_addr(&case.name) {
            Some(addr) => {
                let entry: extern "C-unwind" fn() = unsafe { std::mem::transmute::<usize, extern "C-unwind" fn()>(addr) };
                catch_jit_call(entry)
            }
            None => Err(format!("test symbol {} was not loaded", case.name)),
        };
        judge(case, result, started)
    }
}
