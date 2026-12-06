use crate::archive::{self, Archive};
use crate::args::{InputKind, Options};
use crate::elf;
use crate::input::{Object, Shared};
use crate::script::{self, ScriptInput};
use crate::{FastMap, FastSet, Files, LinkError};

pub const STRONG_REF: u8 = 1;
pub const WEAK_REF: u8 = 2;
pub const EXPORT: u8 = 4;
pub const DSO_REF: u8 = 8;
pub const WEAK_DEF: u8 = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Undefined,
    Lazy { archive: u32, member: u32 },
    Shared { file: u32, index: u32 },
    Defined { object: u32, index: u32 },
    Synthetic,
}

pub struct Symbol<'a> {
    pub name: &'a [u8],
    pub version: &'a [u8],
    pub state: State,
    pub flags: u8,
}

pub struct Linker<'a> {
    pub options: &'a Options,
    pub files: &'a dyn Files,
    pub names: Vec<String>,
    pub objects: Vec<Object<'a>>,
    pub archives: Vec<Archive<'a>>,
    pub shared: Vec<Shared<'a>>,
    pub symbols: Vec<Symbol<'a>>,
    map: FastMap<(&'a [u8], &'a [u8]), u32>,
    comdat: FastMap<&'a [u8], u32>,
    fetched: FastSet<(u32, u32)>,
    pending: Vec<(u32, u32)>,
    loaded_shared: FastSet<String>,
}

const SCRIPT_DEPTH_MAX: u32 = 8;

pub const SYNTHETIC_NAMES: &[&[u8]] = &[
    b"__ehdr_start",
    b"__executable_start",
    b"_GLOBAL_OFFSET_TABLE_",
    b"_DYNAMIC",
    b"__init_array_start",
    b"__init_array_end",
    b"__fini_array_start",
    b"__fini_array_end",
    b"__preinit_array_start",
    b"__preinit_array_end",
    b"_end",
    b"end",
    b"_etext",
    b"etext",
    b"_edata",
    b"edata",
    b"__bss_start",
    b"__GNU_EH_FRAME_HDR",
    b"__rela_iplt_start",
    b"__rela_iplt_end",
    b"__dso_handle",
    b"_TLS_MODULE_BASE_",
];

fn split_version(name: &[u8]) -> (&[u8], &[u8]) {
    match name.iter().position(|&byte| byte == b'@') {
        Some(at) => {
            let version = &name[at + 1..];
            (&name[..at], version.strip_prefix(b"@").unwrap_or(version))
        }
        None => (name, b""),
    }
}

pub fn c_identifier(name: &[u8]) -> bool {
    !name.is_empty() && !name[0].is_ascii_digit() && name.iter().all(|&byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

impl<'a> Linker<'a> {
    pub fn new(options: &'a Options, files: &'a dyn Files) -> Linker<'a> {
        Linker {
            options,
            files,
            names: Vec::new(),
            objects: Vec::new(),
            archives: Vec::new(),
            shared: Vec::new(),
            symbols: Vec::new(),
            map: FastMap::default(),
            comdat: FastMap::default(),
            fetched: FastSet::default(),
            pending: Vec::new(),
            loaded_shared: FastSet::default(),
        }
    }

    pub fn intern(&mut self, name: &'a [u8], version: &'a [u8]) -> u32 {
        if let Some(&id) = self.map.get(&(name, version)) {
            return id;
        }
        let id = self.symbols.len() as u32;
        self.symbols.push(Symbol {
            name,
            version,
            state: State::Undefined,
            flags: 0,
        });
        self.map.insert((name, version), id);
        id
    }

    pub fn lookup(&self, name: &[u8]) -> Option<u32> {
        self.map.get(&(name, &b""[..])).copied()
    }

    pub fn load(&mut self) -> Result<(), LinkError> {
        let options = self.options;
        for name in &options.undefined {
            let leaked: &'a [u8] = name.as_bytes();
            let id = self.intern(leaked, b"");
            self.reference(id, false);
        }
        for input in &options.inputs {
            match &input.kind {
                InputKind::Path(path) => self.load_path(path, input.as_needed, input.whole_archive, 0)?,
                InputKind::Library(library) => {
                    let path = self.find_library(library, input.static_only, &[])?;
                    self.load_path(&path, input.as_needed, input.whole_archive, 0)?;
                }
            }
        }
        Ok(())
    }

    fn find_library(&self, library: &str, static_only: bool, extra: &[String]) -> Result<String, LinkError> {
        let directories = self.options.search.iter().chain(extra.iter());
        if let Some(exact) = library.strip_prefix(':') {
            for directory in directories {
                let path = format!("{directory}/{exact}");
                if self.files.read(&path).is_some() {
                    return Ok(path);
                }
            }
            return Err(LinkError::Missing(format!("-l{library}")));
        }
        for directory in directories {
            if !static_only {
                let path = format!("{directory}/lib{library}.so");
                if self.files.read(&path).is_some() {
                    return Ok(path);
                }
            }
            let path = format!("{directory}/lib{library}.a");
            if self.files.read(&path).is_some() {
                return Ok(path);
            }
        }
        Err(LinkError::Missing(format!("-l{library}")))
    }

    fn malformed(&self, file: u32, what: &str) -> LinkError {
        LinkError::Malformed {
            file: self.names[file as usize].clone(),
            what: what.to_string(),
        }
    }

    fn load_path(&mut self, path: &str, as_needed: bool, whole_archive: bool, depth: u32) -> Result<(), LinkError> {
        let files = self.files;
        let bytes: &'a [u8] = files.read(path).ok_or_else(|| LinkError::Missing(path.to_string()))?;
        let file = self.names.len() as u32;
        self.names.push(path.to_string());
        if elf::is_elf(bytes) {
            let header = elf::header(bytes).map_err(|what| self.malformed(file, what))?;
            if header.kind == elf::ET_DYN {
                if self.loaded_shared.insert(path.to_string()) {
                    let shared = Shared::parse(path, bytes, as_needed).map_err(|what| self.malformed(file, what))?;
                    self.add_shared(shared);
                }
            } else {
                let object = Object::parse(file, bytes).map_err(|what| self.malformed(file, what))?;
                self.add_object(object)?;
            }
        } else if archive::is_archive(bytes) {
            let archive = Archive::parse(file, bytes).map_err(|what| self.malformed(file, what))?;
            self.add_archive(archive, whole_archive)?;
        } else if archive::is_thin(bytes) {
            return Err(LinkError::Unsupported(format!("thin archive {path}")));
        } else {
            if depth == SCRIPT_DEPTH_MAX {
                return Err(LinkError::Usage(format!("linker scripts nested deeper than {SCRIPT_DEPTH_MAX}")));
            }
            let script = script::parse(bytes).map_err(|what| match what.starts_with("unsupported") {
                true => LinkError::Unsupported(format!("{path}: {what}")),
                false => self.malformed(file, &what),
            })?;
            for item in &script.items {
                let resolved = match &item.input {
                    ScriptInput::Path(name) => self.script_path(name, &script.search)?,
                    ScriptInput::Library(library) => self.find_library(library, false, &script.search)?,
                };
                self.load_path(&resolved, as_needed || item.as_needed, whole_archive, depth + 1)?;
            }
        }
        self.drain()
    }

    fn script_path(&self, name: &str, extra: &[String]) -> Result<String, LinkError> {
        if self.files.read(name).is_some() {
            return Ok(name.to_string());
        }
        if !name.starts_with('/') {
            for directory in self.options.search.iter().chain(extra.iter()) {
                let path = format!("{directory}/{name}");
                if self.files.read(&path).is_some() {
                    return Ok(path);
                }
            }
        }
        Err(LinkError::Missing(name.to_string()))
    }

    fn add_archive(&mut self, archive: Archive<'a>, whole: bool) -> Result<(), LinkError> {
        let index = self.archives.len() as u32;
        let file = archive.file;
        if whole || !archive.has_index {
            let members = archive.object_members().map_err(|what| self.malformed(file, what))?;
            self.archives.push(archive);
            for member in members {
                if whole {
                    self.fetch(index, member);
                } else {
                    self.index_member(index, member)?;
                }
            }
            return Ok(());
        }
        let symbols = self.archives_slot(archive);
        for (name, member) in symbols {
            let id = self.intern(name, b"");
            self.offer_lazy(id, index, member);
        }
        Ok(())
    }

    fn archives_slot(&mut self, mut archive: Archive<'a>) -> Vec<(&'a [u8], u32)> {
        let symbols = std::mem::take(&mut archive.symbols);
        self.archives.push(archive);
        symbols
    }

    fn index_member(&mut self, archive: u32, member: u32) -> Result<(), LinkError> {
        let file = self.archives[archive as usize].file;
        let entry = self.archives[archive as usize]
            .member_at(member as usize)
            .map_err(|what| self.malformed(file, what))?;
        let object = Object::parse(file, entry.data).map_err(|what| self.malformed(file, what))?;
        for index in object.first_global..object.symbol_count() {
            let sym = object.symbol(index);
            if sym.shndx == elf::SHN_UNDEF {
                continue;
            }
            let name = object.symbol_name(&sym);
            let id = self.intern(name, b"");
            self.offer_lazy(id, archive, member);
        }
        Ok(())
    }

    fn fetch(&mut self, archive: u32, member: u32) {
        if self.fetched.insert((archive, member)) {
            self.pending.push((archive, member));
        }
    }

    fn drain(&mut self) -> Result<(), LinkError> {
        let mut next = 0;
        while next < self.pending.len() {
            let (archive, member) = self.pending[next];
            next += 1;
            let parent = self.archives[archive as usize].file;
            let entry = self.archives[archive as usize]
                .member_at(member as usize)
                .map_err(|what| self.malformed(parent, what))?;
            if !elf::is_elf(entry.data) {
                continue;
            }
            let file = self.names.len() as u32;
            self.names
                .push(format!("{}({})", self.names[parent as usize], String::from_utf8_lossy(entry.name)));
            let object = Object::parse(file, entry.data).map_err(|what| self.malformed(file, what))?;
            self.add_object(object)?;
        }
        self.pending.clear();
        Ok(())
    }

    fn add_object(&mut self, mut object: Object<'a>) -> Result<(), LinkError> {
        let index = self.objects.len() as u32;
        for section in 0..object.sections.len() as u32 {
            if object.sections[section as usize].kind != elf::SHT_GROUP {
                continue;
            }
            let data = object.data(section);
            if data.len() < 4 || data.len() % 4 != 0 {
                return Err(self.malformed(object.file, "group section size"));
            }
            if elf::u32_at(data, 0) & elf::GRP_COMDAT == 0 {
                continue;
            }
            let signature_index = object.sections[section as usize].info;
            if signature_index >= object.symbol_count() {
                return Err(self.malformed(object.file, "group signature index out of range"));
            }
            let signature = object.symbol_name(&object.symbol(signature_index));
            if self.comdat.contains_key(signature) {
                for at in (4..data.len()).step_by(4) {
                    let member = elf::u32_at(data, at) as usize;
                    if member >= object.sections.len() {
                        return Err(self.malformed(object.file, "group member index out of range"));
                    }
                    object.state[member] = crate::input::STATE_DISCARDED;
                }
            } else {
                self.comdat.insert(signature, index);
            }
        }
        let count = object.symbol_count();
        let mut globals = Vec::with_capacity((count - object.first_global) as usize);
        for symbol in object.first_global..count {
            let sym = object.symbol(symbol);
            let name = object.symbol_name(&sym);
            let undefined =
                sym.shndx == elf::SHN_UNDEF || (sym.regular() && object.state[sym.shndx as usize] == crate::input::STATE_DISCARDED);
            if sym.binding() == elf::STB_LOCAL {
                globals.push(u32::MAX);
                continue;
            }
            if undefined {
                let (base, version) = split_version(name);
                let id = self.intern(base, version);
                globals.push(id);
                self.reference(id, sym.weak());
            } else if sym.shndx == elf::SHN_COMMON {
                return Err(LinkError::Unsupported(format!("common symbol {}", String::from_utf8_lossy(name))));
            } else {
                let id = self.intern(name, b"");
                globals.push(id);
                self.define(id, index, symbol, sym.weak())?;
            }
        }
        object.globals = globals;
        self.objects.push(object);
        Ok(())
    }

    fn add_shared(&mut self, shared: Shared<'a>) {
        let file = self.shared.len() as u32;
        let dynstr = shared.dynstr;
        let count = shared.symbol_count();
        self.shared.push(shared);
        for index in 1..count {
            let shared = &self.shared[file as usize];
            let sym = shared.symbol(index);
            if sym.binding() == elf::STB_LOCAL {
                continue;
            }
            let Some(name) = elf::cstr(dynstr, sym.name as usize) else {
                continue;
            };
            if sym.shndx == elf::SHN_UNDEF {
                let id = self.intern(name, b"");
                let symbol = &mut self.symbols[id as usize];
                symbol.flags |= DSO_REF;
                if matches!(symbol.state, State::Defined { .. }) {
                    symbol.flags |= EXPORT;
                }
                continue;
            }
            let version = shared.version(index);
            let version_name = shared.version_name(version);
            let version_index = version & elf::VERSYM_INDEX;
            if version_index == 0 {
                continue;
            }
            if version & elf::VERSYM_HIDDEN == 0 {
                let id = self.intern(name, b"");
                self.offer_shared(id, file, index);
            }
            if version_index > elf::VERSION_BASE {
                let id = self.intern(name, version_name);
                self.offer_shared(id, file, index);
            }
        }
    }

    fn reference(&mut self, id: u32, weak: bool) {
        let symbol = &mut self.symbols[id as usize];
        symbol.flags |= if weak { WEAK_REF } else { STRONG_REF };
        let state = symbol.state;
        match state {
            State::Lazy { archive, member } if !weak => self.fetch(archive, member),
            State::Shared { file, .. } if !weak => self.shared[file as usize].needed = true,
            _ => {}
        }
    }

    fn define(&mut self, id: u32, object: u32, index: u32, weak: bool) -> Result<(), LinkError> {
        let state = self.symbols[id as usize].state;
        let existing_weak = self.symbols[id as usize].flags & WEAK_DEF != 0;
        let replace = match state {
            State::Undefined | State::Lazy { .. } | State::Synthetic => true,
            State::Shared { .. } => {
                self.symbols[id as usize].flags |= EXPORT;
                true
            }
            State::Defined { object: first, .. } => {
                if existing_weak && !weak {
                    true
                } else if !existing_weak && !weak {
                    let name = String::from_utf8_lossy(self.symbols[id as usize].name).into_owned();
                    let first = self.names[self.objects[first as usize].file as usize].clone();
                    let second = self.names[self.names.len() - 1].clone();
                    return Err(LinkError::Duplicate(format!("{name} in {first} and {second}")));
                } else {
                    false
                }
            }
        };
        let symbol = &mut self.symbols[id as usize];
        if replace {
            symbol.state = State::Defined { object, index };
            symbol.flags = (symbol.flags & !WEAK_DEF) | if weak { WEAK_DEF } else { 0 };
        }
        Ok(())
    }

    fn offer_lazy(&mut self, id: u32, archive: u32, member: u32) {
        let symbol = &mut self.symbols[id as usize];
        if symbol.state != State::Undefined {
            return;
        }
        if symbol.flags & STRONG_REF != 0 {
            self.fetch(archive, member);
        } else {
            self.symbols[id as usize].state = State::Lazy { archive, member };
        }
    }

    fn offer_shared(&mut self, id: u32, file: u32, index: u32) {
        let symbol = &mut self.symbols[id as usize];
        match symbol.state {
            State::Undefined => {
                symbol.state = State::Shared { file, index };
                if symbol.flags & STRONG_REF != 0 {
                    self.shared[file as usize].needed = true;
                }
            }
            State::Lazy { .. } => {
                if symbol.flags & STRONG_REF != 0 {
                    symbol.state = State::Shared { file, index };
                    self.shared[file as usize].needed = true;
                }
            }
            State::Defined { .. } => symbol.flags |= EXPORT,
            _ => {}
        }
    }

    pub fn define_synthetic(&mut self) {
        let mut wanted: Vec<&'a [u8]> = Vec::new();
        for symbol in &self.symbols {
            if matches!(symbol.state, State::Undefined | State::Lazy { .. })
                && symbol.version.is_empty()
                && let Some(name) = symbol
                    .name
                    .strip_prefix(b"__start_")
                    .or_else(|| symbol.name.strip_prefix(b"__stop_"))
                && c_identifier(name)
            {
                wanted.push(name);
            }
        }
        wanted.sort_unstable();
        wanted.dedup();
        let mut section_names: FastSet<&'a [u8]> = FastSet::default();
        if !wanted.is_empty() {
            let found = crate::par::map(self.objects.len(), |object_index| {
                let object = &self.objects[object_index];
                let mut found: Vec<&'a [u8]> = Vec::new();
                for index in 0..object.sections.len() as u32 {
                    if object.sections[index as usize].flags & elf::SHF_ALLOC == 0 {
                        continue;
                    }
                    if let Some(&name) = wanted.iter().find(|name| object.name_is(index, name)) {
                        found.push(name);
                    }
                }
                found
            });
            section_names.extend(found.into_iter().flatten());
        }
        for symbol in &mut self.symbols {
            if !matches!(symbol.state, State::Undefined | State::Lazy { .. }) || !symbol.version.is_empty() {
                continue;
            }
            let bounded = symbol
                .name
                .strip_prefix(b"__start_")
                .or_else(|| symbol.name.strip_prefix(b"__stop_"));
            if SYNTHETIC_NAMES.contains(&symbol.name) || bounded.is_some_and(|name| section_names.contains(name)) {
                symbol.state = State::Synthetic;
            }
        }
    }
}
