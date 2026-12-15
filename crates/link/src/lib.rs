mod archive;
mod args;
mod ehframe;
mod elf;
mod fnid;
mod gc;
mod icf;
mod image;
mod input;
mod load;
mod merge;
mod par;
mod patch;
mod resolve;
mod script;
mod state;
mod version;

pub use image::build_id_holds;
pub use patch::{DeltaPatch, patch_delta, state_path};
pub use state::IDENTITY_BYTES;

pub use args::{Icf, Machine, Options};
pub use load::{Loaded, load_objects, load_objects_from, redirect};

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::{BuildHasherDefault, Hasher};

pub trait Files: Sync {
    fn read(&self, path: &str) -> Option<&[u8]>;

    fn exists(&self, path: &str) -> bool {
        self.identity(path).is_some() || self.read(path).is_some()
    }

    fn prefix(&self, path: &str, bytes: usize) -> Option<Vec<u8>> {
        self.read(path).map(|all| all[..all.len().min(bytes)].to_vec())
    }

    fn identity(&self, _path: &str) -> Option<[u64; 3]> {
        None
    }
}

pub trait OutputSink: Sync {
    fn write_at(&self, offset: u64, bytes: &[u8]) -> Result<(), String>;
}

pub trait OutputFile {
    fn buffer(&mut self, path: &str, bytes: u64) -> Result<&mut [u8], String>;

    fn wants_incremental(&self) -> bool {
        true
    }

    fn create_stream(&mut self, _path: &str, _bytes: u64) -> Result<Option<&dyn OutputSink>, String> {
        Ok(None)
    }

    fn existing(&mut self, _path: &str, _bytes: u64) -> Option<&mut [u8]> {
        None
    }

    fn state_path(&self, path: &str) -> String {
        patch::state_path(path)
    }

    fn identity(&self, _path: &str) -> Option<[u64; 3]> {
        None
    }
}

pub struct MemoryOutput {
    pub bytes: Vec<u8>,
}

impl OutputFile for MemoryOutput {
    fn buffer(&mut self, _path: &str, bytes: u64) -> Result<&mut [u8], String> {
        self.bytes = vec![0; bytes as usize];
        Ok(&mut self.bytes)
    }
}

#[derive(Debug)]
pub enum LinkError {
    Unsupported(String),
    Usage(String),
    Malformed { file: String, what: String },
    Missing(String),
    Undefined(Vec<String>),
    Duplicate(String),
    Overflow(String),
    Output(String),
}

impl fmt::Display for LinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LinkError::Unsupported(what) => write!(f, "unsupported: {what}"),
            LinkError::Usage(what) => write!(f, "usage: {what}"),
            LinkError::Malformed { file, what } => write!(f, "{file}: {what}"),
            LinkError::Missing(what) => write!(f, "cannot find {what}"),
            LinkError::Undefined(names) => write!(f, "undefined symbols: {}", names.join(", ")),
            LinkError::Duplicate(what) => write!(f, "duplicate symbol {what}"),
            LinkError::Overflow(what) => write!(f, "{what}"),
            LinkError::Output(what) => write!(f, "output: {what}"),
        }
    }
}

impl std::error::Error for LinkError {}

#[derive(Default)]
pub struct FastHasher(u64);

const HASH_MULTIPLIER: u64 = 0x51_7c_c1_b7_27_22_0a_95;

impl Hasher for FastHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        let mut hash = self.0;
        let tail = if bytes.len() >= 32 {
            let (blocks, rest) = bytes.as_chunks::<32>();
            let mut h0 = hash;
            let mut h1 = hash ^ 0x9e37_79b9_7f4a_7c15;
            let mut h2 = hash ^ 0xc2b2_ae3d_27d4_eb4f;
            let mut h3 = hash ^ 0x1656_67b1_9e37_79f9;
            for block in blocks {
                let w0 = u64::from_le_bytes([block[0], block[1], block[2], block[3], block[4], block[5], block[6], block[7]]);
                let w1 = u64::from_le_bytes([block[8], block[9], block[10], block[11], block[12], block[13], block[14], block[15]]);
                let w2 = u64::from_le_bytes([
                    block[16], block[17], block[18], block[19], block[20], block[21], block[22], block[23],
                ]);
                let w3 = u64::from_le_bytes([
                    block[24], block[25], block[26], block[27], block[28], block[29], block[30], block[31],
                ]);
                h0 = (h0.rotate_left(5) ^ w0).wrapping_mul(HASH_MULTIPLIER);
                h1 = (h1.rotate_left(5) ^ w1).wrapping_mul(HASH_MULTIPLIER);
                h2 = (h2.rotate_left(5) ^ w2).wrapping_mul(HASH_MULTIPLIER);
                h3 = (h3.rotate_left(5) ^ w3).wrapping_mul(HASH_MULTIPLIER);
            }
            hash = (h0.rotate_left(7) ^ h1.rotate_left(13) ^ h2.rotate_left(19) ^ h3.rotate_left(29)).wrapping_mul(HASH_MULTIPLIER);
            rest
        } else {
            bytes
        };
        let (chunks, rest) = tail.as_chunks::<8>();
        for chunk in chunks {
            hash = (hash.rotate_left(5) ^ u64::from_le_bytes(*chunk)).wrapping_mul(HASH_MULTIPLIER);
        }
        if !rest.is_empty() {
            let mut word = [0u8; 8];
            word[..rest.len()].copy_from_slice(rest);
            hash = (hash.rotate_left(5) ^ u64::from_le_bytes(word)).wrapping_mul(HASH_MULTIPLIER);
        }
        self.0 = hash;
    }

    fn write_u8(&mut self, value: u8) {
        self.0 = (self.0.rotate_left(5) ^ value as u64).wrapping_mul(HASH_MULTIPLIER);
    }

    fn write_u32(&mut self, value: u32) {
        self.0 = (self.0.rotate_left(5) ^ value as u64).wrapping_mul(HASH_MULTIPLIER);
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(HASH_MULTIPLIER);
    }

    fn write_usize(&mut self, value: usize) {
        self.0 = (self.0.rotate_left(5) ^ value as u64).wrapping_mul(HASH_MULTIPLIER);
    }
}

pub type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;
pub type FastSet<K> = HashSet<K, BuildHasherDefault<FastHasher>>;

pub enum Outcome {
    Version,
    Linked {
        path: String,
        bytes: u64,
        state: Vec<u8>,
    },
    Patched {
        path: String,
        changed: usize,
        written: u64,
        rehashed: u64,
        state: Vec<(u64, Vec<u8>)>,
    },
}

fn mark_exports(linker: &mut resolve::Linker, files: &dyn Files) -> Result<(), LinkError> {
    let script = match &linker.options.version_script {
        Some(path) => {
            let text = files.read(path).ok_or_else(|| LinkError::Missing(path.clone()))?;
            Some(version::parse(text).map_err(|what| match what.starts_with("unsupported") {
                true => LinkError::Unsupported(what),
                false => LinkError::Malformed { file: path.clone(), what },
            })?)
        }
        None => None,
    };
    let extra = &linker.options.export_dynamic_symbols;
    let export_all = linker.options.shared || linker.options.export_dynamic;
    let objects = &linker.objects;
    let script_ref = script.as_ref();
    const CHUNK: usize = 1 << 13;
    let mut slices: Vec<&mut [resolve::Symbol<'_>]> = linker.symbols.chunks_mut(CHUNK).collect();
    par::for_each_mut(&mut slices, |_, chunk| {
        for symbol in chunk.iter_mut() {
            let resolve::State::Defined { object, index: at } = symbol.state else {
                continue;
            };
            let sym = objects[object as usize].symbol(at);
            let visible = sym.visibility() == elf::STV_DEFAULT || sym.visibility() == elf::STV_PROTECTED;
            let from_script = match script_ref {
                Some(script) => script.exports(symbol.name),
                None => export_all,
            };
            let from_flag = extra.iter().any(|pattern| version::matches(pattern, symbol.name));
            let wanted = visible && symbol.version.is_empty() && (from_script || from_flag);
            if wanted {
                symbol.flags |= resolve::EXPORT;
            } else {
                symbol.flags &= !resolve::EXPORT;
            }
        }
    });
    Ok(())
}

pub fn link(
    arguments: &[String],
    files: &dyn Files,
    output: &mut dyn OutputFile,
    mark: &mut dyn FnMut(&'static str),
    notes: &mut Vec<String>,
) -> Result<Outcome, LinkError> {
    let mut options = args::parse(arguments, files)?;
    if options.print_version {
        return Ok(Outcome::Version);
    }
    if !options.pie && !options.shared {
        return Err(LinkError::Unsupported("non-PIE executable".to_string()));
    }
    if options.machine.is_some_and(|machine| machine != Machine::X86_64) {
        return Err(LinkError::Unsupported("target other than x86-64".to_string()));
    }
    if !options.icf_explicit && options.gc_sections && !output.wants_incremental() {
        options.icf = args::Icf::Safe;
    }
    par::set_threads(options.threads);
    if output.wants_incremental() && !options.strip_all && options.optimize == 0 && options.icf == args::Icf::None {
        match patch::try_patch(arguments, &options, files, output, mark) {
            Ok(outcome) => {
                mark("patch");
                return Ok(outcome);
            }
            Err(why) => notes.push(format!("full link: {why}")),
        }
    }
    let mut linker = resolve::Linker::new(&options, files);
    linker.load(mark)?;
    mark("load");
    if let Some(object) = linker.objects.iter().find(|object| object.machine != elf::EM_X86_64) {
        return Err(LinkError::Unsupported(format!(
            "{} is not an x86-64 object",
            linker.name(object.file)
        )));
    }
    linker.define_synthetic();
    linker.materialize_commons();
    if options.shared || options.export_dynamic || options.version_script.is_some() || !options.export_dynamic_symbols.is_empty() {
        mark_exports(&mut linker, files)?;
    }
    gc::classify(&mut linker);
    mark("classify");
    let parse_weights: Vec<u64> = linker.objects.iter().map(|object| object.bytes.len() as u64).collect();
    let parsed = par::map_work_steal_lpt(&parse_weights, |index| {
        let object = &linker.objects[index];
        let mut frames = Vec::new();
        for section in 0..object.sections.len() as u32 {
            if object.state[section as usize] == input::STATE_EH_FRAME {
                let frame = ehframe::EhFrame::parse(index as u32, object, section).map_err(|what| LinkError::Malformed {
                    file: linker.name(object.file),
                    what: what.to_string(),
                })?;
                frames.push(frame);
            }
        }
        Ok(frames)
    });
    let mut frames = Vec::new();
    for result in parsed {
        frames.extend(result?);
    }
    mark("eh_frame");
    if options.gc_sections {
        gc::mark(&mut linker, &frames)?;
    }
    mark("gc");
    let objects_ref = &linker.objects;
    let frame_weights: Vec<u64> = frames.iter().map(|frame| frame.records.len() as u64).collect();
    par::for_each_mut_work_steal_lpt(&mut frames, &frame_weights, |_, frame| {
        frame.decide(&objects_ref[frame.object as usize]);
    });
    let (bytes, state) = image::Image::new(&linker, &mut frames).build(output, mark, state::fingerprint(arguments))?;
    Ok(Outcome::Linked {
        path: options.output.clone(),
        bytes,
        state,
    })
}

pub type ExecutableSymbols<'b> = (u64, Vec<(&'b [u8], u64)>);

pub fn executable_symbols(bytes: &[u8]) -> Option<ExecutableSymbols<'_>> {
    let header = elf::header(bytes).ok()?;
    let phoff = elf::u64_at(bytes, 32) as usize;
    let phnum = elf::u16_at(bytes, 56) as usize;
    let mut phdr = None;
    for index in 0..phnum {
        let at = phoff.checked_add(index * elf::PHDR_BYTES)?;
        if at + elf::PHDR_BYTES > bytes.len() {
            return None;
        }
        if elf::u32_at(bytes, at) == elf::PT_PHDR {
            phdr = Some(elf::u64_at(bytes, at + 16));
        }
    }
    let phdr = phdr.unwrap_or(phoff as u64);
    let symtab = header.sections.iter().find(|section| section.kind == elf::SHT_SYMTAB)?;
    let strings = header.sections.get(symtab.link as usize)?;
    let table = elf::section_data(bytes, symtab);
    let names = elf::section_data(bytes, strings);
    let mut symbols = Vec::with_capacity(table.len() / elf::SYM_BYTES);
    for index in 1..table.len() / elf::SYM_BYTES {
        let sym = elf::sym_at(table, &[], index);
        if !sym.regular() || !matches!(sym.kind(), elf::STT_FUNC | elf::STT_OBJECT) {
            continue;
        }
        if let Some(name) = elf::cstr(names, sym.name as usize) {
            symbols.push((name, sym.value));
        }
    }
    Some((phdr, symbols))
}
