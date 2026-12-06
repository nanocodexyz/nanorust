use crate::FastHasher;
use std::hash::Hasher;

pub const MAGIC: &[u8; 8] = b"NRLINK06";
pub const NONE: u32 = u32::MAX;
pub const IDENTITY_BYTES: usize = 24;

pub const INPUT_OBJECT: u8 = 0;
pub const INPUT_OTHER: u8 = 1;

pub const SYMBOL_DEFINED: u8 = 0;
pub const SYMBOL_SHARED: u8 = 1;
pub const SYMBOL_ABSOLUTE: u8 = 2;
pub const SYMBOL_UNDEFINED: u8 = 3;
pub const SYMBOL_UNPLACED: u8 = 4;

const HEADER_WORDS: usize = 40;
const COUNTS_FIRST: usize = 28;
const INPUT_BYTES: usize = 40;
const OBJECT_BYTES: usize = 80;
const FUNCTION_BYTES: usize = 48;
const COUNT_FIELDS: usize = 10;
const ADDRESS_BYTES: usize = 32;
const PLACED_BYTES: usize = 24;
const GROUP_BYTES: usize = 8;
const DYNAMIC_BYTES: usize = 20;
const SYMBOL_BYTES: usize = 64;
const DIGEST_BYTES: usize = 20;
const HASH_HIGH_MASK: u64 = 0xffff_ffff_0000_0000;

pub type Identity = [u64; 3];

#[derive(Clone, Copy, Debug)]
pub struct Placed {
    pub name: u64,
    pub section: u32,
    pub address: u64,
    pub slot: u64,
    pub relative_first: u32,
    pub relative_count: u32,
    pub symbolic_first: u32,
    pub symbolic_count: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct ObjectRecord {
    pub interface: u64,
    pub sections: u32,
    pub eh_start: u64,
    pub eh_layout: u64,
    pub placed_first: u32,
    pub placed_count: u32,
    pub groups_first: u32,
    pub groups_count: u32,
    pub functions_first: u32,
    pub functions_count: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct FunctionRecord {
    pub hash: u64,
    pub check: u64,
    pub link: [u8; 16],
    pub address: u64,
    pub slot: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct SymbolRecord {
    pub hash: u64,
    pub check: u64,
    pub kind: u8,
    pub value: u64,
    pub plt: u64,
    pub dynsym: u32,
    pub got: u32,
    pub tls_gd: u32,
    pub tp_off: u32,
    pub slot: u32,
    pub got_offset: u64,
}

#[derive(Clone, Copy, Debug)]
pub struct InputRecord {
    pub kind: u8,
    pub identity: Identity,
    pub hash: u64,
    pub object: u32,
}

#[derive(Clone, Copy, Default)]
pub struct Header {
    pub fingerprint: u64,
    pub output_bytes: u64,
    pub tls_start: u64,
    pub tp_base: u64,
    pub got_start: u64,
    pub got_slots: u32,
    pub tls_ld: u32,
    pub build_id: u64,
    pub eh_frame: u64,
    pub rela_dyn: u64,
    pub relative_total: u32,
    pub grow_text: [u64; 3],
    pub grow_rodata: [u64; 3],
    pub grow_data: [u64; 3],
    pub eh_hdr: u64,
    pub eh_count: u64,
    pub eh_capacity: u64,
    pub rela_used: u64,
    pub rela_capacity: u64,
    pub relasz_address: u64,
    pub got_capacity: u32,
}

impl Header {
    fn words(&self) -> Vec<u64> {
        let mut words = vec![
            self.fingerprint,
            self.output_bytes,
            self.tls_start,
            self.tp_base,
            self.got_start,
            self.got_slots as u64,
            self.tls_ld as u64,
            self.build_id,
            self.eh_frame,
            self.rela_dyn,
            self.relative_total as u64,
        ];
        words.extend_from_slice(&self.grow_text);
        words.extend_from_slice(&self.grow_rodata);
        words.extend_from_slice(&self.grow_data);
        words.extend_from_slice(&[
            self.eh_hdr,
            self.eh_count,
            self.eh_capacity,
            self.rela_used,
            self.rela_capacity,
            self.relasz_address,
            self.got_capacity as u64,
        ]);
        assert!(words.len() <= COUNTS_FIRST);
        words
    }

    fn from_words(field: &dyn Fn(usize) -> u64) -> Option<Header> {
        let triple = |first: usize| [field(first), field(first + 1), field(first + 2)];
        Some(Header {
            fingerprint: field(0),
            output_bytes: field(1),
            tls_start: field(2),
            tp_base: field(3),
            got_start: field(4),
            got_slots: u32::try_from(field(5)).ok()?,
            tls_ld: u32::try_from(field(6)).ok()?,
            build_id: field(7),
            eh_frame: field(8),
            rela_dyn: field(9),
            relative_total: u32::try_from(field(10)).ok()?,
            grow_text: triple(11),
            grow_rodata: triple(14),
            grow_data: triple(17),
            eh_hdr: field(20),
            eh_count: field(21),
            eh_capacity: field(22),
            rela_used: field(23),
            rela_capacity: field(24),
            relasz_address: field(25),
            got_capacity: u32::try_from(field(26)).ok()?,
        })
    }
}

pub struct Builder {
    pub header: Header,
    pub inputs: Vec<InputRecord>,
    pub objects: Vec<ObjectRecord>,
    pub placed: Vec<Placed>,
    pub groups: Vec<u64>,
    pub functions: Vec<FunctionRecord>,
    pub addresses: Vec<(u64, u64, u64)>,
    pub symbols: Vec<SymbolRecord>,
    pub names: Vec<u8>,
}

fn put(bytes: &mut Vec<u8>, value: u64) {
    bytes.extend_from_slice(&value.to_le_bytes());
}

fn put32(bytes: &mut Vec<u8>, value: u32) {
    bytes.extend_from_slice(&value.to_le_bytes());
}

impl Builder {
    pub fn finish(self) -> Vec<u8> {
        let dynamics: Vec<(u32, &Placed)> = self
            .placed
            .iter()
            .enumerate()
            .filter(|(_, placed)| placed.relative_count + placed.symbolic_count > 0)
            .map(|(index, placed)| (index as u32, placed))
            .collect();
        let mut bytes = Vec::with_capacity(
            MAGIC.len()
                + HEADER_WORDS * 8
                + self.inputs.len() * INPUT_BYTES
                + self.objects.len() * OBJECT_BYTES
                + self.placed.len() * PLACED_BYTES
                + dynamics.len() * DYNAMIC_BYTES
                + self.groups.len() * GROUP_BYTES
                + self.functions.len() * FUNCTION_BYTES
                + self.addresses.len() * ADDRESS_BYTES
                + self.symbols.len() * SYMBOL_BYTES
                + self.names.len(),
        );
        bytes.extend_from_slice(MAGIC);
        let mut words = [0u64; HEADER_WORDS];
        let header = self.header.words();
        words[..header.len()].copy_from_slice(&header);
        let counts = [
            self.inputs.len(),
            self.objects.len(),
            self.placed.len(),
            dynamics.len(),
            self.groups.len(),
            self.symbols.len(),
            self.names.len(),
            self.functions.len(),
            self.addresses.len(),
            0,
        ];
        for (slot, count) in counts.iter().enumerate() {
            words[COUNTS_FIRST + slot] = *count as u64;
        }
        for value in words {
            put(&mut bytes, value);
        }
        for input in &self.inputs {
            put(&mut bytes, input.kind as u64);
            for value in input.identity {
                put(&mut bytes, value);
            }
            put32(&mut bytes, (input.hash >> 32) as u32);
            put32(&mut bytes, input.object);
        }
        for object in &self.objects {
            for value in [
                object.interface,
                object.sections as u64,
                object.eh_start,
                object.eh_layout,
                object.placed_first as u64,
                object.placed_count as u64,
                object.groups_first as u64,
                object.groups_count as u64,
                object.functions_first as u64,
                object.functions_count as u64,
            ] {
                put(&mut bytes, value);
            }
        }
        for placed in &self.placed {
            put(&mut bytes, placed.name);
            put32(&mut bytes, placed.section);
            put32(&mut bytes, u32::try_from(placed.slot).unwrap_or(0));
            put(&mut bytes, placed.address);
        }
        for (index, placed) in &dynamics {
            for value in [
                *index,
                placed.relative_first,
                placed.relative_count,
                placed.symbolic_first,
                placed.symbolic_count,
            ] {
                put32(&mut bytes, value);
            }
        }
        for group in &self.groups {
            put(&mut bytes, *group);
        }
        for symbol in &self.symbols {
            put(&mut bytes, symbol.hash);
            put(&mut bytes, symbol.check);
            put(&mut bytes, symbol.kind as u64);
            put(&mut bytes, symbol.value);
            put(&mut bytes, symbol.plt);
            for value in [symbol.dynsym, symbol.got, symbol.tls_gd, symbol.tp_off, symbol.slot, 0] {
                put32(&mut bytes, value);
            }
        }
        bytes.extend_from_slice(&self.names);
        for function in &self.functions {
            put(&mut bytes, function.hash);
            put(&mut bytes, function.check);
            bytes.extend_from_slice(&function.link);
            put(&mut bytes, function.address);
            put(&mut bytes, function.slot as u64);
        }
        for &(hash, check, address) in &self.addresses {
            put(&mut bytes, hash);
            put(&mut bytes, check);
            put(&mut bytes, address);
            put(&mut bytes, NONE as u64);
        }
        bytes
    }
}

fn word(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().expect("eight bytes"))
}

fn half(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("four bytes"))
}

pub struct State<'a> {
    pub bytes: &'a [u8],
    pub header: Header,
    pub output_identity: Identity,
    inputs_at: usize,
    input_count: usize,
    objects_at: usize,
    object_count: usize,
    placed_at: usize,
    placed_count: usize,
    dynamics_at: usize,
    dynamic_count: usize,
    groups_at: usize,
    group_count: usize,
    functions_at: usize,
    function_count: usize,
    addresses_at: usize,
    address_count: usize,
    digests_at: usize,
    digest_count: usize,
    symbols_at: usize,
    symbol_count: usize,
}

impl<'a> State<'a> {
    pub fn parse(bytes: &'a [u8]) -> Option<State<'a>> {
        let header_end = MAGIC.len() + HEADER_WORDS * 8;
        if bytes.len() < header_end + IDENTITY_BYTES || &bytes[..MAGIC.len()] != MAGIC {
            return None;
        }
        let body = bytes.len() - IDENTITY_BYTES;
        let output_identity = [word(bytes, body), word(bytes, body + 8), word(bytes, body + 16)];
        let field = |index: usize| word(bytes, MAGIC.len() + index * 8);
        let header = Header::from_words(&field)?;
        let counts: Vec<usize> = (0..COUNT_FIELDS)
            .map(|slot| usize::try_from(field(COUNTS_FIRST + slot)).ok())
            .collect::<Option<Vec<_>>>()?;
        let mut at = header_end;
        let mut region = |count: usize, size: usize| -> Option<usize> {
            let start = at;
            at = at.checked_add(count.checked_mul(size)?)?;
            Some(start)
        };
        let inputs_at = region(counts[0], INPUT_BYTES)?;
        let objects_at = region(counts[1], OBJECT_BYTES)?;
        let placed_at = region(counts[2], PLACED_BYTES)?;
        let dynamics_at = region(counts[3], DYNAMIC_BYTES)?;
        let groups_at = region(counts[4], GROUP_BYTES)?;
        let symbols_at = region(counts[5], SYMBOL_BYTES)?;
        region(counts[6], 1)?;
        let functions_at = region(counts[7], FUNCTION_BYTES)?;
        let addresses_at = region(counts[8], ADDRESS_BYTES)?;
        let digests_at = region(counts[9], DIGEST_BYTES)?;
        if at != body {
            return None;
        }
        Some(State {
            bytes,
            header,
            output_identity,
            inputs_at,
            input_count: counts[0],
            objects_at,
            object_count: counts[1],
            placed_at,
            placed_count: counts[2],
            dynamics_at,
            dynamic_count: counts[3],
            groups_at,
            group_count: counts[4],
            functions_at,
            function_count: counts[7],
            addresses_at,
            address_count: counts[8],
            digests_at,
            digest_count: counts[9],
            symbols_at,
            symbol_count: counts[5],
        })
    }

    pub fn digest_count(&self) -> usize {
        self.digest_count
    }

    pub fn digest(&self, index: usize) -> [u8; DIGEST_BYTES] {
        assert!(index < self.digest_count);
        let at = self.digests_at + index * DIGEST_BYTES;
        self.bytes[at..at + DIGEST_BYTES].try_into().expect("a digest")
    }

    pub fn digest_offset(&self, index: usize) -> u64 {
        assert!(index < self.digest_count);
        (self.digests_at + index * DIGEST_BYTES) as u64
    }

    pub fn input_count(&self) -> usize {
        self.input_count
    }

    pub fn object_count(&self) -> usize {
        self.object_count
    }

    pub fn input(&self, index: usize) -> InputRecord {
        assert!(index < self.input_count);
        let at = self.inputs_at + index * INPUT_BYTES;
        let bytes = self.bytes;
        InputRecord {
            kind: word(bytes, at) as u8,
            identity: [word(bytes, at + 8), word(bytes, at + 16), word(bytes, at + 24)],
            hash: (half(bytes, at + 32) as u64) << 32,
            object: half(bytes, at + 36),
        }
    }

    pub fn object(&self, index: usize) -> ObjectRecord {
        assert!(index < self.object_count);
        let at = self.objects_at + index * OBJECT_BYTES;
        let bytes = self.bytes;
        ObjectRecord {
            interface: word(bytes, at),
            sections: word(bytes, at + 8) as u32,
            eh_start: word(bytes, at + 16),
            eh_layout: word(bytes, at + 24),
            placed_first: word(bytes, at + 32) as u32,
            placed_count: word(bytes, at + 40) as u32,
            groups_first: word(bytes, at + 48) as u32,
            groups_count: word(bytes, at + 56) as u32,
            functions_first: word(bytes, at + 64) as u32,
            functions_count: word(bytes, at + 72) as u32,
        }
    }

    pub fn placed(&self, index: usize) -> Option<Placed> {
        if index >= self.placed_count {
            return None;
        }
        let at = self.placed_at + index * PLACED_BYTES;
        let bytes = self.bytes;
        let mut placed = Placed {
            name: word(bytes, at),
            section: half(bytes, at + 8),
            slot: half(bytes, at + 12) as u64,
            address: word(bytes, at + 16),
            relative_first: 0,
            relative_count: 0,
            symbolic_first: 0,
            symbolic_count: 0,
        };
        let dynamic = |position: usize| self.dynamics_at + position * DYNAMIC_BYTES;
        let (mut low, mut high) = (0usize, self.dynamic_count);
        while low < high {
            let middle = (low + high) / 2;
            if (half(bytes, dynamic(middle)) as usize) < index {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        if low < self.dynamic_count && half(bytes, dynamic(low)) as usize == index {
            let at = dynamic(low);
            placed.relative_first = half(bytes, at + 4);
            placed.relative_count = half(bytes, at + 8);
            placed.symbolic_first = half(bytes, at + 12);
            placed.symbolic_count = half(bytes, at + 16);
        }
        Some(placed)
    }

    fn symbol_at(&self, index: usize) -> SymbolRecord {
        let at = self.symbols_at + index * SYMBOL_BYTES;
        let bytes = self.bytes;
        SymbolRecord {
            hash: word(bytes, at),
            check: word(bytes, at + 8),
            kind: word(bytes, at + 16) as u8,
            value: word(bytes, at + 24),
            plt: word(bytes, at + 32),
            dynsym: half(bytes, at + 40),
            got: half(bytes, at + 44),
            tls_gd: half(bytes, at + 48),
            tp_off: half(bytes, at + 52),
            slot: half(bytes, at + 56),
            got_offset: (at + 44) as u64,
        }
    }

    pub fn symbol(&self, name: &[u8], version: &[u8]) -> Option<SymbolRecord> {
        self.symbol_position(name, version).map(|index| self.symbol_at(index))
    }

    pub fn address(&self, name: &[u8], version: &[u8]) -> Option<(usize, u64, u32)> {
        let hash = symbol_key(name, version);
        let check = symbol_check(name, version);
        let entry = |index: usize| {
            let at = self.addresses_at + index * ADDRESS_BYTES;
            (
                word(self.bytes, at),
                word(self.bytes, at + 8),
                word(self.bytes, at + 16),
                word(self.bytes, at + 24) as u32,
            )
        };
        let (mut low, mut high) = (0usize, self.address_count);
        while low < high {
            let middle = (low + high) / 2;
            if (entry(middle).0, entry(middle).1) < (hash, check) {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        (low < self.address_count && entry(low).0 == hash && entry(low).1 == check).then(|| (low, entry(low).2, entry(low).3))
    }

    pub fn address_got_offset(&self, index: usize) -> u64 {
        (self.addresses_at + index * ADDRESS_BYTES + 24) as u64
    }

    pub fn symbol_position(&self, name: &[u8], version: &[u8]) -> Option<usize> {
        let hash = symbol_key(name, version);
        let check = symbol_check(name, version);
        let (mut low, mut high) = (0usize, self.symbol_count);
        while low < high {
            let middle = (low + high) / 2;
            if self.symbol_at(middle).hash < hash {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        (low..self.symbol_count)
            .take_while(|&index| self.symbol_at(index).hash == hash)
            .find(|&index| self.symbol_at(index).check == check)
    }

    pub fn function(&self, index: usize) -> Option<FunctionRecord> {
        if index >= self.function_count {
            return None;
        }
        let at = self.functions_at + index * FUNCTION_BYTES;
        let bytes = self.bytes;
        Some(FunctionRecord {
            hash: word(bytes, at),
            check: word(bytes, at + 8),
            link: bytes[at + 16..at + 32].try_into().expect("sixteen bytes"),
            address: word(bytes, at + 32),
            slot: word(bytes, at + 40) as u32,
        })
    }

    pub fn group(&self, index: usize) -> u64 {
        assert!(index < self.group_count);
        word(self.bytes, self.groups_at + index * GROUP_BYTES)
    }

    pub fn edits(&self, header: &Header, inputs: &[InputRecord], retired: &[u32]) -> Vec<(u64, Vec<u8>)> {
        assert_eq!(inputs.len(), self.input_count);
        let mut edits = Vec::with_capacity(2 + retired.len());
        let words: Vec<u8> = header.words().iter().flat_map(|value| value.to_le_bytes()).collect();
        edits.push((MAGIC.len() as u64, words));
        let mut region = Vec::with_capacity(inputs.len() * INPUT_BYTES);
        for input in inputs {
            region.extend_from_slice(&(input.kind as u64).to_le_bytes());
            for value in input.identity {
                region.extend_from_slice(&value.to_le_bytes());
            }
            region.extend_from_slice(&((input.hash >> 32) as u32).to_le_bytes());
            region.extend_from_slice(&input.object.to_le_bytes());
        }
        edits.push((self.inputs_at as u64, region));
        for &index in retired {
            if (index as usize) < self.function_count {
                edits.push(((self.functions_at + index as usize * FUNCTION_BYTES + 16) as u64, vec![0; 16]));
            }
        }
        edits
    }
}

const RELATIVE_TOTAL_WORD: usize = 10;
const DIGEST_COUNT_WORD: usize = COUNTS_FIRST + 9;

pub fn set_digests(bytes: &mut Vec<u8>, digests: &[[u8; DIGEST_BYTES]]) {
    let at = MAGIC.len() + DIGEST_COUNT_WORD * 8;
    bytes[at..at + 8].copy_from_slice(&(digests.len() as u64).to_le_bytes());
    bytes.extend_from_slice(digests.as_flattened());
}

pub fn set_relative_total(bytes: &mut [u8], total: u32) {
    let at = MAGIC.len() + RELATIVE_TOTAL_WORD * 8;
    bytes[at..at + 8].copy_from_slice(&(total as u64).to_le_bytes());
}

pub fn hash_bytes(parts: &[&[u8]]) -> u64 {
    let mut hasher = FastHasher::default();
    for part in parts {
        hasher.write_u64(part.len() as u64);
        hasher.write(part);
    }
    hasher.finish()
}

const HASH_CHUNK_BYTES: usize = 1 << 22;

pub fn content_hashes(blobs: &[&[u8]]) -> Vec<u64> {
    let mut chunks: Vec<(usize, usize)> = Vec::new();
    for (blob, bytes) in blobs.iter().enumerate() {
        let mut start = 0;
        loop {
            chunks.push((blob, start));
            start += HASH_CHUNK_BYTES;
            if start >= bytes.len() {
                break;
            }
        }
    }
    let digests = crate::par::map(chunks.len(), |index| {
        let (blob, start) = chunks[index];
        let bytes = blobs[blob];
        crate::image::digest(&bytes[start.min(bytes.len())..(start + HASH_CHUNK_BYTES).min(bytes.len())])
    });
    let mut hashes = vec![0u64; blobs.len()];
    let mut position = 0;
    for (blob, slot) in hashes.iter_mut().enumerate() {
        let mut joined = Vec::new();
        while position < chunks.len() && chunks[position].0 == blob {
            joined.extend_from_slice(&digests[position]);
            position += 1;
        }
        let digest = crate::image::digest(&joined);
        let high = u64::from_le_bytes(digest[..8].try_into().expect("digest has eight bytes"));
        let low = u64::from_le_bytes(digest[8..16].try_into().expect("digest has sixteen bytes"));
        *slot = (high ^ low ^ blobs[blob].len() as u64) & HASH_HIGH_MASK;
    }
    hashes
}

pub fn symbol_key(name: &[u8], version: &[u8]) -> u64 {
    hash_bytes(&[name, version])
}

const CHECK_SEED: &[u8] = b"nanorust-link symbol check";

pub fn symbol_check(name: &[u8], version: &[u8]) -> u64 {
    hash_bytes(&[CHECK_SEED, version, name, CHECK_SEED])
}

const TEMPORARY_PREFIX: &str = "rustc";
const OBJECT_SUFFIX: &str = ".o";
const TEMPORARY_COMPONENT_BYTES: usize = 11;

fn normalize(argument: &str) -> String {
    if argument.ends_with(OBJECT_SUFFIX) && !argument.starts_with('-') {
        return OBJECT_SUFFIX.to_string();
    }
    if argument.starts_with("-plugin-opt") || argument.starts_with("--plugin-opt") {
        return String::new();
    }
    argument
        .split('/')
        .map(|component| {
            let temporary = component.len() == TEMPORARY_COMPONENT_BYTES
                && component.starts_with(TEMPORARY_PREFIX)
                && component.bytes().all(|byte| byte.is_ascii_alphanumeric());
            if temporary { "rustc######" } else { component }
        })
        .collect::<Vec<_>>()
        .join("/")
}

pub fn fingerprint(arguments: &[String]) -> u64 {
    let normalized: Vec<String> = arguments.iter().map(|argument| normalize(argument)).collect();
    let parts: Vec<&[u8]> = normalized.iter().map(|argument| argument.as_bytes()).collect();
    hash_bytes(&parts)
}
