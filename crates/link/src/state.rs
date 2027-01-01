use crate::FastHasher;
use std::hash::Hasher;

pub const MAGIC: &[u8; 8] = b"NRLINK09";
pub const NONE: u32 = u32::MAX;
pub const IDENTITY_BYTES: usize = 24;

pub const INPUT_OBJECT: u8 = 0;
pub const INPUT_OTHER: u8 = 1;
pub const INPUT_SCRIPT: u8 = 2;
pub const INPUT_ARCHIVE_OBJ: u8 = 3;

pub fn is_patchable_input(kind: u8) -> bool {
    kind == INPUT_OBJECT || kind == INPUT_ARCHIVE_OBJ
}

pub const SYMBOL_DEFINED: u8 = 0;
pub const SYMBOL_SHARED: u8 = 1;
pub const SYMBOL_ABSOLUTE: u8 = 2;
pub const SYMBOL_UNDEFINED: u8 = 3;
pub const SYMBOL_UNPLACED: u8 = 4;
pub const FLAG_SHARED: u64 = 1;
pub const FLAG_LAYOUT_CHANGED: u64 = 2;
pub const FLAG_DELTA_PATCHED: u64 = 4;

const HEADER_WORDS: usize = 42;
const COUNTS_FIRST: usize = 28;
const VERSION_SCRIPT_WORD: usize = 38;
const SYMTAB_OFFSET_WORD: usize = 39;
const SYMTAB_COUNT_WORD: usize = 40;
const BASE_VADDR_WORD: usize = 41;
const INPUT_BYTES: usize = 40;
const OBJECT_BYTES: usize = 80;
const FUNCTION_BYTES: usize = 48;
const COUNT_FIELDS: usize = 10;
const ADDRESS_RECORD_BYTES: usize = 24;
const PLACED_BYTES: usize = 24;
const GROUP_BYTES: usize = 8;
const DYNAMIC_BYTES: usize = 20;
const SYMBOL_RECORD_BYTES: usize = 56;
const DIGEST_BYTES: usize = 20;
const HASH_HIGH_MASK: u64 = 0xffff_ffff_0000_0000;
const BUCKET_BITS: u32 = 12;
const BUCKETS: usize = 1 << BUCKET_BITS;
const BUCKET_SHIFT: u32 = 64 - BUCKET_BITS;
const BUCKET_MIN: usize = 256;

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
    pub symtab: u32,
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
    pub symtab: u32,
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
    pub flags: u64,
    pub version_script_hash: u64,
    pub symtab_offset: u64,
    pub symtab_count: u64,
    pub base_vaddr: u64,
}

impl Header {
    pub fn is_shared(&self) -> bool {
        self.flags & FLAG_SHARED != 0
    }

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
            self.flags,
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
            flags: field(27),
            version_script_hash: field(VERSION_SCRIPT_WORD),
            symtab_offset: field(SYMTAB_OFFSET_WORD),
            symtab_count: field(SYMTAB_COUNT_WORD),
            base_vaddr: field(BASE_VADDR_WORD),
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
    pub addresses: Vec<(u64, u64, u64, u32)>,
    pub symbols: Vec<SymbolRecord>,
    pub names: Vec<u8>,
}

fn put(bytes: &mut Vec<u8>, value: u64) {
    bytes.extend_from_slice(&value.to_le_bytes());
}

fn put32(bytes: &mut Vec<u8>, value: u32) {
    bytes.extend_from_slice(&value.to_le_bytes());
}

fn write_buckets(bytes: &mut Vec<u8>, hashes: impl ExactSizeIterator<Item = u64>) {
    if hashes.len() < BUCKET_MIN {
        return;
    }
    let mut counts = vec![0u32; BUCKETS + 1];
    for hash in hashes {
        counts[(hash >> BUCKET_SHIFT) as usize + 1] += 1;
    }
    for bucket in 0..BUCKETS {
        counts[bucket + 1] += counts[bucket];
    }
    for value in counts {
        put32(bytes, value);
    }
}

impl Builder {
    pub fn finish(self) -> Vec<u8> {
        assert!(
            self.symbols
                .windows(2)
                .all(|pair| (pair[0].hash, pair[0].check) <= (pair[1].hash, pair[1].check)),
            "state symbols are sorted by hash and check"
        );
        assert!(
            self.addresses
                .windows(2)
                .all(|pair| (pair[0].0, pair[0].1) <= (pair[1].0, pair[1].1)),
            "state addresses are sorted by hash and check"
        );
        let dynamics: Vec<(u32, &Placed)> = self
            .placed
            .iter()
            .enumerate()
            .filter(|(_, placed)| placed.relative_count + placed.symbolic_count > 0)
            .map(|(index, placed)| (index as u32, placed))
            .collect();
        let sym_buckets = if self.symbols.len() >= BUCKET_MIN { (BUCKETS + 1) * 4 } else { 0 };
        let addr_buckets = if self.addresses.len() >= BUCKET_MIN { (BUCKETS + 1) * 4 } else { 0 };
        let mut bytes = Vec::with_capacity(
            MAGIC.len()
                + HEADER_WORDS * 8
                + self.inputs.len() * INPUT_BYTES
                + self.objects.len() * OBJECT_BYTES
                + self.placed.len() * PLACED_BYTES
                + dynamics.len() * DYNAMIC_BYTES
                + self.groups.len() * GROUP_BYTES
                + sym_buckets
                + self.symbols.len() * (8 + SYMBOL_RECORD_BYTES)
                + self.names.len()
                + self.functions.len() * FUNCTION_BYTES
                + addr_buckets
                + self.addresses.len() * (8 + ADDRESS_RECORD_BYTES),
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
        words[VERSION_SCRIPT_WORD] = self.header.version_script_hash;
        words[SYMTAB_OFFSET_WORD] = self.header.symtab_offset;
        words[SYMTAB_COUNT_WORD] = self.header.symtab_count;
        words[BASE_VADDR_WORD] = self.header.base_vaddr;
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
        write_buckets(&mut bytes, self.symbols.iter().map(|symbol| symbol.hash));
        for symbol in &self.symbols {
            put(&mut bytes, symbol.hash);
        }
        for symbol in &self.symbols {
            put(&mut bytes, symbol.check);
            put(&mut bytes, symbol.kind as u64);
            put(&mut bytes, symbol.value);
            put(&mut bytes, symbol.plt);
            for value in [symbol.dynsym, symbol.got, symbol.tls_gd, symbol.tp_off, symbol.slot, symbol.symtab] {
                put32(&mut bytes, value);
            }
        }
        bytes.extend_from_slice(&self.names);
        for function in &self.functions {
            put(&mut bytes, function.hash);
            put(&mut bytes, function.check);
            bytes.extend_from_slice(&function.link);
            put(&mut bytes, function.address);
            put32(&mut bytes, function.slot);
            put32(&mut bytes, function.symtab);
        }
        write_buckets(&mut bytes, self.addresses.iter().map(|&(hash, _, _, _)| hash));
        for &(hash, _, _, _) in &self.addresses {
            put(&mut bytes, hash);
        }
        for &(_, check, address, symtab) in &self.addresses {
            put(&mut bytes, check);
            put(&mut bytes, address);
            put32(&mut bytes, NONE);
            put32(&mut bytes, symtab);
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
    address_buckets_at: usize,
    address_hashes_at: usize,
    addresses_at: usize,
    address_count: usize,
    digests_at: usize,
    digest_count: usize,
    symbol_buckets_at: usize,
    symbol_hashes_at: usize,
    symbols_at: usize,
    symbol_count: usize,
    names_at: usize,
    names_len: usize,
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
        let symbol_buckets_at = if counts[5] >= BUCKET_MIN { region(BUCKETS + 1, 4)? } else { 0 };
        let symbol_hashes_at = region(counts[5], 8)?;
        let symbols_at = region(counts[5], SYMBOL_RECORD_BYTES)?;
        let names_at = region(counts[6], 1)?;
        let functions_at = region(counts[7], FUNCTION_BYTES)?;
        let address_buckets_at = if counts[8] >= BUCKET_MIN { region(BUCKETS + 1, 4)? } else { 0 };
        let address_hashes_at = region(counts[8], 8)?;
        let addresses_at = region(counts[8], ADDRESS_RECORD_BYTES)?;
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
            address_buckets_at,
            address_hashes_at,
            addresses_at,
            address_count: counts[8],
            digests_at,
            digest_count: counts[9],
            symbol_buckets_at,
            symbol_hashes_at,
            symbols_at,
            symbol_count: counts[5],
            names_at,
            names_len: counts[6],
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

    pub fn input_path(&self, index: usize) -> Option<&'a str> {
        if index >= self.input_count {
            return None;
        }
        let table_bytes = (self.input_count + 1).checked_mul(4)?;
        if self.names_len < table_bytes {
            return None;
        }
        let start = half(self.bytes, self.names_at + index * 4) as usize;
        let end = half(self.bytes, self.names_at + (index + 1) * 4) as usize;
        if start > end || table_bytes + end > self.names_len {
            return None;
        }
        let slice = &self.bytes[self.names_at + table_bytes + start..self.names_at + table_bytes + end];
        std::str::from_utf8(slice).ok()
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
        if self.dynamic_count > 0 {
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
        }
        Some(placed)
    }

    fn symbol_at(&self, index: usize) -> SymbolRecord {
        let hash = word(self.bytes, self.symbol_hashes_at + index * 8);
        let at = self.symbols_at + index * SYMBOL_RECORD_BYTES;
        let bytes = self.bytes;
        SymbolRecord {
            hash,
            check: word(bytes, at),
            kind: word(bytes, at + 8) as u8,
            value: word(bytes, at + 16),
            plt: word(bytes, at + 24),
            dynsym: half(bytes, at + 32),
            got: half(bytes, at + 36),
            tls_gd: half(bytes, at + 40),
            tp_off: half(bytes, at + 44),
            slot: half(bytes, at + 48),
            symtab: half(bytes, at + 52),
            got_offset: (at + 36) as u64,
        }
    }

    pub fn symbol(&self, name: &[u8], version: &[u8]) -> Option<SymbolRecord> {
        self.symbol_by_hash(symbol_key(name, version), symbol_check(name, version))
    }

    pub fn symbol_by_hash(&self, hash: u64, check: u64) -> Option<SymbolRecord> {
        let (mut low, mut high) = if self.symbol_count >= BUCKET_MIN {
            let bucket = (hash >> BUCKET_SHIFT) as usize;
            let at = self.symbol_buckets_at + bucket * 4;
            (half(self.bytes, at) as usize, half(self.bytes, at + 4) as usize)
        } else {
            (0usize, self.symbol_count)
        };
        while low < high {
            let middle = (low + high) / 2;
            if word(self.bytes, self.symbol_hashes_at + middle * 8) < hash {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        let mut index = low;
        while index < self.symbol_count && word(self.bytes, self.symbol_hashes_at + index * 8) == hash {
            if word(self.bytes, self.symbols_at + index * SYMBOL_RECORD_BYTES) == check {
                return Some(self.symbol_at(index));
            }
            index += 1;
        }
        None
    }

    pub fn address_by_hash(&self, hash: u64, check: u64) -> Option<(usize, u64, u32, u32)> {
        let (mut low, mut high) = if self.address_count >= BUCKET_MIN {
            let bucket = (hash >> BUCKET_SHIFT) as usize;
            let at = self.address_buckets_at + bucket * 4;
            (half(self.bytes, at) as usize, half(self.bytes, at + 4) as usize)
        } else {
            (0usize, self.address_count)
        };
        while low < high {
            let middle = (low + high) / 2;
            if word(self.bytes, self.address_hashes_at + middle * 8) < hash {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        let mut index = low;
        while index < self.address_count && word(self.bytes, self.address_hashes_at + index * 8) == hash {
            let at = self.addresses_at + index * ADDRESS_RECORD_BYTES;
            if word(self.bytes, at) == check {
                return Some((
                    index,
                    word(self.bytes, at + 8),
                    half(self.bytes, at + 16),
                    half(self.bytes, at + 20),
                ));
            }
            index += 1;
        }
        None
    }

    pub fn address_got_offset(&self, index: usize) -> u64 {
        (self.addresses_at + index * ADDRESS_RECORD_BYTES + 16) as u64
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
            slot: half(bytes, at + 40),
            symtab: half(bytes, at + 44),
        })
    }

    pub fn function_link_offset(&self, index: usize) -> u64 {
        assert!(index < self.function_count);
        (self.functions_at + index * FUNCTION_BYTES + 16) as u64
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
                edits.push((self.function_link_offset(index as usize), vec![0; 16]));
            }
        }
        edits
    }

    pub fn header_edit(&self, header: &Header) -> (u64, Vec<u8>) {
        let words: Vec<u8> = header.words().iter().flat_map(|value| value.to_le_bytes()).collect();
        (MAGIC.len() as u64, words)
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

const HASH_CHUNK_BYTES: usize = 1 << 19;
const HASH_PARALLEL_MIN_BYTES: usize = 1 << 18;
const M0: u64 = 0x9e37_79b9_7f4a_7c15;
const M1: u64 = 0xc2b2_ae3d_27d4_eb4f;
const M2: u64 = 0x1656_67b1_9e37_79f9;
const M3: u64 = 0x517c_c1b7_2722_0a95;
const M4: u64 = 0x94d0_49bb_1331_11eb;
const M5: u64 = 0xbf58_476d_1ce4_e5b9;
const M6: u64 = 0x2545_f491_4f6c_dd1d;
const M7: u64 = 0xd6e8_feb8_6659_fd93;

fn fast_chunk_hash(bytes: &[u8]) -> u64 {
    let mut s0 = M0;
    let mut s1 = M1;
    let mut s2 = M2;
    let mut s3 = M3;
    let mut s4 = M4;
    let mut s5 = M5;
    let mut s6 = M6;
    let mut s7 = M7;
    let (blocks, tail) = bytes.as_chunks::<64>();
    for block in blocks {
        let w0 = u64::from_le_bytes(block[0..8].try_into().expect("8"));
        let w1 = u64::from_le_bytes(block[8..16].try_into().expect("8"));
        let w2 = u64::from_le_bytes(block[16..24].try_into().expect("8"));
        let w3 = u64::from_le_bytes(block[24..32].try_into().expect("8"));
        let w4 = u64::from_le_bytes(block[32..40].try_into().expect("8"));
        let w5 = u64::from_le_bytes(block[40..48].try_into().expect("8"));
        let w6 = u64::from_le_bytes(block[48..56].try_into().expect("8"));
        let w7 = u64::from_le_bytes(block[56..64].try_into().expect("8"));
        s0 = (s0 ^ w0).wrapping_mul(M3).rotate_left(27);
        s1 = (s1 ^ w1).wrapping_mul(M0).rotate_left(31);
        s2 = (s2 ^ w2).wrapping_mul(M1).rotate_left(29);
        s3 = (s3 ^ w3).wrapping_mul(M2).rotate_left(23);
        s4 = (s4 ^ w4).wrapping_mul(M7).rotate_left(25);
        s5 = (s5 ^ w5).wrapping_mul(M4).rotate_left(33);
        s6 = (s6 ^ w6).wrapping_mul(M5).rotate_left(21);
        s7 = (s7 ^ w7).wrapping_mul(M6).rotate_left(19);
    }
    let (words, rest) = tail.as_chunks::<8>();
    for chunk in words {
        s0 = (s0 ^ u64::from_le_bytes(*chunk)).wrapping_mul(M3).rotate_left(27);
    }
    for &byte in rest {
        s1 = (s1 ^ byte as u64).wrapping_mul(M0);
    }
    let lo = s0 ^ s1.rotate_left(13) ^ s2.rotate_left(29) ^ s3.rotate_left(47);
    let hi = s4 ^ s5.rotate_left(17) ^ s6.rotate_left(31) ^ s7.rotate_left(43);
    let mixed = lo ^ hi.rotate_left(7) ^ bytes.len() as u64;
    let mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    mixed ^ (mixed >> 31)
}

pub fn content_hashes(blobs: &[&[u8]]) -> Vec<u64> {
    if blobs.is_empty() {
        return Vec::new();
    }
    let total_bytes: usize = blobs.iter().map(|blob| blob.len()).sum();
    if total_bytes < HASH_PARALLEL_MIN_BYTES {
        return blobs
            .iter()
            .map(|bytes| (fast_chunk_hash(bytes) ^ bytes.len() as u64) & HASH_HIGH_MASK)
            .collect();
    }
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
        fast_chunk_hash(&bytes[start.min(bytes.len())..(start + HASH_CHUNK_BYTES).min(bytes.len())])
    });
    let mut hashes = vec![0u64; blobs.len()];
    let mut position = 0;
    for (blob, slot) in hashes.iter_mut().enumerate() {
        let mut acc = M0 ^ blobs[blob].len() as u64;
        while position < chunks.len() && chunks[position].0 == blob {
            acc = (acc ^ digests[position]).wrapping_mul(M3).rotate_left(29);
            position += 1;
        }
        *slot = (acc ^ (acc >> 31)) & HASH_HIGH_MASK;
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

fn is_temp_component(component: &str) -> bool {
    component.len() >= TEMPORARY_COMPONENT_BYTES.saturating_sub(1)
        && component.len() <= TEMPORARY_COMPONENT_BYTES + 5
        && component.starts_with(TEMPORARY_PREFIX)
        && component
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-')
}

fn normalize(argument: &str) -> String {
    if argument.ends_with(OBJECT_SUFFIX) && !argument.starts_with('-') {
        return OBJECT_SUFFIX.to_string();
    }
    if argument.starts_with("-plugin-opt") || argument.starts_with("--plugin-opt") {
        return String::new();
    }
    if argument.starts_with("--version-script=") || argument.starts_with("-version-script=") {
        return "--version-script=<version-script>".to_string();
    }
    argument
        .split('/')
        .map(|component| if is_temp_component(component) { "rustc######" } else { component })
        .collect::<Vec<_>>()
        .join("/")
}

pub fn fingerprint(arguments: &[String]) -> u64 {
    let mut normalized: Vec<String> = Vec::with_capacity(arguments.len());
    let mut skip_version_script = false;
    for argument in arguments {
        if skip_version_script {
            skip_version_script = false;
            normalized.push("<version-script>".to_string());
            continue;
        }
        if argument == "--version-script" || argument == "-version-script" {
            skip_version_script = true;
            normalized.push("--version-script".to_string());
            continue;
        }
        normalized.push(normalize(argument));
    }
    let parts: Vec<&[u8]> = normalized.iter().map(|argument| argument.as_bytes()).collect();
    hash_bytes(&parts)
}
