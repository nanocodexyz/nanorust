use nanorust_index::DenseBitSet;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::OpenOptions;
use std::hash::Hasher;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::Path;

const MAGIC: &[u8; 8] = b"NRLINK07";
const NONE: u32 = u32::MAX;
const IDENTITY_BYTES: usize = 24;
const HEADER_WORDS: usize = 40;
const COUNTS_FIRST: usize = 28;
const COUNT_FIELDS: usize = 10;
const INPUT_BYTES: usize = 40;
const OBJECT_BYTES: usize = 80;
const PLACED_BYTES: usize = 24;
const DYNAMIC_BYTES: usize = 20;
const GROUP_BYTES: usize = 8;
const SYMBOL_RECORD_BYTES: usize = 56;
const FUNCTION_BYTES: usize = 48;
const ADDRESS_RECORD_BYTES: usize = 24;
const BUCKET_BITS: u32 = 12;
const BUCKETS: usize = 1 << BUCKET_BITS;
const BUCKET_SHIFT: u32 = 64 - BUCKET_BITS;
const BUCKET_MIN: usize = 256;
const DIGEST_BYTES: usize = 20;
const GOT_ENTRY_BYTES: u64 = 8;
const RELA_BYTES: usize = 24;
const OPCODE_JUMP: u8 = 0xe9;

const SYMBOL_DEFINED: u8 = 0;
const SYMBOL_SHARED: u8 = 1;
const SYMBOL_ABSOLUTE: u8 = 2;
const SYMBOL_UNDEFINED: u8 = 3;

const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
const SHT_NOBITS: u32 = 8;
const SHF_WRITE: u64 = 1;
const SHF_ALLOC: u64 = 2;
const SHF_EXECINSTR: u64 = 4;
const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
const STT_FUNC: u8 = 2;

const R_X86_64_NONE: u32 = 0;
const R_X86_64_64: u32 = 1;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_GOT32: u32 = 3;
const R_X86_64_PLT32: u32 = 4;
const R_X86_64_GLOB_DAT: u32 = 6;
const R_X86_64_RELATIVE: u32 = 8;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11;
const R_X86_64_DTPOFF64: u32 = 17;
const R_X86_64_TLSGD: u32 = 19;
const R_X86_64_TLSLD: u32 = 20;
const R_X86_64_DTPOFF32: u32 = 21;
const R_X86_64_GOTTPOFF: u32 = 22;
const R_X86_64_TPOFF32: u32 = 23;
const R_X86_64_PC64: u32 = 24;
const R_X86_64_GOTOFF64: u32 = 25;
const R_X86_64_GOTPC32: u32 = 26;
const R_X86_64_GOTPC64: u32 = 29;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;

const HASH_MULTIPLIER: u64 = 0x51_7c_c1_b7_27_22_0a_95;
const CHECK_SEED: &[u8] = b"nanorust-link symbol check";

pub struct PatchReport {
    pub patched_symbols: usize,
    pub bytes_written: usize,
    pub image_path: String,
}

const SHT_STRTAB: u32 = 3;

struct LocalSymtab {
    loaded: bool,
    sym_bytes: &'static [u8],
    str_bytes: &'static [u8],
    entsize: usize,
    buckets: Vec<u32>,
    cache: BTreeMap<Vec<u8>, Option<u64>>,
    v0_cache: BTreeMap<(Vec<u8>, Vec<u8>), Vec<u64>>,
}

impl LocalSymtab {
    fn new() -> LocalSymtab {
        LocalSymtab {
            loaded: false,
            sym_bytes: &[],
            str_bytes: &[],
            entsize: 0,
            buckets: Vec::new(),
            cache: BTreeMap::new(),
            v0_cache: BTreeMap::new(),
        }
    }

    fn hash_bytes(bytes: &[u8]) -> usize {
        let mut h: u64 = 0xcbf29ce484222325;
        for &b in bytes {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        h as usize
    }

    fn build_index(&mut self) {
        if self.entsize == 0 || self.sym_bytes.is_empty() {
            return;
        }
        let count = self.sym_bytes.len() / self.entsize;
        let mut defined = 0usize;
        for i in 0..count {
            let b = i * self.entsize;
            let st_name = u32_at(self.sym_bytes, b) as usize;
            let st_shndx = u16_at(self.sym_bytes, b + 6);
            let st_value = u64_at(self.sym_bytes, b + 8);
            if st_name != 0 && st_shndx != 0 && st_shndx < 0xff00 && st_value != 0 {
                defined += 1;
            }
        }
        let cap = (defined.saturating_mul(2)).next_power_of_two().max(64);
        let mut buckets = vec![0u32; cap];
        let mask = cap - 1;
        for i in 0..count {
            let b = i * self.entsize;
            let st_name = u32_at(self.sym_bytes, b) as usize;
            let st_shndx = u16_at(self.sym_bytes, b + 6);
            let st_value = u64_at(self.sym_bytes, b + 8);
            if st_name == 0 || st_name >= self.str_bytes.len() || st_shndx == 0 || st_shndx >= 0xff00 || st_value == 0 {
                continue;
            }
            let len = self.str_bytes[st_name..].iter().position(|&c| c == 0).unwrap_or(0);
            if len == 0 {
                continue;
            }
            let mut slot = Self::hash_bytes(&self.str_bytes[st_name..st_name + len]) & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = (i as u32) + 1;
        }
        self.buckets = buckets;
    }

    fn get(&mut self, image_path: &str, name: &[u8]) -> Option<u64> {
        if let Some(&cached) = self.cache.get(name) {
            return cached;
        }
        if !self.loaded {
            self.loaded = true;
            let _ = self.load(image_path);
        }
        if self.buckets.is_empty() && self.entsize != 0 && !self.sym_bytes.is_empty() {
            self.build_index();
        }
        if self.buckets.is_empty() {
            return None;
        }
        let mut found: Option<u64> = None;
        let mut hits = 0u32;
        let target_len = name.len();
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_bytes(name) & mask;
        while self.buckets[slot] != 0 {
            let b = (self.buckets[slot] as usize - 1) * self.entsize;
            let st_name = u32_at(self.sym_bytes, b) as usize;
            if st_name + target_len < self.str_bytes.len()
                && self.str_bytes[st_name + target_len] == 0
                && &self.str_bytes[st_name..st_name + target_len] == name
            {
                let st_value = u64_at(self.sym_bytes, b + 8);
                hits += 1;
                found = Some(st_value);
                if hits > 1 {
                    found = None;
                    break;
                }
            }
            slot = (slot + 1) & mask;
        }
        self.cache.insert(name.to_vec(), found);
        found
    }

    fn get_v0_instantiation(&mut self, image_path: &str, name: &[u8]) -> Option<u64> {
        self.get_all_v0_instantiations(image_path, name).first().copied()
    }

    fn get_all_v0_instantiations(&mut self, image_path: &str, name: &[u8]) -> Vec<u64> {
        let Some((base, vendor)) = v0_base_and_suffix(name) else {
            return Vec::new();
        };
        let cache_key = (base.to_vec(), vendor.to_vec());
        if let Some(cached) = self.v0_cache.get(&cache_key) {
            return cached.clone();
        }
        if !self.loaded {
            self.loaded = true;
            let _ = self.load(image_path);
        }
        if self.entsize == 0 || self.sym_bytes.is_empty() {
            return Vec::new();
        }
        let count = self.sym_bytes.len() / self.entsize;
        let base_len = base.len();
        let mut matches: Vec<(bool, &[u8], u64)> = Vec::new();
        for i in 0..count {
            let b = i * self.entsize;
            let st_name = u32_at(self.sym_bytes, b) as usize;
            if st_name == 0 || st_name + base_len > self.str_bytes.len() {
                continue;
            }
            if &self.str_bytes[st_name..st_name + base_len] != base {
                continue;
            }
            let st_shndx = u16_at(self.sym_bytes, b + 6);
            let st_value = u64_at(self.sym_bytes, b + 8);
            if st_shndx == 0 || st_shndx >= 0xff00 || st_value == 0 {
                continue;
            }
            let cand = cstr(self.str_bytes, st_name);
            if let Some(cand_vendor) = v0_instantiating_suffix(&cand[base_len..])
                && cand_vendor == vendor
            {
                matches.push((cand.len() != base_len, cand, st_value));
            }
        }
        matches.sort_unstable();
        let mut out: Vec<u64> = Vec::with_capacity(matches.len());
        for (_, _, addr) in matches {
            if !out.contains(&addr) {
                out.push(addr);
            }
        }
        self.v0_cache.insert(cache_key, out.clone());
        out
    }

    fn load(&mut self, image_path: &str) -> Result<(), String> {
        let Some(img) = crate::import::map_file(Path::new(image_path)) else {
            return Ok(());
        };
        if img.len() < 64 || &img[0..4] != b"ELF" || img[4] != 2 || img[5] != 1 {
            return Ok(());
        }
        let shoff = u64_at(img, 40) as usize;
        let shentsize = u16_at(img, 58) as usize;
        let shnum = u16_at(img, 60) as usize;
        if shoff == 0 || shentsize < 64 || shnum == 0 || shoff + shentsize * shnum > img.len() {
            return Ok(());
        }
        let shdrs = &img[shoff..shoff + shentsize * shnum];
        let mut symtab_info = None;
        for i in 0..shnum {
            let base = i * shentsize;
            let kind = u32_at(shdrs, base + 4);
            if kind == SHT_SYMTAB {
                let offset = u64_at(shdrs, base + 24) as usize;
                let size = u64_at(shdrs, base + 32) as usize;
                let link = u32_at(shdrs, base + 40) as usize;
                let entsize = u64_at(shdrs, base + 56) as usize;
                if link < shnum && entsize >= 24 && size >= entsize && offset + size <= img.len() {
                    symtab_info = Some((offset, size, link, entsize));
                    break;
                }
            }
        }
        let Some((sym_off, sym_size, str_idx, entsize)) = symtab_info else {
            return Ok(());
        };
        let str_base = str_idx * shentsize;
        if u32_at(shdrs, str_base + 4) != SHT_STRTAB {
            return Ok(());
        }
        let str_off = u64_at(shdrs, str_base + 24) as usize;
        let str_size = u64_at(shdrs, str_base + 32) as usize;
        if str_off + str_size > img.len() {
            return Ok(());
        }
        self.sym_bytes = &img[sym_off..sym_off + sym_size];
        self.str_bytes = &img[str_off..str_off + str_size];
        self.entsize = entsize;
        Ok(())
    }
}

fn v0_parse_base62(s: &[u8], mut i: usize) -> Option<usize> {
    if i >= s.len() {
        return None;
    }
    if s[i] == b'_' {
        return Some(i + 1);
    }
    let start = i;
    while i < s.len() && s[i].is_ascii_alphanumeric() {
        i += 1;
    }
    if i == start || i >= s.len() || s[i] != b'_' {
        return None;
    }
    Some(i + 1)
}

fn v0_parse_ident(s: &[u8], mut i: usize) -> Option<usize> {
    if i < s.len() && s[i] == b'u' {
        i += 1;
    }
    if i >= s.len() || !s[i].is_ascii_digit() {
        return None;
    }
    let len = if s[i] == b'0' {
        i += 1;
        0usize
    } else {
        let mut n = 0usize;
        while i < s.len() && s[i].is_ascii_digit() {
            n = n.checked_mul(10)?.checked_add((s[i] - b'0') as usize)?;
            i += 1;
        }
        n
    };
    if len > 0 && i < s.len() && s[i] == b'_' {
        i += 1;
    }
    let end = i.checked_add(len)?;
    if end > s.len() {
        return None;
    }
    Some(end)
}

fn v0_parse_disamb(s: &[u8], i: usize) -> Option<usize> {
    if i < s.len() && s[i] == b's' {
        v0_parse_base62(s, i + 1)
    } else {
        Some(i)
    }
}

fn v0_parse_path(s: &[u8], i: usize, depth: usize) -> Option<usize> {
    if depth > 256 || i >= s.len() {
        return None;
    }
    match s[i] {
        b'C' => {
            let i = v0_parse_disamb(s, i + 1)?;
            v0_parse_ident(s, i)
        }
        b'M' => {
            let i = v0_parse_disamb(s, i + 1)?;
            let i = v0_parse_path(s, i, depth + 1)?;
            v0_parse_ty(s, i, depth + 1)
        }
        b'X' => {
            let i = v0_parse_disamb(s, i + 1)?;
            let i = v0_parse_path(s, i, depth + 1)?;
            let i = v0_parse_ty(s, i, depth + 1)?;
            v0_parse_path(s, i, depth + 1)
        }
        b'Y' => {
            let i = v0_parse_ty(s, i + 1, depth + 1)?;
            v0_parse_path(s, i, depth + 1)
        }
        b'N' => {
            if i + 1 >= s.len() || !s[i + 1].is_ascii_alphabetic() {
                return None;
            }
            let i = v0_parse_path(s, i + 2, depth + 1)?;
            let i = v0_parse_disamb(s, i)?;
            v0_parse_ident(s, i)
        }
        b'I' => {
            let mut i = v0_parse_path(s, i + 1, depth + 1)?;
            while i < s.len() && s[i] != b'E' {
                i = v0_parse_generic_arg(s, i, depth + 1)?;
            }
            if i < s.len() && s[i] == b'E' { Some(i + 1) } else { None }
        }
        b'B' => v0_parse_base62(s, i + 1),
        _ => None,
    }
}

fn v0_parse_generic_arg(s: &[u8], i: usize, depth: usize) -> Option<usize> {
    if i >= s.len() {
        return None;
    }
    match s[i] {
        b'L' => v0_parse_base62(s, i + 1),
        b'K' => v0_parse_const(s, i + 1, depth + 1),
        _ => v0_parse_ty(s, i, depth + 1),
    }
}

fn v0_parse_ty(s: &[u8], i: usize, depth: usize) -> Option<usize> {
    if depth > 256 || i >= s.len() {
        return None;
    }
    match s[i] {
        b'a' | b'b' | b'c' | b'd' | b'e' | b'f' | b'h' | b'i' | b'j' | b'l' | b'm' | b'n' | b'o' | b'p' | b's' | b't' | b'u' | b'v'
        | b'x' | b'y' | b'z' => Some(i + 1),
        b'A' => {
            let i = v0_parse_ty(s, i + 1, depth + 1)?;
            v0_parse_const(s, i, depth + 1)
        }
        b'S' | b'P' | b'O' => v0_parse_ty(s, i + 1, depth + 1),
        b'T' => {
            let mut i = i + 1;
            while i < s.len() && s[i] != b'E' {
                i = v0_parse_ty(s, i, depth + 1)?;
            }
            if i < s.len() && s[i] == b'E' { Some(i + 1) } else { None }
        }
        b'R' | b'Q' => {
            let mut i = i + 1;
            if i < s.len() && s[i] == b'L' {
                i = v0_parse_base62(s, i + 1)?;
            }
            v0_parse_ty(s, i, depth + 1)
        }
        b'F' => {
            let mut i = i + 1;
            if i < s.len() && s[i] == b'G' {
                i = v0_parse_base62(s, i + 1)?;
            }
            if i < s.len() && s[i] == b'U' {
                i += 1;
            }
            if i < s.len() && s[i] == b'K' {
                i += 1;
                if i < s.len() && s[i] == b'C' {
                    i += 1;
                } else {
                    i = v0_parse_ident(s, i)?;
                }
            }
            while i < s.len() && s[i] != b'E' {
                i = v0_parse_ty(s, i, depth + 1)?;
            }
            if i < s.len() && s[i] == b'E' {
                v0_parse_ty(s, i + 1, depth + 1)
            } else {
                None
            }
        }
        b'D' => {
            let mut i = i + 1;
            if i < s.len() && s[i] == b'G' {
                i = v0_parse_base62(s, i + 1)?;
            }
            while i < s.len() && s[i] != b'E' {
                i = v0_parse_path(s, i, depth + 1)?;
                while i < s.len() && s[i] == b'p' {
                    i = v0_parse_ident(s, i + 1)?;
                    i = v0_parse_ty(s, i, depth + 1)?;
                }
            }
            if i >= s.len() || s[i] != b'E' {
                return None;
            }
            i += 1;
            if i < s.len() && s[i] == b'L' {
                v0_parse_base62(s, i + 1)
            } else {
                None
            }
        }
        b'W' => {
            let i = v0_parse_ty(s, i + 1, depth + 1)?;
            let i = v0_parse_const(s, i, depth + 1)?;
            v0_parse_const(s, i, depth + 1)
        }
        _ => v0_parse_path(s, i, depth + 1),
    }
}

fn v0_parse_const(s: &[u8], i: usize, depth: usize) -> Option<usize> {
    if depth > 256 || i >= s.len() {
        return None;
    }
    match s[i] {
        b'p' => Some(i + 1),
        b'B' => v0_parse_base62(s, i + 1),
        b'A' | b'T' => {
            let mut i = i + 1;
            while i < s.len() && s[i] != b'E' {
                i = v0_parse_const(s, i, depth + 1)?;
            }
            if i < s.len() && s[i] == b'E' { Some(i + 1) } else { None }
        }
        b'V' => {
            let i = v0_parse_path(s, i + 1, depth + 1)?;
            if i >= s.len() {
                return None;
            }
            match s[i] {
                b'U' => Some(i + 1),
                b'T' => {
                    let mut i = i + 1;
                    while i < s.len() && s[i] != b'E' {
                        i = v0_parse_const(s, i, depth + 1)?;
                    }
                    if i < s.len() && s[i] == b'E' { Some(i + 1) } else { None }
                }
                b'S' => {
                    let mut i = i + 1;
                    while i < s.len() && s[i] != b'E' {
                        i = v0_parse_disamb(s, i)?;
                        i = v0_parse_ident(s, i)?;
                        i = v0_parse_const(s, i, depth + 1)?;
                    }
                    if i < s.len() && s[i] == b'E' { Some(i + 1) } else { None }
                }
                _ => None,
            }
        }
        b'R' | b'Q' => v0_parse_const(s, i + 1, depth + 1),
        b'a' | b'b' | b'c' | b'h' | b'i' | b'j' | b'l' | b'm' | b'n' | b'o' | b's' | b't' | b'x' | b'y' | b'e' => {
            let mut i = i + 1;
            if i < s.len() && s[i] == b'n' {
                i += 1;
            }
            let start = i;
            while i < s.len() && (s[i].is_ascii_digit() || matches!(s[i], b'a'..=b'f')) {
                i += 1;
            }
            if i > start && i < s.len() && s[i] == b'_' {
                Some(i + 1)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn v0_instantiating_suffix(rem: &[u8]) -> Option<&[u8]> {
    if rem.is_empty() || rem[0] == b'.' || rem[0] == b'$' {
        return Some(rem);
    }
    if rem[0] != b'C' && rem[0] != b'B' {
        return None;
    }
    let end = v0_parse_path(rem, 0, 0)?;
    let tail = &rem[end..];
    if tail.is_empty() || tail[0] == b'.' || tail[0] == b'$' {
        Some(tail)
    } else {
        None
    }
}

fn v0_base_and_suffix(sym: &[u8]) -> Option<(&[u8], &[u8])> {
    if !sym.starts_with(b"_R") {
        return None;
    }
    let mut i = 2;
    while i < sym.len() && sym[i].is_ascii_digit() {
        i += 1;
    }
    let end_path = v0_parse_path(sym, i, 0)?;
    let vendor = v0_instantiating_suffix(&sym[end_path..])?;
    Some((&sym[..end_path], vendor))
}

fn v0_parse_base62_val(s: &[u8], mut i: usize) -> Option<(usize, usize)> {
    if i >= s.len() {
        return None;
    }
    if s[i] == b'_' {
        return Some((0, i + 1));
    }
    let mut val = 0usize;
    while i < s.len() && s[i] != b'_' {
        let d = match s[i] {
            b'0'..=b'9' => (s[i] - b'0') as usize,
            b'a'..=b'z' => (s[i] - b'a') as usize + 10,
            b'A'..=b'Z' => (s[i] - b'A') as usize + 36,
            _ => return None,
        };
        val = val.checked_mul(62)?.checked_add(d)?;
        i += 1;
    }
    if i >= s.len() || s[i] != b'_' {
        return None;
    }
    Some((val.checked_add(1)?, i + 1))
}

fn v0_parse_ident_bytes(s: &[u8], mut i: usize) -> Option<&[u8]> {
    if i < s.len() && s[i] == b'u' {
        i += 1;
    }
    if i >= s.len() || !s[i].is_ascii_digit() {
        return None;
    }
    let len = if s[i] == b'0' {
        i += 1;
        0usize
    } else {
        let mut n = 0usize;
        while i < s.len() && s[i].is_ascii_digit() {
            n = n.checked_mul(10)?.checked_add((s[i] - b'0') as usize)?;
            i += 1;
        }
        n
    };
    if len > 0 && i < s.len() && s[i] == b'_' {
        i += 1;
    }
    let end = i.checked_add(len)?;
    s.get(i..end)
}

pub(crate) fn v0_instantiating_crate(sym: &str) -> Option<&str> {
    let sb = sym.as_bytes();
    if !sb.starts_with(b"_R") {
        return None;
    }
    let mut i = 2;
    while i < sb.len() && sb[i].is_ascii_digit() {
        i += 1;
    }
    let end_path = v0_parse_path(sb, i, 0)?;
    let rem = &sb[end_path..];
    if rem.is_empty() || rem[0] == b'.' || rem[0] == b'$' {
        return None;
    }
    let crate_bytes = match rem[0] {
        b'C' => rem,
        b'B' => {
            let (off, _) = v0_parse_base62_val(rem, 1)?;
            let target = sb.get(2 + off..)?;
            if *target.first()? != b'C' {
                return None;
            }
            target
        }
        _ => return None,
    };
    let ci = v0_parse_disamb(crate_bytes, 1)?;
    let ident = v0_parse_ident_bytes(crate_bytes, ci)?;
    std::str::from_utf8(ident).ok()
}

pub fn compile_object(module: &nanorust_ir::Module) -> Result<Vec<u8>, String> {
    compile_object_with_opt(module, false)
}

pub fn compile_object_with_opt(module: &nanorust_ir::Module, release: bool) -> Result<Vec<u8>, String> {
    compile_object_with_helpers(module, release, &BTreeMap::new())
}

pub fn host_object_target() -> nanorust_backend::Target {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        nanorust_backend::Target::Aarch64Darwin
    } else if cfg!(target_arch = "aarch64") {
        nanorust_backend::Target::Aarch64Linux
    } else {
        nanorust_backend::Target::X86_64Linux
    }
}

pub fn compile_object_for_target(
    module: &nanorust_ir::Module,
    release: bool,
    helpers: &BTreeMap<String, nanorust_backend::Precompiled>,
    target: nanorust_backend::Target,
) -> Result<Vec<u8>, String> {
    let defined = module.funcs.iter().filter(|f| f.body.is_some()).count();
    let threads = if defined >= 16 {
        crate::program::max_threads().min(defined / 8).max(1)
    } else {
        1
    };
    let opt = if release {
        nanorust_backend::OptLevel::Speed
    } else {
        nanorust_backend::OptLevel::Template
    };
    nanorust_backend::compile_module_threads(module, target, opt, helpers, threads).map_err(|e| format!("codegen failed: {e:?}"))
}

pub fn compile_host_object_with_opt(module: &nanorust_ir::Module, release: bool) -> Result<Vec<u8>, String> {
    compile_object_for_target(module, release, &BTreeMap::new(), host_object_target())
}

pub fn compile_host_object_with_helpers(
    module: &nanorust_ir::Module,
    release: bool,
    helpers: &BTreeMap<String, nanorust_backend::Precompiled>,
) -> Result<Vec<u8>, String> {
    compile_object_for_target(module, release, helpers, host_object_target())
}

pub fn compile_object_with_helpers(
    module: &nanorust_ir::Module,
    release: bool,
    helpers: &BTreeMap<String, nanorust_backend::Precompiled>,
) -> Result<Vec<u8>, String> {
    let target = if cfg!(target_arch = "aarch64") {
        nanorust_backend::Target::Aarch64Linux
    } else {
        nanorust_backend::Target::X86_64Linux
    };
    compile_object_for_target(module, release, helpers, target)
}

#[derive(Default)]
struct FastHasher(u64);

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

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(HASH_MULTIPLIER);
    }
}

fn hash_bytes(parts: &[&[u8]]) -> u64 {
    let mut hasher = FastHasher::default();
    for part in parts {
        hasher.write_u64(part.len() as u64);
        hasher.write(part);
    }
    hasher.finish()
}

fn symbol_key(name: &[u8], version: &[u8]) -> u64 {
    hash_bytes(&[name, version])
}

fn symbol_check(name: &[u8], version: &[u8]) -> u64 {
    hash_bytes(&[CHECK_SEED, version, name, CHECK_SEED])
}

fn u16_at(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(bytes[at..at + 2].try_into().expect("u16"))
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("u32"))
}

fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().expect("u64"))
}

fn i64_at(bytes: &[u8], at: usize) -> i64 {
    i64::from_le_bytes(bytes[at..at + 8].try_into().expect("i64"))
}

fn align_up(value: u64, align: u64) -> u64 {
    let align = align.max(1);
    (value + align - 1) & !(align - 1)
}

fn stable_directory(path: &str) -> std::path::PathBuf {
    let path = Path::new(path);
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    match parent.file_name() {
        Some(name) if name == "out" => parent.parent().unwrap_or(parent).to_path_buf(),
        _ => parent.to_path_buf(),
    }
}

fn stable_path(path: &str, suffix: &str) -> String {
    let name = Path::new(path)
        .file_name()
        .map_or_else(|| "a.out".into(), |name| name.to_string_lossy().into_owned());
    stable_directory(path)
        .join(format!("{name}.{suffix}"))
        .to_string_lossy()
        .into_owned()
}

fn identity_of(path: &str) -> Option<[u64; 3]> {
    let metadata = std::fs::metadata(path).ok()?;
    if !metadata.is_file() {
        return None;
    }
    let mtime = (metadata.mtime() as u64)
        .wrapping_mul(1_000_000_000)
        .wrapping_add(metadata.mtime_nsec() as u64);
    Some([metadata.len(), mtime, metadata.ino()])
}

pub fn find_state_for_binary(binary: &Path) -> Result<(String, String), String> {
    let bin_str = binary.to_string_lossy().into_owned();
    let direct_state = stable_path(&bin_str, "nanorust-link");
    let direct_image = stable_path(&bin_str, "nanorust-image");
    if Path::new(&direct_state).is_file() && Path::new(&direct_image).is_file() {
        return Ok((direct_state, direct_image));
    }
    let meta = std::fs::metadata(binary).map_err(|e| format!("{}: {e}", binary.display()))?;
    let ino = meta.ino();
    let stem = binary
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| format!("invalid binary name: {}", binary.display()))?;
    let parent = binary.parent().unwrap_or(Path::new("."));
    let build_dir = parent.join("build");
    if build_dir.is_dir() {
        let mut build_candidates: Vec<(String, String)> = Vec::new();
        if let Ok(pkgs) = std::fs::read_dir(&build_dir) {
            for pkg in pkgs.filter_map(Result::ok) {
                let Ok(hashes) = std::fs::read_dir(pkg.path()) else { continue };
                for hash in hashes.filter_map(Result::ok) {
                    let Ok(files) = std::fs::read_dir(hash.path()) else { continue };
                    for entry in files.filter_map(Result::ok) {
                        let name = entry.file_name().to_string_lossy().into_owned();
                        if let Some(base) = name.strip_suffix(".nanorust-link") {
                            let img = hash.path().join(format!("{base}.nanorust-image"));
                            if let Ok(im) = std::fs::metadata(&img) {
                                if im.ino() == ino {
                                    return Ok((entry.path().to_string_lossy().into_owned(), img.to_string_lossy().into_owned()));
                                }
                                if base == stem || base == stem.replace('-', "_") {
                                    build_candidates
                                        .push((entry.path().to_string_lossy().into_owned(), img.to_string_lossy().into_owned()));
                                }
                            }
                        }
                    }
                }
            }
        }
        if build_candidates.len() == 1 {
            return Ok(build_candidates.remove(0));
        }
    }
    let deps_dir = parent.join("deps");
    if deps_dir.is_dir() {
        let prefix = format!("{stem}-");
        let alt = format!("{}-", stem.replace('-', "_"));
        let mut candidates: Vec<(String, String)> = Vec::new();
        if let Ok(entries) = std::fs::read_dir(&deps_dir) {
            for entry in entries.filter_map(Result::ok) {
                let name = entry.file_name().to_string_lossy().into_owned();
                if let Some(base) = name.strip_suffix(".nanorust-link")
                    && (base == stem || base.starts_with(&prefix) || base.starts_with(&alt))
                {
                    let img = deps_dir.join(format!("{base}.nanorust-image"));
                    if let Ok(im) = std::fs::metadata(&img) {
                        if im.ino() == ino {
                            return Ok((entry.path().to_string_lossy().into_owned(), img.to_string_lossy().into_owned()));
                        }
                        candidates.push((entry.path().to_string_lossy().into_owned(), img.to_string_lossy().into_owned()));
                    }
                }
            }
        }
        if candidates.len() == 1 {
            return Ok(candidates.remove(0));
        }
    }
    Err(format!(
        "no nanorust-ld state found for {} (link with nanorust-ld first)",
        binary.display()
    ))
}

#[derive(Clone, Copy)]
struct Header {
    output_bytes: u64,
    tls_start: u64,
    tp_base: u64,
    got_start: u64,
    got_slots: u32,
    tls_ld: u32,
    rela_dyn: u64,
    grow_text: [u64; 3],
    grow_rodata: [u64; 3],
    grow_data: [u64; 3],
    rela_used: u64,
    rela_capacity: u64,
    relasz_address: u64,
    got_capacity: u32,
}

#[derive(Clone, Copy)]
struct SymbolRecord {
    hash: u64,
    check: u64,
    kind: u8,
    value: u64,
    plt: u64,
    dynsym: u32,
    got: u32,
    tls_gd: u32,
    tp_off: u32,
    got_offset: u64,
}

struct LinkState<'a> {
    bytes: &'a [u8],
    header: Header,
    output_identity: [u64; 3],
    symbol_buckets_at: usize,
    symbol_hashes_at: usize,
    symbols_at: usize,
    symbol_count: usize,
    address_buckets_at: usize,
    address_hashes_at: usize,
    addresses_at: usize,
    address_count: usize,
}

impl<'a> LinkState<'a> {
    fn parse(bytes: &'a [u8]) -> Option<Self> {
        let header_end = MAGIC.len() + HEADER_WORDS * 8;
        if bytes.len() < header_end + IDENTITY_BYTES || &bytes[..MAGIC.len()] != MAGIC {
            return None;
        }
        let body = bytes.len() - IDENTITY_BYTES;
        let output_identity = [u64_at(bytes, body), u64_at(bytes, body + 8), u64_at(bytes, body + 16)];
        let field = |index: usize| u64_at(bytes, MAGIC.len() + index * 8);
        let triple = |first: usize| [field(first), field(first + 1), field(first + 2)];
        let header = Header {
            output_bytes: field(1),
            tls_start: field(2),
            tp_base: field(3),
            got_start: field(4),
            got_slots: u32::try_from(field(5)).ok()?,
            tls_ld: u32::try_from(field(6)).ok()?,
            rela_dyn: field(9),
            grow_text: triple(11),
            grow_rodata: triple(14),
            grow_data: triple(17),
            rela_used: field(23),
            rela_capacity: field(24),
            relasz_address: field(25),
            got_capacity: u32::try_from(field(26)).ok()?,
        };
        let counts: Vec<usize> = (0..COUNT_FIELDS)
            .map(|slot| usize::try_from(field(COUNTS_FIRST + slot)).ok())
            .collect::<Option<Vec<_>>>()?;
        let mut at = header_end;
        let mut region = |count: usize, size: usize| -> Option<usize> {
            let start = at;
            at = at.checked_add(count.checked_mul(size)?)?;
            Some(start)
        };
        let _ = region(counts[0], INPUT_BYTES)?;
        let _ = region(counts[1], OBJECT_BYTES)?;
        let _ = region(counts[2], PLACED_BYTES)?;
        let _ = region(counts[3], DYNAMIC_BYTES)?;
        let _ = region(counts[4], GROUP_BYTES)?;
        let symbol_buckets_at = if counts[5] >= BUCKET_MIN { region(BUCKETS + 1, 4)? } else { 0 };
        let symbol_hashes_at = region(counts[5], 8)?;
        let symbols_at = region(counts[5], SYMBOL_RECORD_BYTES)?;
        let _ = region(counts[6], 1)?;
        let _ = region(counts[7], FUNCTION_BYTES)?;
        let address_buckets_at = if counts[8] >= BUCKET_MIN { region(BUCKETS + 1, 4)? } else { 0 };
        let address_hashes_at = region(counts[8], 8)?;
        let addresses_at = region(counts[8], ADDRESS_RECORD_BYTES)?;
        let _ = region(counts[9], DIGEST_BYTES)?;
        if at != body {
            return None;
        }
        Some(LinkState {
            bytes,
            header,
            output_identity,
            symbol_buckets_at,
            symbol_hashes_at,
            symbols_at,
            symbol_count: counts[5],
            address_buckets_at,
            address_hashes_at,
            addresses_at,
            address_count: counts[8],
        })
    }

    fn bucket_range(&self, buckets_at: usize, count: usize, hash: u64) -> (usize, usize) {
        if buckets_at == 0 {
            return (0, count);
        }
        let bucket = (hash >> BUCKET_SHIFT) as usize;
        let low = u32_at(self.bytes, buckets_at + bucket * 4) as usize;
        let high = u32_at(self.bytes, buckets_at + (bucket + 1) * 4) as usize;
        (low, high)
    }

    fn symbol_at(&self, index: usize) -> SymbolRecord {
        let hash = u64_at(self.bytes, self.symbol_hashes_at + index * 8);
        let at = self.symbols_at + index * SYMBOL_RECORD_BYTES;
        SymbolRecord {
            hash,
            check: u64_at(self.bytes, at),
            kind: u64_at(self.bytes, at + 8) as u8,
            value: u64_at(self.bytes, at + 16),
            plt: u64_at(self.bytes, at + 24),
            dynsym: u32_at(self.bytes, at + 32),
            got: u32_at(self.bytes, at + 36),
            tls_gd: u32_at(self.bytes, at + 40),
            tp_off: u32_at(self.bytes, at + 44),
            got_offset: (at + 36) as u64,
        }
    }

    fn symbol(&self, name: &[u8], version: &[u8]) -> Option<SymbolRecord> {
        let hash = symbol_key(name, version);
        let check = symbol_check(name, version);
        let (mut low, mut high) = self.bucket_range(self.symbol_buckets_at, self.symbol_count, hash);
        while low < high {
            let middle = (low + high) / 2;
            if u64_at(self.bytes, self.symbol_hashes_at + middle * 8) < hash {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        (low..self.symbol_count)
            .take_while(|&index| u64_at(self.bytes, self.symbol_hashes_at + index * 8) == hash)
            .find(|&index| u64_at(self.bytes, self.symbols_at + index * SYMBOL_RECORD_BYTES) == check)
            .map(|index| self.symbol_at(index))
    }

    fn address(&self, name: &[u8], version: &[u8]) -> Option<(u64, u32, u64)> {
        let hash = symbol_key(name, version);
        let check = symbol_check(name, version);
        let (mut low, mut high) = self.bucket_range(self.address_buckets_at, self.address_count, hash);
        while low < high {
            let middle = (low + high) / 2;
            let h = u64_at(self.bytes, self.address_hashes_at + middle * 8);
            let c = u64_at(self.bytes, self.addresses_at + middle * ADDRESS_RECORD_BYTES);
            if (h, c) < (hash, check) {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        if low < self.address_count {
            let h = u64_at(self.bytes, self.address_hashes_at + low * 8);
            let at = self.addresses_at + low * ADDRESS_RECORD_BYTES;
            let c = u64_at(self.bytes, at);
            if h == hash && c == check {
                return Some((u64_at(self.bytes, at + 8), u64_at(self.bytes, at + 16) as u32, (at + 16) as u64));
            }
        }
        None
    }
}

struct ElfSection {
    kind: u32,
    flags: u64,
    offset: usize,
    size: usize,
    link: usize,
    info: usize,
    align: u64,
}

struct ElfSym<'a> {
    name: &'a [u8],
    bind: u8,
    kind: u8,
    shndx: u16,
    value: u64,
}

#[derive(Clone, Copy)]
enum Resolved {
    Address(u64),
    Absolute(u64),
    Shared { plt: u64, dynsym: u32 },
    Zero,
}

fn cstr(table: &[u8], off: usize) -> &[u8] {
    if off >= table.len() {
        return b"";
    }
    let end = table[off..].iter().position(|&b| b == 0).unwrap_or(table.len() - off);
    &table[off..off + end]
}

fn split_version(name: &[u8]) -> (&[u8], &[u8]) {
    match name.iter().position(|&b| b == b'@') {
        Some(at) => {
            let ver = &name[at + 1..];
            (&name[..at], ver.strip_prefix(b"@").unwrap_or(ver))
        }
        None => (name, b""),
    }
}

fn write_i32(bytes: &mut [u8], at: usize, value: i64) -> Result<(), String> {
    if value < i32::MIN as i64 || value > i32::MAX as i64 {
        return Err(format!("relocation overflow: {value}"));
    }
    bytes[at..at + 4].copy_from_slice(&(value as i32).to_le_bytes());
    Ok(())
}

fn grow(header: &mut Header, flags: u64, size: u64, align: u64) -> Result<u64, String> {
    let region = if flags & SHF_EXECINSTR != 0 {
        &mut header.grow_text
    } else if flags & SHF_WRITE == 0 {
        &mut header.grow_rodata
    } else {
        &mut header.grow_data
    };
    let offset = align_up(region[2], align.max(1));
    if offset + size > region[1] {
        return Err(format!(
            "patch arena full ({} of {} bytes used, {size} more requested)",
            region[2], region[1]
        ));
    }
    region[2] = offset + size;
    Ok(region[0] + offset)
}

pub fn patch_binary(delta_obj: &[u8], binary: &Path) -> Result<PatchReport, String> {
    patch_binary_with(delta_obj, binary, &[], true)
}

pub fn patch_binary_with(
    delta_obj: &[u8],
    binary: &Path,
    extra_copies: &[&Path],
    require_all_symbols: bool,
) -> Result<PatchReport, String> {
    let mut symtab = LocalSymtab::new();
    if delta_obj.len() < 64 || &delta_obj[0..4] != b"\x7fELF" || delta_obj[4] != 2 || delta_obj[5] != 1 {
        return Err("delta object is not ELF64 little-endian".to_string());
    }
    let (state_path, image_path) = find_state_for_binary(binary)?;
    let state_bytes = crate::import::map_file(Path::new(&state_path)).ok_or_else(|| format!("{state_path}: unreadable"))?;
    let state = LinkState::parse(state_bytes).ok_or_else(|| format!("{state_path}: unreadable NRLINK07 state"))?;
    let current_id = identity_of(&image_path).ok_or_else(|| format!("{image_path}: missing image"))?;
    if current_id[0] != state.header.output_bytes {
        return Err(format!(
            "{image_path}: size {} != expected {}",
            current_id[0], state.header.output_bytes
        ));
    }
    let mut header = state.header;
    let _ = state.output_identity;

    let shoff = u64_at(delta_obj, 40) as usize;
    let shentsize = u16_at(delta_obj, 58) as usize;
    let shnum = u16_at(delta_obj, 60) as usize;
    if shentsize < 64 || shoff + shnum * shentsize > delta_obj.len() {
        return Err("truncated ELF section headers".to_string());
    }
    let mut sections = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let base = shoff + i * shentsize;
        sections.push(ElfSection {
            kind: u32_at(delta_obj, base + 4),
            flags: u64_at(delta_obj, base + 8),
            offset: u64_at(delta_obj, base + 24) as usize,
            size: u64_at(delta_obj, base + 32) as usize,
            link: u32_at(delta_obj, base + 40) as usize,
            info: u32_at(delta_obj, base + 44) as usize,
            align: u64_at(delta_obj, base + 48),
        });
    }
    let symtab_idx = sections
        .iter()
        .position(|s| s.kind == SHT_SYMTAB)
        .ok_or("delta object has no symbol table")?;
    let strtab_idx = sections[symtab_idx].link;
    let strtab = &delta_obj[sections[strtab_idx].offset..sections[strtab_idx].offset + sections[strtab_idx].size];
    let sym_bytes = &delta_obj[sections[symtab_idx].offset..sections[symtab_idx].offset + sections[symtab_idx].size];
    let sym_count = sym_bytes.len() / 24;
    let mut syms = Vec::with_capacity(sym_count);
    for i in 0..sym_count {
        let b = i * 24;
        let name_off = u32_at(sym_bytes, b) as usize;
        let info = sym_bytes[b + 4];
        let shndx = u16_at(sym_bytes, b + 6);
        let value = u64_at(sym_bytes, b + 8);
        syms.push(ElfSym {
            name: cstr(strtab, name_off),
            bind: info >> 4,
            kind: info & 0xf,
            shndx,
            value,
        });
    }

    let mut skip_sec = DenseBitSet::new_empty(shnum);
    if !require_all_symbols {
        let mut sec_funcs: Vec<Vec<&[u8]>> = vec![Vec::new(); shnum];
        for sym in &syms {
            let si = sym.shndx as usize;
            if sym.shndx != 0
                && si < shnum
                && !sym.name.is_empty()
                && matches!(sym.bind, STB_GLOBAL | STB_WEAK)
                && (sym.kind == STT_FUNC || (sections[si].flags & SHF_EXECINSTR != 0))
            {
                sec_funcs[si].push(sym.name);
            }
        }
        for (idx, names) in sec_funcs.iter().enumerate() {
            if names.is_empty() {
                continue;
            }
            let any_in_binary = names.iter().any(|&raw| {
                let (name, ver) = split_version(raw);
                state.symbol(name, ver).is_some_and(|r| r.kind == SYMBOL_DEFINED)
                    || state.address(name, ver).is_some()
                    || symtab.get(&image_path, name).is_some()
                    || v0_base_and_suffix(name).is_some_and(|(base, vendor)| {
                        vendor.is_empty()
                            && (state.symbol(base, ver).is_some_and(|r| r.kind == SYMBOL_DEFINED) || state.address(base, ver).is_some())
                    })
                    || symtab.get_v0_instantiation(&image_path, name).is_some()
            });
            if !any_in_binary {
                skip_sec.insert(idx);
            }
        }
    }

    let mut sec_addrs: Vec<Option<u64>> = vec![None; shnum];
    let mut sec_data: Vec<Option<Vec<u8>>> = vec![None; shnum];
    for (idx, sec) in sections.iter().enumerate() {
        if sec.flags & SHF_ALLOC == 0 || sec.size == 0 || skip_sec.contains(idx) {
            continue;
        }
        let addr = grow(&mut header, sec.flags, sec.size as u64, sec.align)?;
        let bytes = if sec.kind == SHT_NOBITS {
            vec![0u8; sec.size]
        } else {
            delta_obj[sec.offset..sec.offset + sec.size].to_vec()
        };
        sec_addrs[idx] = Some(addr);
        sec_data[idx] = Some(bytes);
    }

    let mut local_defs: BTreeMap<&[u8], u64> = BTreeMap::new();
    let mut patched_funcs: Vec<(&[u8], u64)> = Vec::new();
    for sym in &syms {
        if sym.shndx != 0
            && (sym.shndx as usize) < shnum
            && let Some(base) = sec_addrs[sym.shndx as usize]
        {
            let addr = base + sym.value;
            if !sym.name.is_empty() && matches!(sym.bind, STB_GLOBAL | STB_WEAK) {
                local_defs.insert(sym.name, addr);
                if sym.kind == STT_FUNC || (sections[sym.shndx as usize].flags & SHF_EXECINSTR != 0) {
                    patched_funcs.push((sym.name, addr));
                }
            }
        }
    }
    if patched_funcs.is_empty() {
        if !require_all_symbols {
            return Ok(PatchReport {
                patched_symbols: 0,
                bytes_written: 0,
                image_path,
            });
        }
        return Err("delta object defines no functions to patch".to_string());
    }

    let mut got_assigned: BTreeMap<(u64, u64), u32> = BTreeMap::new();
    let mut new_got_slots: Vec<(u32, Resolved, u64)> = Vec::new();
    let mut dyn_relative: Vec<(u64, u64, i64)> = Vec::new();
    let mut dyn_symbolic: Vec<(u64, u64, i64)> = Vec::new();
    let mut state_edits: Vec<(u64, Vec<u8>)> = Vec::new();

    for rela_sec in &sections {
        if rela_sec.kind != SHT_RELA {
            continue;
        }
        let target_idx = rela_sec.info;
        let Some(target_base) = sec_addrs.get(target_idx).copied().flatten() else {
            continue;
        };
        let writable = sections[target_idx].flags & SHF_WRITE != 0;
        let bytes = sec_data[target_idx].as_mut().expect("target section data");
        let rbytes = &delta_obj[rela_sec.offset..rela_sec.offset + rela_sec.size];
        let count = rbytes.len() / RELA_BYTES;
        for i in 0..count {
            let b = i * RELA_BYTES;
            let r_offset = u64_at(rbytes, b) as usize;
            let r_info = u64_at(rbytes, b + 8);
            let r_addend = i64_at(rbytes, b + 16);
            let sym_idx = (r_info >> 32) as usize;
            let r_type = (r_info & 0xffff_ffff) as u32;
            let sym = &syms[sym_idx];
            let (resolved, record): (Resolved, Option<SymbolRecord>) = if sym.shndx != 0 && (sym.shndx as usize) < shnum {
                if skip_sec.contains(sym.shndx as usize) {
                    continue;
                }
                let base = sec_addrs[sym.shndx as usize].ok_or("reloc targets unallocated section")?;
                (Resolved::Address(base + sym.value), None)
            } else if let Some(&addr) = local_defs.get(sym.name) {
                (Resolved::Address(addr), None)
            } else {
                let (name, ver) = split_version(sym.name);
                if let Some(rec) = state.symbol(name, ver) {
                    match rec.kind {
                        SYMBOL_DEFINED => (Resolved::Address(rec.value), Some(rec)),
                        SYMBOL_ABSOLUTE => (Resolved::Absolute(rec.value), Some(rec)),
                        SYMBOL_SHARED => (
                            Resolved::Shared {
                                plt: rec.plt,
                                dynsym: rec.dynsym,
                            },
                            Some(rec),
                        ),
                        SYMBOL_UNDEFINED => (Resolved::Zero, Some(rec)),
                        _ => {
                            if let Some((addr, got, got_off)) = state.address(name, ver) {
                                let synth = SymbolRecord {
                                    hash: symbol_key(name, ver),
                                    check: symbol_check(name, ver),
                                    kind: SYMBOL_DEFINED,
                                    value: addr,
                                    plt: 0,
                                    dynsym: NONE,
                                    got,
                                    tls_gd: NONE,
                                    tp_off: NONE,
                                    got_offset: got_off,
                                };
                                (Resolved::Address(addr), Some(synth))
                            } else if let Some(addr) = symtab.get(&image_path, name) {
                                (Resolved::Address(addr), None)
                            } else {
                                return Err(format!("unplaced symbol: {}", String::from_utf8_lossy(sym.name)));
                            }
                        }
                    }
                } else if let Some((addr, got, got_off)) = state.address(name, ver) {
                    let synth = SymbolRecord {
                        hash: symbol_key(name, ver),
                        check: symbol_check(name, ver),
                        kind: SYMBOL_DEFINED,
                        value: addr,
                        plt: 0,
                        dynsym: NONE,
                        got,
                        tls_gd: NONE,
                        tp_off: NONE,
                        got_offset: got_off,
                    };
                    (Resolved::Address(addr), Some(synth))
                } else if let Some(addr) = symtab.get(&image_path, name) {
                    (Resolved::Address(addr), None)
                } else if let Some((base, vendor)) = v0_base_and_suffix(name)
                    && vendor.is_empty()
                    && base != name
                    && let Some(rec) = state.symbol(base, ver)
                    && rec.kind == SYMBOL_DEFINED
                {
                    (Resolved::Address(rec.value), Some(rec))
                } else if let Some((base, vendor)) = v0_base_and_suffix(name)
                    && vendor.is_empty()
                    && base != name
                    && let Some((addr, _, _)) = state.address(base, ver)
                {
                    (Resolved::Address(addr), None)
                } else if let Some(addr) = symtab.get_v0_instantiation(&image_path, name) {
                    (Resolved::Address(addr), None)
                } else {
                    return Err(format!("undefined symbol in binary: {}", String::from_utf8_lossy(sym.name)));
                }
            };
            let s = match resolved {
                Resolved::Address(v) | Resolved::Absolute(v) => v,
                Resolved::Shared { plt, .. } => plt,
                Resolved::Zero => 0,
            } as i64;
            let place = target_base + r_offset as u64;
            let p = place as i64;
            let a = r_addend;
            match r_type {
                R_X86_64_NONE => {}
                R_X86_64_64 => match resolved {
                    Resolved::Address(_) => {
                        if !writable {
                            return Err("R_X86_64_64 in read-only section".to_string());
                        }
                        dyn_relative.push((place, R_X86_64_RELATIVE as u64, s.wrapping_add(a)));
                        bytes[r_offset..r_offset + 8].copy_from_slice(&(s.wrapping_add(a) as u64).to_le_bytes());
                    }
                    Resolved::Shared { dynsym, .. } => {
                        if !writable || dynsym == NONE {
                            return Err("R_X86_64_64 shared in read-only section".to_string());
                        }
                        dyn_symbolic.push((place, ((dynsym as u64) << 32) | R_X86_64_64 as u64, a));
                        bytes[r_offset..r_offset + 8].copy_from_slice(&0u64.to_le_bytes());
                    }
                    _ => {
                        bytes[r_offset..r_offset + 8].copy_from_slice(&(s.wrapping_add(a) as u64).to_le_bytes());
                    }
                },
                R_X86_64_PC32 | R_X86_64_PLT32 => {
                    if matches!(resolved, Resolved::Shared { .. }) && s == 0 {
                        return Err(format!("shared symbol without PLT: {}", String::from_utf8_lossy(sym.name)));
                    }
                    write_i32(bytes, r_offset, s.wrapping_add(a).wrapping_sub(p))?;
                }
                R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                    let rec = match record {
                        Some(r) => r,
                        None => {
                            let h = symbol_key(sym.name, b"");
                            let c = symbol_check(sym.name, b"");
                            SymbolRecord {
                                hash: h,
                                check: c,
                                kind: SYMBOL_DEFINED,
                                value: s as u64,
                                plt: 0,
                                dynsym: NONE,
                                got: NONE,
                                tls_gd: NONE,
                                tp_off: NONE,
                                got_offset: 0,
                            }
                        }
                    };
                    let slot = if rec.got != NONE && rec.got < header.got_slots {
                        rec.got
                    } else {
                        let key = (rec.hash, rec.check);
                        if let Some(&existing) = got_assigned.get(&key) {
                            existing
                        } else {
                            if header.got_slots >= header.got_capacity {
                                return Err("GOT capacity exhausted".to_string());
                            }
                            let next = header.got_slots;
                            header.got_slots += 1;
                            got_assigned.insert(key, next);
                            new_got_slots.push((next, resolved, rec.got_offset));
                            next
                        }
                    };
                    let got_addr = (header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64;
                    write_i32(bytes, r_offset, got_addr.wrapping_add(a).wrapping_sub(p))?;
                }
                R_X86_64_32 => {
                    let v = u32::try_from(s.wrapping_add(a)).map_err(|_| "R_X86_64_32 overflow")?;
                    bytes[r_offset..r_offset + 4].copy_from_slice(&v.to_le_bytes());
                }
                R_X86_64_32S => {
                    write_i32(bytes, r_offset, s.wrapping_add(a))?;
                }
                R_X86_64_PC64 => {
                    bytes[r_offset..r_offset + 8].copy_from_slice(&(s.wrapping_add(a).wrapping_sub(p) as u64).to_le_bytes());
                }
                R_X86_64_TLSGD => {
                    let slot = record.ok_or("TLSGD record")?.tls_gd;
                    if slot == NONE || slot >= header.got_slots {
                        return Err("TLSGD slot missing".to_string());
                    }
                    let got = (header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64;
                    write_i32(bytes, r_offset, got.wrapping_add(a).wrapping_sub(p))?;
                }
                R_X86_64_TLSLD => {
                    if header.tls_ld == NONE || header.tls_ld >= header.got_slots {
                        return Err("TLSLD slot missing".to_string());
                    }
                    let got = (header.got_start + header.tls_ld as u64 * GOT_ENTRY_BYTES) as i64;
                    write_i32(bytes, r_offset, got.wrapping_add(a).wrapping_sub(p))?;
                }
                R_X86_64_GOTTPOFF => {
                    let slot = record.ok_or("GOTTPOFF record")?.tp_off;
                    if slot == NONE || slot >= header.got_slots {
                        return Err("GOTTPOFF slot missing".to_string());
                    }
                    let got = (header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64;
                    write_i32(bytes, r_offset, got.wrapping_add(a).wrapping_sub(p))?;
                }
                R_X86_64_DTPOFF32 => write_i32(bytes, r_offset, s.wrapping_add(a).wrapping_sub(header.tls_start as i64))?,
                R_X86_64_DTPOFF64 => {
                    bytes[r_offset..r_offset + 8]
                        .copy_from_slice(&(s.wrapping_add(a).wrapping_sub(header.tls_start as i64) as u64).to_le_bytes());
                }
                R_X86_64_TPOFF32 => write_i32(bytes, r_offset, s.wrapping_add(a).wrapping_sub(header.tp_base as i64))?,
                R_X86_64_GOTOFF64 => {
                    bytes[r_offset..r_offset + 8]
                        .copy_from_slice(&(s.wrapping_add(a).wrapping_sub(header.got_start as i64) as u64).to_le_bytes());
                }
                R_X86_64_GOTPC32 => write_i32(bytes, r_offset, (header.got_start as i64).wrapping_add(a).wrapping_sub(p))?,
                R_X86_64_GOTPC64 => {
                    bytes[r_offset..r_offset + 8]
                        .copy_from_slice(&((header.got_start as i64).wrapping_add(a).wrapping_sub(p) as u64).to_le_bytes());
                }
                R_X86_64_GOT32 => return Err("unsupported R_X86_64_GOT32".to_string()),
                _ => return Err(format!("unsupported x86-64 relocation type {r_type}")),
            }
        }
    }

    let mut writes: Vec<(u64, Vec<u8>)> = Vec::new();
    for (addr, data) in sec_addrs.into_iter().zip(sec_data) {
        if let (Some(addr), Some(bytes)) = (addr, data) {
            writes.push((addr, bytes));
        }
    }
    for (slot, resolved, got_offset) in new_got_slots {
        let at = header.got_start + slot as u64 * GOT_ENTRY_BYTES;
        let val = match resolved {
            Resolved::Address(v) => {
                dyn_relative.push((at, R_X86_64_RELATIVE as u64, v as i64));
                v
            }
            Resolved::Shared { dynsym, .. } => {
                dyn_symbolic.push((at, ((dynsym as u64) << 32) | R_X86_64_GLOB_DAT as u64, 0));
                0
            }
            Resolved::Absolute(v) => v,
            Resolved::Zero => 0,
        };
        writes.push((at, val.to_le_bytes().to_vec()));
        if got_offset != 0 {
            state_edits.push((got_offset, slot.to_le_bytes().to_vec()));
        }
    }

    let mut patched_count = 0usize;
    for (name, new_addr) in patched_funcs {
        let mut old_addrs: BTreeSet<u64> = BTreeSet::new();
        if let Some(rec) = state.symbol(name, b"")
            && rec.kind == SYMBOL_DEFINED
        {
            old_addrs.insert(rec.value);
        } else if let Some((addr, _, _)) = state.address(name, b"") {
            old_addrs.insert(addr);
        } else if let Some(addr) = symtab.get(&image_path, name) {
            old_addrs.insert(addr);
        }
        if let Some((base, vendor)) = v0_base_and_suffix(name) {
            if vendor.is_empty() && base != name {
                if let Some(rec) = state.symbol(base, b"")
                    && rec.kind == SYMBOL_DEFINED
                {
                    old_addrs.insert(rec.value);
                } else if let Some((addr, _, _)) = state.address(base, b"") {
                    old_addrs.insert(addr);
                }
            }
            for addr in symtab.get_all_v0_instantiations(&image_path, name) {
                old_addrs.insert(addr);
            }
        }
        if old_addrs.is_empty() {
            if !require_all_symbols {
                continue;
            }
            return Err(format!(
                "patched function symbol not found in binary: {}",
                String::from_utf8_lossy(name)
            ));
        }
        for old_addr in old_addrs {
            let delta = (new_addr as i64) - (old_addr as i64 + 5);
            if delta < i32::MIN as i64 || delta > i32::MAX as i64 {
                return Err(format!("trampoline out of range for {}", String::from_utf8_lossy(name)));
            }
            let mut jump = [0u8; 5];
            jump[0] = OPCODE_JUMP;
            jump[1..5].copy_from_slice(&(delta as i32).to_le_bytes());
            writes.push((old_addr, jump.to_vec()));
            patched_count += 1;
        }
    }

    let new_dyn = dyn_relative.len() + dyn_symbolic.len();
    if header.rela_used + new_dyn as u64 > header.rela_capacity {
        return Err("no room for new dynamic relocations".to_string());
    }
    for (offset, info, addend) in dyn_relative.into_iter().chain(dyn_symbolic) {
        let at = header.rela_dyn + header.rela_used * RELA_BYTES as u64;
        let mut entry = [0u8; RELA_BYTES];
        entry[0..8].copy_from_slice(&offset.to_le_bytes());
        entry[8..16].copy_from_slice(&info.to_le_bytes());
        entry[16..24].copy_from_slice(&(addend as u64).to_le_bytes());
        writes.push((at, entry.to_vec()));
        header.rela_used += 1;
    }
    if new_dyn > 0 && header.relasz_address != 0 {
        writes.push((header.relasz_address, (header.rela_used * RELA_BYTES as u64).to_le_bytes().to_vec()));
    }

    for (addr, bytes) in &writes {
        if addr.checked_add(bytes.len() as u64).is_none_or(|end| end > header.output_bytes) {
            return Err("patch write falls outside binary".to_string());
        }
    }

    let bytes_written: usize = writes.iter().map(|(_, b)| b.len()).sum();
    let img_file = OpenOptions::new()
        .read(true)
        .write(true)
        .open(&image_path)
        .map_err(|e| format!("{image_path}: {e}"))?;
    for (addr, bytes) in &writes {
        img_file
            .write_all_at(bytes, *addr)
            .map_err(|e| format!("{image_path}: write at {addr:#x}: {e}"))?;
    }
    let img_ino = img_file.metadata().map(|m| m.ino()).unwrap_or(0);
    drop(img_file);

    let mut written_inos = vec![img_ino];
    for copy_path in std::iter::once(binary).chain(extra_copies.iter().copied()) {
        if let Ok(bm) = std::fs::metadata(copy_path)
            && !written_inos.contains(&bm.ino())
            && bm.len() == header.output_bytes
        {
            let bin_file = OpenOptions::new()
                .read(true)
                .write(true)
                .open(copy_path)
                .map_err(|e| format!("{}: {e}", copy_path.display()))?;
            for (addr, bytes) in &writes {
                bin_file
                    .write_all_at(bytes, *addr)
                    .map_err(|e| format!("{}: write at {addr:#x}: {e}", copy_path.display()))?;
            }
            written_inos.push(bm.ino());
        }
    }

    let new_id = identity_of(&image_path).ok_or_else(|| format!("{image_path}: stat after patch"))?;
    let state_file = OpenOptions::new()
        .read(true)
        .write(true)
        .open(&state_path)
        .map_err(|e| format!("{state_path}: {e}"))?;
    let write_word = |slot: usize, val: u64| -> Result<(), String> {
        let off = (MAGIC.len() + slot * 8) as u64;
        state_file
            .write_all_at(&val.to_le_bytes(), off)
            .map_err(|e| format!("{state_path}: {e}"))
    };
    write_word(5, header.got_slots as u64)?;
    for (i, &w) in header.grow_text.iter().enumerate() {
        write_word(11 + i, w)?;
    }
    for (i, &w) in header.grow_rodata.iter().enumerate() {
        write_word(14 + i, w)?;
    }
    for (i, &w) in header.grow_data.iter().enumerate() {
        write_word(17 + i, w)?;
    }
    write_word(23, header.rela_used)?;
    for (off, bytes) in &state_edits {
        state_file.write_all_at(bytes, *off).map_err(|e| format!("{state_path}: {e}"))?;
    }
    let trailer: Vec<u8> = new_id.iter().flat_map(|v| v.to_le_bytes()).collect();
    state_file
        .write_all_at(&trailer, (state_bytes.len() - IDENTITY_BYTES) as u64)
        .map_err(|e| format!("{state_path}: {e}"))?;

    Ok(PatchReport {
        patched_symbols: patched_count,
        bytes_written,
        image_path,
    })
}
