pub const SECTION: &[u8] = b".nanorust.fnid";
const MAGIC: u32 = u32::from_le_bytes(*b"NRID");
const VERSION: u32 = 1;
const KEY_BYTES: usize = 16;
const ENTRY_FIXED_BYTES: usize = 2 * KEY_BYTES + 4;

fn take<'a>(bytes: &'a [u8], at: &mut usize, count: usize) -> Option<&'a [u8]> {
    let end = at.checked_add(count)?;
    let slice = bytes.get(*at..end)?;
    *at = end;
    Some(slice)
}

fn word(bytes: &[u8], at: &mut usize) -> Option<u32> {
    Some(u32::from_le_bytes(take(bytes, at, 4)?.try_into().ok()?))
}

pub fn decode(bytes: &[u8]) -> Option<Vec<(&[u8], [u8; KEY_BYTES])>> {
    let mut at = 0usize;
    if word(bytes, &mut at)? != MAGIC || word(bytes, &mut at)? != VERSION {
        return None;
    }
    let count = word(bytes, &mut at)? as usize;
    if count.checked_mul(ENTRY_FIXED_BYTES)? > bytes.len() {
        return None;
    }
    let mut entries = Vec::with_capacity(count);
    for _ in 0..count {
        take(bytes, &mut at, KEY_BYTES)?;
        let link: [u8; KEY_BYTES] = take(bytes, &mut at, KEY_BYTES)?.try_into().ok()?;
        let length = word(bytes, &mut at)? as usize;
        entries.push((take(bytes, &mut at, length)?, link));
    }
    if at != bytes.len() {
        return None;
    }
    Some(entries)
}

fn fnv1a_mix(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

pub(crate) fn section_fingerprint(object: &crate::input::Object, section: u32) -> [u8; KEY_BYTES] {
    let header = object.sections[section as usize];
    let mut h0: u64 = 0xcbf2_9ce4_8422_2325;
    let mut h1: u64 = 0x8422_2325_cbf2_9ce4;
    let meta = [header.size, header.align, header.flags];
    for word in meta {
        let le = word.to_le_bytes();
        h0 = fnv1a_mix(h0, &le);
        h1 = fnv1a_mix(h1.rotate_left(13), &le);
    }
    let data = object.data(section);
    h0 = fnv1a_mix(h0, data);
    h1 = fnv1a_mix(h1 ^ (data.len() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15), data);
    let table = object.relocations(section);
    let count = table.len() / crate::elf::RELA_BYTES;
    h0 = fnv1a_mix(h0, &(count as u64).to_le_bytes());
    h1 = fnv1a_mix(h1, &(count as u64).to_le_bytes());
    for index in 0..count {
        let rela = crate::elf::rela_at(table, index);
        let rmeta = [rela.offset, rela.kind as u64, rela.addend as u64];
        for word in rmeta {
            let le = word.to_le_bytes();
            h0 = fnv1a_mix(h0, &le);
            h1 = fnv1a_mix(h1.rotate_left(7), &le);
        }
        if rela.symbol < object.symbol_count() {
            let sym = object.symbol(rela.symbol);
            let local = rela.symbol < object.first_global || sym.binding() == crate::elf::STB_LOCAL;
            if local && sym.regular() {
                let sec_name = object.section_name(sym.shndx);
                h0 = fnv1a_mix(h0, &[0]);
                h0 = fnv1a_mix(h0, sec_name);
                h0 = fnv1a_mix(h0, &sym.value.to_le_bytes());
                h1 = fnv1a_mix(h1, &[0]);
                h1 = fnv1a_mix(h1, sec_name);
                h1 = fnv1a_mix(h1, &sym.value.to_le_bytes());
            } else {
                let sym_name = object.symbol_name(&sym);
                h0 = fnv1a_mix(h0, &[1]);
                h0 = fnv1a_mix(h0, sym_name);
                h1 = fnv1a_mix(h1, &[1]);
                h1 = fnv1a_mix(h1, sym_name);
            }
        }
    }
    let mut out = [0u8; KEY_BYTES];
    out[..8].copy_from_slice(&h0.to_le_bytes());
    out[8..].copy_from_slice(&h1.to_le_bytes());
    if out == [0u8; KEY_BYTES] {
        out[0] = 1;
    }
    out
}

pub fn fingerprint_functions<'a>(object: &'a crate::input::Object<'a>) -> Vec<(&'a [u8], [u8; KEY_BYTES])> {
    if let Some(table) = (0..object.sections.len() as u32).find(|&section| object.name_is(section, SECTION))
        && let Some(entries) = decode(object.data(table))
    {
        return entries;
    }
    let mut name_counts: crate::FastMap<&'a [u8], u32> = crate::FastMap::default();
    let mut section_funcs: Vec<u32> = vec![0; object.sections.len()];
    for index in 1..object.symbol_count() {
        let sym = object.symbol(index);
        if sym.kind() == crate::elf::STT_FUNC && sym.regular() {
            let sec = sym.shndx as usize;
            if object.sections[sec].flags & crate::elf::SHF_EXECINSTR != 0 {
                section_funcs[sec] = section_funcs[sec].saturating_add(1);
                let name = object.symbol_name(&sym);
                if !name.is_empty() {
                    *name_counts.entry(name).or_insert(0) += 1;
                }
            }
        }
    }
    let mut entries = Vec::with_capacity(name_counts.len());
    for index in 1..object.symbol_count() {
        let sym = object.symbol(index);
        if sym.kind() != crate::elf::STT_FUNC || !sym.regular() || sym.value != 0 {
            continue;
        }
        let sec = sym.shndx as usize;
        if object.sections[sec].flags & crate::elf::SHF_EXECINSTR == 0 || section_funcs[sec] != 1 {
            continue;
        }
        let name = object.symbol_name(&sym);
        if name.is_empty() || name_counts.get(name).copied().unwrap_or(0) != 1 {
            continue;
        }
        entries.push((name, section_fingerprint(object, sym.shndx)));
    }
    entries
}
