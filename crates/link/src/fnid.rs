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

const M0: u64 = 0x9e37_79b9_7f4a_7c15;
const M1: u64 = 0xc2b2_ae3d_27d4_eb4f;
const M2: u64 = 0x1656_67b1_9e37_79f9;
const M3: u64 = 0x517c_c1b7_2722_0a95;

#[inline]
fn mix_word(h0: &mut u64, h1: &mut u64, word: u64) {
    *h0 = (*h0 ^ word).wrapping_mul(M3).rotate_left(27);
    *h1 = (*h1 ^ word.wrapping_mul(M1)).wrapping_mul(M0).rotate_left(31);
}

#[inline]
fn mix_bytes(h0: &mut u64, h1: &mut u64, bytes: &[u8]) {
    mix_word(h0, h1, bytes.len() as u64);
    let (blocks, tail) = bytes.as_chunks::<32>();
    if !blocks.is_empty() {
        let mut s0 = *h0;
        let mut s1 = *h1;
        let mut s2 = *h0 ^ M2;
        let mut s3 = *h1 ^ M1;
        for block in blocks {
            let w0 = u64::from_le_bytes([block[0], block[1], block[2], block[3], block[4], block[5], block[6], block[7]]);
            let w1 = u64::from_le_bytes([block[8], block[9], block[10], block[11], block[12], block[13], block[14], block[15]]);
            let w2 = u64::from_le_bytes([
                block[16], block[17], block[18], block[19], block[20], block[21], block[22], block[23],
            ]);
            let w3 = u64::from_le_bytes([
                block[24], block[25], block[26], block[27], block[28], block[29], block[30], block[31],
            ]);
            s0 = (s0 ^ w0).wrapping_mul(M3).rotate_left(27);
            s1 = (s1 ^ w1).wrapping_mul(M0).rotate_left(31);
            s2 = (s2 ^ w2).wrapping_mul(M1).rotate_left(23);
            s3 = (s3 ^ w3).wrapping_mul(M2).rotate_left(19);
        }
        *h0 = (s0 ^ s2.rotate_left(13)).wrapping_mul(M3);
        *h1 = (s1 ^ s3.rotate_left(17)).wrapping_mul(M0);
    }
    let (words, rest) = tail.as_chunks::<8>();
    for chunk in words {
        mix_word(h0, h1, u64::from_le_bytes(*chunk));
    }
    if !rest.is_empty() {
        let mut buf = [0u8; 8];
        buf[..rest.len()].copy_from_slice(rest);
        mix_word(h0, h1, u64::from_le_bytes(buf));
    }
}

pub(crate) fn section_fingerprint(object: &crate::input::Object, section: u32) -> [u8; KEY_BYTES] {
    let header = object.sections[section as usize];
    let mut h0: u64 = 0xcbf2_9ce4_8422_2325;
    let mut h1: u64 = 0x8422_2325_cbf2_9ce4;
    mix_word(&mut h0, &mut h1, header.size);
    mix_word(&mut h0, &mut h1, header.align);
    mix_word(&mut h0, &mut h1, header.flags);
    let data = object.data(section);
    mix_bytes(&mut h0, &mut h1, data);
    let table = object.relocations(section);
    let count = table.len() / crate::elf::RELA_BYTES;
    mix_word(&mut h0, &mut h1, count as u64);
    for index in 0..count {
        let rela = crate::elf::rela_at(table, index);
        mix_word(&mut h0, &mut h1, rela.offset);
        mix_word(&mut h0, &mut h1, rela.kind as u64);
        mix_word(&mut h0, &mut h1, rela.addend as u64);
        if rela.symbol < object.symbol_count() {
            let sym = object.symbol(rela.symbol);
            let local = rela.symbol < object.first_global || sym.binding() == crate::elf::STB_LOCAL;
            if local && sym.regular() {
                mix_word(&mut h0, &mut h1, 0);
                mix_bytes(&mut h0, &mut h1, object.section_name(sym.shndx));
                mix_word(&mut h0, &mut h1, sym.value);
            } else {
                mix_word(&mut h0, &mut h1, 1);
                mix_bytes(&mut h0, &mut h1, object.symbol_name(&sym));
            }
        }
    }
    h0 ^= h0 >> 33;
    h0 = h0.wrapping_mul(M1);
    h1 ^= h1 >> 33;
    h1 = h1.wrapping_mul(M2);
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
