use crate::align_up;

const ELF_HEADER_SIZE: usize = 64;
const SHDR_SIZE: usize = 64;
const SYM_SIZE: usize = 24;
const RELA_SIZE: usize = 24;
const REL_SIZE: usize = 16;

const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ET_REL: u16 = 1;

const SHT_NULL: u32 = 0;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_NOBITS: u32 = 8;
const SHT_REL: u32 = 9;
const SHT_GROUP: u32 = 17;
const SHT_SYMTAB_SHNDX: u32 = 18;
const SHT_LOOS: u32 = 0x6000_0000;
const SHT_LLVM_CALL_GRAPH_PROFILE: u32 = 0x6fff_4c02;
const SHT_LLVM_ADDRSIG: u32 = 0x6fff_4c03;

const SHF_ALLOC: u64 = 0x2;
const SHF_INFO_LINK: u64 = 0x40;

const SHN_LORESERVE: u16 = 0xff00;
const SHN_XINDEX: u16 = 0xffff;
const STB_LOCAL: u8 = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StripOptions {
    pub strip_bitcode: bool,
    pub strip_debug: bool,
}

#[derive(Clone, Copy)]
struct Shdr {
    name: u32,
    kind: u32,
    flags: u64,
    addr: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    addralign: u64,
    entsize: u64,
}

fn read_u16(bytes: &[u8], at: usize) -> Option<u16> {
    let slice = bytes.get(at..at + 2)?;
    Some(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32(bytes: &[u8], at: usize) -> Option<u32> {
    let slice = bytes.get(at..at + 4)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64(bytes: &[u8], at: usize) -> Option<u64> {
    let slice = bytes.get(at..at + 8)?;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn parse_shdr(bytes: &[u8], at: usize) -> Option<Shdr> {
    Some(Shdr {
        name: read_u32(bytes, at)?,
        kind: read_u32(bytes, at + 4)?,
        flags: read_u64(bytes, at + 8)?,
        addr: read_u64(bytes, at + 16)?,
        offset: read_u64(bytes, at + 24)?,
        size: read_u64(bytes, at + 32)?,
        link: read_u32(bytes, at + 40)?,
        info: read_u32(bytes, at + 44)?,
        addralign: read_u64(bytes, at + 48)?,
        entsize: read_u64(bytes, at + 56)?,
    })
}

fn write_shdr(out: &mut Vec<u8>, sh: &Shdr) {
    out.extend_from_slice(&sh.name.to_le_bytes());
    out.extend_from_slice(&sh.kind.to_le_bytes());
    out.extend_from_slice(&sh.flags.to_le_bytes());
    out.extend_from_slice(&sh.addr.to_le_bytes());
    out.extend_from_slice(&sh.offset.to_le_bytes());
    out.extend_from_slice(&sh.size.to_le_bytes());
    out.extend_from_slice(&sh.link.to_le_bytes());
    out.extend_from_slice(&sh.info.to_le_bytes());
    out.extend_from_slice(&sh.addralign.to_le_bytes());
    out.extend_from_slice(&sh.entsize.to_le_bytes());
}

fn cstr_at(table: &[u8], offset: usize) -> Option<&[u8]> {
    let rest = table.get(offset..)?;
    let end = rest.iter().position(|&b| b == 0)?;
    Some(&rest[..end])
}

fn decode_uleb128(bytes: &[u8], pos: &mut usize) -> Option<u64> {
    let mut result = 0u64;
    let mut shift = 0u32;
    loop {
        let byte = *bytes.get(*pos)?;
        *pos += 1;
        if shift >= 64 {
            return None;
        }
        result |= u64::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return Some(result);
        }
        shift += 7;
    }
}

fn encode_uleb128(mut value: u64, out: &mut Vec<u8>) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if value == 0 {
            break;
        }
    }
}

fn should_drop_section(name: &[u8], sh: &Shdr, options: StripOptions) -> bool {
    if sh.flags & SHF_ALLOC != 0 {
        return false;
    }
    if options.strip_bitcode
        && (matches!(
            name,
            b".nanorust.ir" | b".nanorust.fnid" | b".llvmbc" | b".llvmcmd" | b".nanorust.opt.size" | b".rustc"
        ) || sh.kind == SHT_LLVM_CALL_GRAPH_PROFILE
            || sh.kind == SHT_LLVM_ADDRSIG)
    {
        return true;
    }
    if options.strip_debug && (name.starts_with(b".debug_") || name.starts_with(b".zdebug_") || name.starts_with(b".gnu.debuglto_")) {
        return true;
    }
    false
}

pub fn strip_elf_object(bytes: &[u8], options: StripOptions) -> Option<Vec<u8>> {
    if !options.strip_bitcode && !options.strip_debug {
        return None;
    }
    if bytes.len() < ELF_HEADER_SIZE
        || &bytes[0..4] != b"\x7fELF"
        || bytes[4] != ELFCLASS64
        || bytes[5] != ELFDATA2LSB
        || read_u16(bytes, 16)? != ET_REL
    {
        return None;
    }
    let e_shoff = usize::try_from(read_u64(bytes, 40)?).ok()?;
    let e_shentsize = usize::from(read_u16(bytes, 58)?);
    if e_shoff == 0 || e_shentsize < SHDR_SIZE {
        return None;
    }
    let sh0 = parse_shdr(bytes, e_shoff)?;
    let raw_shnum = read_u16(bytes, 60)?;
    let shnum = if raw_shnum == 0 {
        usize::try_from(sh0.size).ok()?
    } else {
        usize::from(raw_shnum)
    };
    if shnum < 2 {
        return None;
    }
    let raw_shstrndx = read_u16(bytes, 62)?;
    let shstrndx = if raw_shstrndx == SHN_XINDEX {
        usize::try_from(sh0.link).ok()?
    } else {
        usize::from(raw_shstrndx)
    };
    if shstrndx == 0 || shstrndx >= shnum {
        return None;
    }
    let table_end = e_shoff.checked_add(shnum.checked_mul(e_shentsize)?)?;
    if table_end > bytes.len() {
        return None;
    }
    let mut shdrs = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let sh = parse_shdr(bytes, e_shoff + i * e_shentsize)?;
        if sh.kind != SHT_NOBITS && sh.kind != SHT_NULL {
            let start = usize::try_from(sh.offset).ok()?;
            let size = usize::try_from(sh.size).ok()?;
            let end = start.checked_add(size)?;
            if end > bytes.len() {
                return None;
            }
        }
        shdrs.push(sh);
    }
    let shstr_sh = &shdrs[shstrndx];
    let shstrtab = &bytes[shstr_sh.offset as usize..(shstr_sh.offset + shstr_sh.size) as usize];

    let mut drop_sec = vec![false; shnum];
    let mut any_dropped = false;
    let mut symtab_idx: Option<usize> = None;
    let mut shndx_idx: Option<usize> = None;
    for (i, sh) in shdrs.iter().enumerate().skip(1) {
        if sh.kind == SHT_SYMTAB {
            if symtab_idx.is_some() {
                return None;
            }
            symtab_idx = Some(i);
            continue;
        }
        if sh.kind == SHT_SYMTAB_SHNDX {
            if shndx_idx.is_some() {
                return None;
            }
            shndx_idx = Some(i);
            continue;
        }
        if i == shstrndx || sh.kind == SHT_STRTAB {
            continue;
        }
        let name = cstr_at(shstrtab, sh.name as usize)?;
        if should_drop_section(name, sh, options) {
            drop_sec[i] = true;
            any_dropped = true;
        }
    }
    for (i, sh) in shdrs.iter().enumerate().skip(1) {
        if drop_sec[i] {
            continue;
        }
        if sh.kind == SHT_RELA || sh.kind == SHT_REL {
            let target = sh.info as usize;
            if target >= shnum {
                return None;
            }
            if drop_sec[target] {
                drop_sec[i] = true;
                any_dropped = true;
            }
        }
    }
    if !any_dropped {
        return None;
    }

    let mut sec_remap = vec![u32::MAX; shnum];
    sec_remap[0] = 0;
    let mut new_shnum = 1u32;
    for i in 1..shnum {
        if !drop_sec[i] {
            sec_remap[i] = new_shnum;
            new_shnum += 1;
        }
    }

    let mut sym_remap: Vec<u32> = Vec::new();
    let mut new_symtab_bytes: Vec<u8> = Vec::new();
    let mut new_shndx_bytes: Vec<u8> = Vec::new();
    let mut new_symtab_info = 0u32;

    if let Some(sym_i) = symtab_idx {
        let sym_sh = &shdrs[sym_i];
        if sym_sh.entsize as usize != SYM_SIZE || !(sym_sh.size as usize).is_multiple_of(SYM_SIZE) {
            return None;
        }
        let sym_bytes = &bytes[sym_sh.offset as usize..(sym_sh.offset + sym_sh.size) as usize];
        let sym_count = sym_bytes.len() / SYM_SIZE;
        let old_shndx_table = if let Some(x_i) = shndx_idx {
            let x_sh = &shdrs[x_i];
            if x_sh.link as usize != sym_i || x_sh.size as usize != sym_count * 4 {
                return None;
            }
            Some(&bytes[x_sh.offset as usize..(x_sh.offset + x_sh.size) as usize])
        } else {
            None
        };

        sym_remap.resize(sym_count, u32::MAX);
        new_symtab_bytes.reserve(sym_bytes.len());
        if old_shndx_table.is_some() {
            new_shndx_bytes.reserve(sym_count * 4);
        }
        let mut next_sym = 0u32;
        for (s, remap_slot) in sym_remap.iter_mut().enumerate().take(sym_count) {
            let at = s * SYM_SIZE;
            let st_info = sym_bytes[at + 4];
            let st_bind = st_info >> 4;
            let raw_shndx = read_u16(sym_bytes, at + 6)?;
            let mut new_raw_shndx = raw_shndx;
            let mut new_ext_shndx = 0u32;

            if s > 0 && raw_shndx != 0 {
                if raw_shndx == SHN_XINDEX {
                    let xtab = old_shndx_table?;
                    let full = read_u32(xtab, s * 4)? as usize;
                    if full >= shnum {
                        return None;
                    }
                    if drop_sec[full] {
                        if st_bind != STB_LOCAL {
                            return None;
                        }
                        continue;
                    }
                    let mapped = sec_remap[full];
                    if mapped >= u32::from(SHN_LORESERVE) {
                        new_raw_shndx = SHN_XINDEX;
                        new_ext_shndx = mapped;
                    } else {
                        new_raw_shndx = mapped as u16;
                    }
                } else if raw_shndx < SHN_LORESERVE {
                    let full = usize::from(raw_shndx);
                    if full >= shnum {
                        return None;
                    }
                    if drop_sec[full] {
                        if st_bind != STB_LOCAL {
                            return None;
                        }
                        continue;
                    }
                    let mapped = sec_remap[full];
                    if mapped >= u32::from(SHN_LORESERVE) {
                        old_shndx_table?;
                        new_raw_shndx = SHN_XINDEX;
                        new_ext_shndx = mapped;
                    } else {
                        new_raw_shndx = mapped as u16;
                    }
                }
            }

            *remap_slot = next_sym;
            next_sym += 1;
            if (s as u32) < sym_sh.info {
                new_symtab_info = next_sym;
            }
            new_symtab_bytes.extend_from_slice(&sym_bytes[at..at + 6]);
            new_symtab_bytes.extend_from_slice(&new_raw_shndx.to_le_bytes());
            new_symtab_bytes.extend_from_slice(&sym_bytes[at + 8..at + SYM_SIZE]);
            if old_shndx_table.is_some() {
                new_shndx_bytes.extend_from_slice(&new_ext_shndx.to_le_bytes());
            }
        }
    }

    let mut new_bodies: Vec<Option<Vec<u8>>> = vec![None; shnum];
    let mut new_shdrs: Vec<Shdr> = Vec::with_capacity(new_shnum as usize);
    let mut new_sh0 = shdrs[0];
    new_sh0.size = if new_shnum >= u32::from(SHN_LORESERVE) {
        u64::from(new_shnum)
    } else {
        0
    };
    let new_shstrndx = sec_remap[shstrndx];
    new_sh0.link = if new_shstrndx >= u32::from(SHN_LORESERVE) {
        new_shstrndx
    } else {
        0
    };
    new_shdrs.push(new_sh0);

    for i in 1..shnum {
        if drop_sec[i] {
            continue;
        }
        let mut sh = shdrs[i];
        if sh.link != 0 {
            let link_old = sh.link as usize;
            if link_old >= shnum || sec_remap[link_old] == u32::MAX {
                return None;
            }
            sh.link = sec_remap[link_old];
        }
        if Some(i) == symtab_idx {
            sh.size = new_symtab_bytes.len() as u64;
            sh.info = new_symtab_info;
            new_bodies[i] = Some(std::mem::take(&mut new_symtab_bytes));
        } else if Some(i) == shndx_idx {
            sh.size = new_shndx_bytes.len() as u64;
            new_bodies[i] = Some(std::mem::take(&mut new_shndx_bytes));
        } else if sh.kind == SHT_RELA || sh.kind == SHT_REL {
            let sym_i = symtab_idx?;
            if shdrs[i].link as usize != sym_i {
                return None;
            }
            let target_old = sh.info as usize;
            if target_old >= shnum || sec_remap[target_old] == u32::MAX {
                return None;
            }
            sh.info = sec_remap[target_old];
            let entry_size = if sh.kind == SHT_RELA { RELA_SIZE } else { REL_SIZE };
            if sh.entsize as usize != entry_size || !(sh.size as usize).is_multiple_of(entry_size) {
                return None;
            }
            let raw = &bytes[sh.offset as usize..(sh.offset + sh.size) as usize];
            let mut out = Vec::with_capacity(raw.len());
            let mut pos = 0;
            while pos < raw.len() {
                let r_offset = read_u64(raw, pos)?;
                let r_info = read_u64(raw, pos + 8)?;
                let old_sym = (r_info >> 32) as usize;
                let r_type = r_info & 0xffff_ffff;
                let new_sym = *sym_remap.get(old_sym)?;
                if new_sym == u32::MAX {
                    return None;
                }
                out.extend_from_slice(&r_offset.to_le_bytes());
                out.extend_from_slice(&((u64::from(new_sym) << 32) | r_type).to_le_bytes());
                if sh.kind == SHT_RELA {
                    out.extend_from_slice(&raw[pos + 16..pos + RELA_SIZE]);
                }
                pos += entry_size;
            }
            new_bodies[i] = Some(out);
        } else if sh.kind == SHT_GROUP {
            let sym_i = symtab_idx?;
            if shdrs[i].link as usize != sym_i {
                return None;
            }
            let new_sig = *sym_remap.get(sh.info as usize)?;
            if new_sig == u32::MAX {
                return None;
            }
            sh.info = new_sig;
            let raw = &bytes[sh.offset as usize..(sh.offset + sh.size) as usize];
            if raw.len() < 4 || raw.len() % 4 != 0 {
                return None;
            }
            let mut out = Vec::with_capacity(raw.len());
            out.extend_from_slice(&raw[0..4]);
            let mut pos = 4;
            while pos < raw.len() {
                let member = read_u32(raw, pos)? as usize;
                if member >= shnum {
                    return None;
                }
                let mapped = sec_remap[member];
                if mapped != u32::MAX {
                    out.extend_from_slice(&mapped.to_le_bytes());
                }
                pos += 4;
            }
            sh.size = out.len() as u64;
            new_bodies[i] = Some(out);
        } else if sh.kind == SHT_LLVM_ADDRSIG {
            let sym_i = symtab_idx?;
            if shdrs[i].link as usize != sym_i {
                return None;
            }
            let raw = &bytes[sh.offset as usize..(sh.offset + sh.size) as usize];
            let mut out = Vec::with_capacity(raw.len());
            let mut pos = 0;
            while pos < raw.len() {
                let old_sym = usize::try_from(decode_uleb128(raw, &mut pos)?).ok()?;
                let new_sym = *sym_remap.get(old_sym)?;
                if new_sym != u32::MAX {
                    encode_uleb128(u64::from(new_sym), &mut out);
                }
            }
            sh.size = out.len() as u64;
            new_bodies[i] = Some(out);
        } else {
            if sh.kind >= SHT_LOOS && symtab_idx.is_some_and(|sym_i| shdrs[i].link as usize == sym_i) {
                return None;
            }
            if sh.flags & SHF_INFO_LINK != 0 {
                let info_old = sh.info as usize;
                if info_old >= shnum || sec_remap[info_old] == u32::MAX {
                    return None;
                }
                sh.info = sec_remap[info_old];
            }
        }
        new_shdrs.push(sh);
    }

    let est_size: usize = ELF_HEADER_SIZE
        + new_shdrs.len() * SHDR_SIZE
        + new_shdrs
            .iter()
            .skip(1)
            .filter(|sh| sh.kind != SHT_NOBITS)
            .map(|sh| sh.size as usize)
            .sum::<usize>()
        + 4096;
    let mut out = Vec::with_capacity(est_size);
    out.extend_from_slice(&bytes[0..ELF_HEADER_SIZE]);

    let mut new_idx = 1usize;
    for i in 1..shnum {
        if drop_sec[i] {
            continue;
        }
        let sh = &mut new_shdrs[new_idx];
        new_idx += 1;
        if sh.kind == SHT_NOBITS {
            sh.offset = out.len() as u64;
            continue;
        }
        let align = if sh.addralign.is_power_of_two() {
            sh.addralign.clamp(1, 4096)
        } else {
            1
        };
        let aligned = align_up(out.len() as u64, align) as usize;
        if aligned > out.len() {
            out.resize(aligned, 0);
        }
        sh.offset = out.len() as u64;
        if let Some(body) = &new_bodies[i] {
            out.extend_from_slice(body);
        } else {
            let old = &shdrs[i];
            let start = old.offset as usize;
            let end = start + old.size as usize;
            out.extend_from_slice(&bytes[start..end]);
        }
    }

    let shoff = align_up(out.len() as u64, 8) as usize;
    if shoff > out.len() {
        out.resize(shoff, 0);
    }
    let e_shoff_out = out.len() as u64;
    for sh in &new_shdrs {
        write_shdr(&mut out, sh);
    }

    out[40..48].copy_from_slice(&e_shoff_out.to_le_bytes());
    out[58..60].copy_from_slice(&(SHDR_SIZE as u16).to_le_bytes());
    let e_shnum_out = if new_shnum >= u32::from(SHN_LORESERVE) {
        0u16
    } else {
        new_shnum as u16
    };
    out[60..62].copy_from_slice(&e_shnum_out.to_le_bytes());
    let e_shstrndx_out = if new_shstrndx >= u32::from(SHN_LORESERVE) {
        SHN_XINDEX
    } else {
        new_shstrndx as u16
    };
    out[62..64].copy_from_slice(&e_shstrndx_out.to_le_bytes());
    Some(out)
}
