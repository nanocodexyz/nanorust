#[inline]
fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let slice = bytes.get(off..off + 2)?;
    Some(u16::from_le_bytes([slice[0], slice[1]]))
}

#[inline]
fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let slice = bytes.get(off..off + 4)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

#[inline]
fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let slice = bytes.get(off..off + 8)?;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

#[inline]
fn read_cstr_bytes(bytes: &[u8], off: usize, all_ascii: bool) -> Option<&[u8]> {
    let rest = bytes.get(off..)?;
    let end = rest.iter().position(|&b| b == 0).unwrap_or(rest.len());
    let slice = &rest[..end];
    if !all_ascii && !slice.is_ascii() {
        std::str::from_utf8(slice).ok()?;
    }
    Some(slice)
}

fn extract_elf64_symbol_slices(bytes: &[u8]) -> Vec<&[u8]> {
    let mut out: Vec<&[u8]> = Vec::new();
    if bytes.len() < 64 || &bytes[0..4] != b"\x7fELF" || bytes[4] != 2 || bytes[5] != 1 {
        return out;
    }
    let Some(shoff) = read_u64_le(bytes, 40) else {
        return out;
    };
    let Some(shentsize) = read_u16_le(bytes, 58) else {
        return out;
    };
    let Some(shnum) = read_u16_le(bytes, 60) else {
        return out;
    };
    if shoff == 0 || shentsize < 64 || shnum == 0 {
        return out;
    }
    let shoff = shoff as usize;
    let shentsize = shentsize as usize;
    let shnum = shnum as usize;
    for idx in 0..shnum {
        let Some(hdr) = shoff.checked_add(idx * shentsize) else {
            break;
        };
        let Some(sh_type) = read_u32_le(bytes, hdr + 4) else {
            continue;
        };
        if sh_type != 2 {
            continue;
        }
        let Some(sym_off) = read_u64_le(bytes, hdr + 24).map(|v| v as usize) else {
            continue;
        };
        let Some(sym_size) = read_u64_le(bytes, hdr + 32).map(|v| v as usize) else {
            continue;
        };
        let Some(str_idx) = read_u32_le(bytes, hdr + 40).map(|v| v as usize) else {
            continue;
        };
        let sh_info = read_u32_le(bytes, hdr + 44).map(|v| v as usize).unwrap_or(0);
        let Some(entsize) = read_u64_le(bytes, hdr + 56).map(|v| v as usize) else {
            continue;
        };
        if entsize < 24 || str_idx >= shnum {
            continue;
        }
        let str_hdr = shoff + str_idx * shentsize;
        let Some(str_off) = read_u64_le(bytes, str_hdr + 24).map(|v| v as usize) else {
            continue;
        };
        let Some(str_size) = read_u64_le(bytes, str_hdr + 32).map(|v| v as usize) else {
            continue;
        };
        let Some(strtab) = bytes.get(str_off..str_off.saturating_add(str_size)) else {
            continue;
        };
        let strtab_ascii = strtab.is_ascii();
        let count = sym_size / entsize;
        let start = sh_info.min(count);
        out.reserve(count - start);
        for s in start..count {
            let off = sym_off + s * entsize;
            let Some(st_name) = read_u32_le(bytes, off).map(|v| v as usize) else {
                break;
            };
            let Some(&st_info) = bytes.get(off + 4) else {
                break;
            };
            let Some(st_shndx) = read_u16_le(bytes, off + 6) else {
                break;
            };
            let bind = st_info >> 4;
            if st_name == 0 || st_shndx == 0 || (bind != 1 && bind != 2) {
                continue;
            }
            if let Some(name) = read_cstr_bytes(strtab, st_name, strtab_ascii)
                && !name.is_empty()
            {
                out.push(name);
            }
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

fn extract_macho64_symbol_slices(bytes: &[u8]) -> Vec<&[u8]> {
    let mut out: Vec<&[u8]> = Vec::new();
    if bytes.len() < 32 || read_u32_le(bytes, 0) != Some(0xfeed_facf) {
        return out;
    }
    let Some(ncmds) = read_u32_le(bytes, 16) else {
        return out;
    };
    let mut off = 32usize;
    for _ in 0..ncmds {
        let Some(cmd) = read_u32_le(bytes, off) else {
            break;
        };
        let Some(cmdsize) = read_u32_le(bytes, off + 4).map(|v| v as usize) else {
            break;
        };
        if cmdsize < 8 {
            break;
        }
        if cmd == 0x2 && cmdsize >= 24 {
            let Some(symoff) = read_u32_le(bytes, off + 8).map(|v| v as usize) else {
                break;
            };
            let Some(nsyms) = read_u32_le(bytes, off + 12).map(|v| v as usize) else {
                break;
            };
            let Some(stroff) = read_u32_le(bytes, off + 16).map(|v| v as usize) else {
                break;
            };
            let Some(strsize) = read_u32_le(bytes, off + 20).map(|v| v as usize) else {
                break;
            };
            if let Some(strtab) = bytes.get(stroff..stroff.saturating_add(strsize)) {
                let strtab_ascii = strtab.is_ascii();
                out.reserve(nsyms);
                for s in 0..nsyms {
                    let ent = symoff + s * 16;
                    let Some(n_strx) = read_u32_le(bytes, ent).map(|v| v as usize) else {
                        break;
                    };
                    let Some(&n_type) = bytes.get(ent + 4) else {
                        break;
                    };
                    let is_ext = (n_type & 0x01) != 0;
                    let is_stab = (n_type & 0xe0) != 0;
                    let kind = n_type & 0x0e;
                    if is_ext
                        && !is_stab
                        && kind != 0
                        && n_strx != 0
                        && let Some(name) = read_cstr_bytes(strtab, n_strx, strtab_ascii)
                        && !name.is_empty()
                    {
                        out.push(name);
                    }
                }
            }
        }
        off = off.saturating_add(cmdsize);
    }
    out.sort_unstable();
    out.dedup();
    out
}

fn extract_defined_symbol_slices(obj_bytes: &[u8]) -> Vec<&[u8]> {
    if obj_bytes.starts_with(b"\x7fELF") {
        extract_elf64_symbol_slices(obj_bytes)
    } else if read_u32_le(obj_bytes, 0) == Some(0xfeed_facf) {
        extract_macho64_symbol_slices(obj_bytes)
    } else {
        Vec::new()
    }
}

#[allow(dead_code)]
pub fn extract_defined_symbols(obj_bytes: &[u8]) -> Vec<String> {
    extract_defined_symbol_slices(obj_bytes)
        .into_iter()
        .map(|s| String::from_utf8_lossy(s).into_owned())
        .collect()
}

fn write_ar_header(out: &mut Vec<u8>, name: &str, mode: &str, size: usize) {
    let mut hdr = [b' '; 60];
    let name_bytes = name.as_bytes();
    let n = name_bytes.len().min(16);
    hdr[..n].copy_from_slice(&name_bytes[..n]);
    hdr[16] = b'0';
    hdr[28] = b'0';
    hdr[34] = b'0';
    let mode_bytes = mode.as_bytes();
    let m = mode_bytes.len().min(8);
    hdr[40..40 + m].copy_from_slice(&mode_bytes[..m]);
    let mut num = [0u8; 20];
    let mut pos = num.len();
    let mut v = size;
    if v == 0 {
        pos -= 1;
        num[pos] = b'0';
    } else {
        while v > 0 {
            pos -= 1;
            num[pos] = b'0' + (v % 10) as u8;
            v /= 10;
        }
    }
    let sb = &num[pos..];
    assert!(sb.len() <= 10);
    hdr[48..48 + sb.len()].copy_from_slice(sb);
    hdr[58] = b'`';
    hdr[59] = b'\n';
    out.extend_from_slice(&hdr);
}

fn sanitize_member_stem(crate_name: &str) -> String {
    let mut stem = String::with_capacity(crate_name.len().max(5));
    for ch in crate_name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '-' {
            stem.push(ch);
        } else {
            stem.push('_');
        }
    }
    if stem.is_empty() {
        stem.push_str("crate");
    }
    stem
}

fn build_rlib_prefix(crate_name: &str, obj_bytes: &[u8], out: &mut Vec<u8>) -> usize {
    let symbols = extract_defined_symbol_slices(obj_bytes);
    let member_filename = format!("{}.o", sanitize_member_stem(crate_name));
    let long_name = member_filename.len() + 1 > 16;
    let ext_body = if long_name {
        format!("{member_filename}/\n").into_bytes()
    } else {
        Vec::new()
    };
    let ext_total = if long_name { 60 + ext_body.len() + (ext_body.len() & 1) } else { 0 };
    let mut sym_strings_len = 0usize;
    for sym in &symbols {
        sym_strings_len += sym.len() + 1;
    }
    let symtab_body_len = 4 + symbols.len() * 4 + sym_strings_len;
    let symtab_total = 60 + symtab_body_len + (symtab_body_len & 1);
    let obj_member_offset = 8 + symtab_total + ext_total;
    assert!(u32::try_from(obj_member_offset).is_ok());
    let prefix_len = obj_member_offset + 60;
    out.clear();
    out.reserve(prefix_len);
    out.extend_from_slice(b"!<arch>\n");
    write_ar_header(out, "/", "0", symtab_body_len);
    out.extend_from_slice(&(symbols.len() as u32).to_be_bytes());
    let off_be = (obj_member_offset as u32).to_be_bytes();
    for _ in 0..symbols.len() {
        out.extend_from_slice(&off_be);
    }
    for sym in &symbols {
        out.extend_from_slice(sym);
        out.push(0);
    }
    if symtab_body_len & 1 == 1 {
        out.push(b'\n');
    }
    if long_name {
        write_ar_header(out, "//", "0", ext_body.len());
        out.extend_from_slice(&ext_body);
        if ext_body.len() & 1 == 1 {
            out.push(b'\n');
        }
    }
    assert_eq!(out.len(), obj_member_offset);
    let obj_header_name = if long_name {
        "/0".to_string()
    } else {
        format!("{member_filename}/")
    };
    write_ar_header(out, &obj_header_name, "100644", obj_bytes.len());
    prefix_len + obj_bytes.len() + (obj_bytes.len() & 1)
}

pub fn package_rlib(crate_name: &str, obj_bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let total = build_rlib_prefix(crate_name, obj_bytes, &mut out);
    out.reserve(total - out.len());
    out.extend_from_slice(obj_bytes);
    if obj_bytes.len() & 1 == 1 {
        out.push(b'\n');
    }
    out
}

pub fn write_rlib_to_file(path: &std::path::Path, crate_name: &str, obj_bytes: &[u8]) -> std::io::Result<usize> {
    use std::io::{IoSlice, Write};
    let mut prefix = Vec::new();
    let total = build_rlib_prefix(crate_name, obj_bytes, &mut prefix);
    let mut file = std::fs::File::create(path)?;
    let pad: &[u8] = if obj_bytes.len() & 1 == 1 { b"\n" } else { b"" };
    let mut parts: [&[u8]; 3] = [&prefix, obj_bytes, pad];
    let mut idx = 0usize;
    while idx < parts.len() {
        if parts[idx].is_empty() {
            idx += 1;
            continue;
        }
        let mut iov = [IoSlice::new(&[]), IoSlice::new(&[]), IoSlice::new(&[])];
        let mut count = 0usize;
        for part in &parts[idx..] {
            if !part.is_empty() {
                iov[count] = IoSlice::new(part);
                count += 1;
            }
        }
        match file.write_vectored(&iov[..count]) {
            Ok(0) => return Err(std::io::Error::new(std::io::ErrorKind::WriteZero, "failed to write rlib")),
            Ok(mut n) => {
                while idx < parts.len() && n > 0 {
                    if n >= parts[idx].len() {
                        n -= parts[idx].len();
                        parts[idx] = &[];
                        idx += 1;
                    } else {
                        parts[idx] = &parts[idx][n..];
                        n = 0;
                    }
                }
            }
            Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(err),
        }
    }
    Ok(total)
}

pub fn measure_rlib_bytes(crate_name: &str, obj_bytes: &[u8]) -> usize {
    let symbols = extract_defined_symbol_slices(obj_bytes);
    let stem_len = if crate_name.is_empty() { 5 } else { crate_name.chars().count() };
    let member_len = stem_len + 2;
    let long_name = member_len + 1 > 16;
    let ext_body_len = if long_name { member_len + 2 } else { 0 };
    let ext_total = if long_name { 60 + ext_body_len + (ext_body_len & 1) } else { 0 };
    let mut sym_strings_len = 0usize;
    for sym in &symbols {
        sym_strings_len += sym.len() + 1;
    }
    let symtab_body_len = 4 + symbols.len() * 4 + sym_strings_len;
    let symtab_total = 60 + symtab_body_len + (symtab_body_len & 1);
    let obj_member_offset = 8 + symtab_total + ext_total;
    obj_member_offset + 60 + obj_bytes.len() + (obj_bytes.len() & 1)
}
