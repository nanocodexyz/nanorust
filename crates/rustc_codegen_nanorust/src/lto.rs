use nanorust_backend::{ObjectRelocKind, Precompiled, PrecompiledReloc, PrecompiledSymbol};
use nanorust_ir::{Linkage, Module, Visibility};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub const IR_SECTION: &str = ".nanorust.ir";
const MAGIC: &[u8] = b"NANORUST-IR 3\n";
pub const PAYLOAD_BYTES_MAX: usize = 1 << 34;
const CODEC_BYTES_PER_THREAD: usize = 4 << 20;
const CODEC_THREADS_MAX: usize = 256;

pub fn serialize(
    module: &Module,
    precompiled: &BTreeMap<String, Precompiled>,
    func_aligns: &BTreeMap<String, u32>,
    threads: usize,
) -> Vec<u8> {
    let encoded = nanorust_ir::encode_module_threads(module, threads.clamp(1, CODEC_THREADS_MAX));
    let mut out = Vec::with_capacity(encoded.len() + 64);
    out.extend_from_slice(MAGIC);
    put_bytes(&mut out, &encoded);
    out.extend_from_slice(&(precompiled.len() as u32).to_le_bytes());
    for (name, helper) in precompiled {
        put_bytes(&mut out, name.as_bytes());
        put_bytes(&mut out, &helper.code);
        out.push(
            Linkage::ALL
                .iter()
                .position(|linkage| *linkage == helper.linkage)
                .expect("known linkage") as u8,
        );
        out.push(
            Visibility::ALL
                .iter()
                .position(|visibility| *visibility == helper.visibility)
                .expect("known visibility") as u8,
        );
        out.extend_from_slice(&(helper.relocs.len() as u32).to_le_bytes());
        for reloc in &helper.relocs {
            out.extend_from_slice(&reloc.offset.to_le_bytes());
            put_bytes(&mut out, reloc.symbol.as_bytes());
            out.extend_from_slice(&reloc.addend.to_le_bytes());
            out.extend_from_slice(
                &(ObjectRelocKind::ALL
                    .iter()
                    .position(|kind| *kind == reloc.kind)
                    .expect("known kind") as u16)
                    .to_le_bytes(),
            );
        }
        out.extend_from_slice(&(helper.symbols.len() as u32).to_le_bytes());
        for sym in &helper.symbols {
            put_bytes(&mut out, sym.name.as_bytes());
            out.extend_from_slice(&sym.offset.to_le_bytes());
            out.extend_from_slice(&sym.size.to_le_bytes());
            out.push(
                Linkage::ALL
                    .iter()
                    .position(|linkage| *linkage == sym.linkage)
                    .expect("known linkage") as u8,
            );
            out.push(
                Visibility::ALL
                    .iter()
                    .position(|visibility| *visibility == sym.visibility)
                    .expect("known visibility") as u8,
            );
        }
    }
    if !func_aligns.is_empty() {
        out.extend_from_slice(&(func_aligns.len() as u32).to_le_bytes());
        for (name, &align) in func_aligns {
            put_bytes(&mut out, name.as_bytes());
            out.extend_from_slice(&align.to_le_bytes());
        }
    }
    out
}

fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(bytes);
}

struct Reader<'a> {
    data: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, count: usize) -> Result<&'a [u8], String> {
        let end = self
            .at
            .checked_add(count)
            .filter(|end| *end <= self.data.len())
            .ok_or("truncated IR payload")?;
        let bytes = &self.data[self.at..end];
        self.at = end;
        Ok(bytes)
    }

    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }

    fn u16(&mut self) -> Result<u16, String> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().expect("two bytes")))
    }

    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().expect("four bytes")))
    }

    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().expect("eight bytes")))
    }

    fn bytes(&mut self) -> Result<&'a [u8], String> {
        let len = self.u64()? as usize;
        if len > PAYLOAD_BYTES_MAX {
            return Err("IR payload field too large".to_string());
        }
        self.take(len)
    }

    fn string(&mut self) -> Result<String, String> {
        String::from_utf8(self.bytes()?.to_vec()).map_err(|_| "IR payload string is not UTF-8".to_string())
    }
}

pub type Unit = (Module, BTreeMap<String, Precompiled>, BTreeMap<String, u32>);

pub fn deserialize(payload: &[u8]) -> Result<Unit, String> {
    let mut reader = Reader { data: payload, at: 0 };
    if reader.take(MAGIC.len())? != MAGIC {
        return Err("not a nanorust IR payload".to_string());
    }
    let encoded = reader.bytes()?;
    let threads = (encoded.len() / CODEC_BYTES_PER_THREAD).clamp(1, crate::driver::lto_threads().min(CODEC_THREADS_MAX));
    let module = nanorust_ir::decode_module_threads(encoded, threads).map_err(|error| format!("decoding IR: {error}"))?;
    let count = reader.u32()?;
    let mut precompiled = BTreeMap::new();
    for _ in 0..count {
        let name = reader.string()?;
        let code = reader.bytes()?.to_vec();
        let linkage = *Linkage::ALL.get(usize::from(reader.u8()?)).ok_or("bad linkage")?;
        let visibility = *Visibility::ALL.get(usize::from(reader.u8()?)).ok_or("bad visibility")?;
        let reloc_count = reader.u32()?;
        let mut relocs = Vec::with_capacity(reloc_count as usize);
        for _ in 0..reloc_count {
            let offset = reader.u64()?;
            let symbol = reader.string()?;
            let addend = reader.u64()? as i64;
            let kind = *ObjectRelocKind::ALL.get(usize::from(reader.u16()?)).ok_or("bad relocation kind")?;
            relocs.push(PrecompiledReloc {
                offset,
                symbol,
                addend,
                kind,
            });
        }
        let sym_count = reader.u32()?;
        let mut symbols = Vec::with_capacity(sym_count as usize);
        for _ in 0..sym_count {
            let sym_name = reader.string()?;
            let offset = reader.u64()?;
            let size = reader.u64()?;
            let sym_linkage = *Linkage::ALL.get(usize::from(reader.u8()?)).ok_or("bad symbol linkage")?;
            let sym_visibility = *Visibility::ALL.get(usize::from(reader.u8()?)).ok_or("bad symbol visibility")?;
            symbols.push(PrecompiledSymbol {
                name: sym_name,
                offset,
                size,
                linkage: sym_linkage,
                visibility: sym_visibility,
            });
        }
        precompiled.insert(
            name,
            Precompiled {
                code,
                relocs,
                linkage,
                visibility,
                symbols,
            },
        );
    }
    let mut func_aligns = BTreeMap::new();
    if reader.at < payload.len() {
        let align_count = reader.u32()?;
        for _ in 0..align_count {
            let name = reader.string()?;
            let align = reader.u32()?;
            func_aligns.insert(name, align);
        }
    }
    if reader.at != payload.len() {
        return Err("trailing bytes after IR payload".to_string());
    }
    Ok((module, precompiled, func_aligns))
}

fn elf_section<'a>(object: &'a [u8], wanted: &str) -> Option<&'a [u8]> {
    let u16_at = |at: usize| object.get(at..at + 2).map(|b| u16::from_le_bytes(b.try_into().expect("two bytes")));
    let u32_at = |at: usize| {
        object
            .get(at..at + 4)
            .map(|b| u32::from_le_bytes(b.try_into().expect("four bytes")))
    };
    let u64_at = |at: usize| {
        object
            .get(at..at + 8)
            .map(|b| u64::from_le_bytes(b.try_into().expect("eight bytes")))
    };
    if object.len() < 64 || object[..4] != [0x7f, b'E', b'L', b'F'] || object[4] != 2 || object[5] != 1 {
        return None;
    }
    let shoff = u64_at(0x28)? as usize;
    let shnum = usize::from(u16_at(0x3c)?);
    let shstrndx = usize::from(u16_at(0x3e)?);
    let header = |index: usize| shoff.checked_add(index.checked_mul(64)?);
    let names_at = u64_at(header(shstrndx)? + 24)? as usize;
    for index in 0..shnum {
        let at = header(index)?;
        let name_offset = names_at.checked_add(u32_at(at)? as usize)?;
        let name_end = object.get(name_offset..)?.iter().position(|b| *b == 0)? + name_offset;
        if &object[name_offset..name_end] != wanted.as_bytes() {
            continue;
        }
        let offset = u64_at(at + 24)? as usize;
        let size = u64_at(at + 32)? as usize;
        return object.get(offset..offset.checked_add(size)?);
    }
    None
}

fn macho_cstr(bytes: &[u8]) -> &str {
    let end = bytes.iter().position(|&byte| byte == 0).unwrap_or(bytes.len());
    std::str::from_utf8(&bytes[..end]).unwrap_or("")
}

fn macho_section<'a>(object: &'a [u8], wanted_seg: &str, wanted_sect: &str) -> Option<&'a [u8]> {
    if object.len() < 32 {
        return None;
    }
    let magic = u32::from_le_bytes(object[0..4].try_into().ok()?);
    if magic != 0xfeed_facf {
        return None;
    }
    let ncmds = u32::from_le_bytes(object[16..20].try_into().ok()?) as usize;
    let mut at = 32usize;
    for _ in 0..ncmds {
        if at + 8 > object.len() {
            return None;
        }
        let cmd = u32::from_le_bytes(object[at..at + 4].try_into().ok()?);
        let cmdsize = u32::from_le_bytes(object[at + 4..at + 8].try_into().ok()?) as usize;
        if cmdsize < 8 || at.checked_add(cmdsize)? > object.len() {
            return None;
        }
        if cmd == 0x19 && cmdsize >= 72 {
            let nsects = u32::from_le_bytes(object[at + 64..at + 68].try_into().ok()?) as usize;
            for index in 0..nsects {
                let s = at + 72 + index * 80;
                if s + 80 > at + cmdsize {
                    break;
                }
                let sectname = macho_cstr(&object[s..s + 16]);
                let segname = macho_cstr(&object[s + 16..s + 32]);
                if segname == wanted_seg && sectname == wanted_sect {
                    let size = u64::from_le_bytes(object[s + 40..s + 48].try_into().ok()?) as usize;
                    let offset = u32::from_le_bytes(object[s + 48..s + 52].try_into().ok()?) as usize;
                    return object.get(offset..offset.checked_add(size)?);
                }
            }
        }
        at += cmdsize;
    }
    None
}

fn object_ir_section(member: &[u8]) -> Option<&[u8]> {
    elf_section(member, IR_SECTION).or_else(|| macho_section(member, "__DATA", "__nr_ir"))
}

fn archive_members(archive: &[u8]) -> Vec<&[u8]> {
    let mut members = Vec::new();
    if !archive.starts_with(b"!<arch>\n") {
        return members;
    }
    let mut at = 8usize;
    while at + 60 <= archive.len() {
        let header = &archive[at..at + 60];
        let size: usize = std::str::from_utf8(&header[48..58])
            .ok()
            .and_then(|text| text.trim().parse().ok())
            .unwrap_or(0);
        let start = at + 60;
        let Some(end) = start.checked_add(size).filter(|end| *end <= archive.len()) else {
            break;
        };
        let mut payload_start = start;
        if let Some(len_bytes) = header[..16].strip_prefix(b"#1/")
            && let Ok(len_text) = std::str::from_utf8(len_bytes)
            && let Ok(name_len) = len_text.trim().parse::<usize>()
            && let Some(next) = start.checked_add(name_len)
            && next <= end
        {
            payload_start = next;
        }
        members.push(&archive[payload_start..end]);
        at = end + (end & 1);
    }
    members
}

pub fn rlib_payloads(path: &Path) -> Vec<Vec<u8>> {
    let Ok(archive) = std::fs::read(path) else {
        return Vec::new();
    };
    archive_members(&archive)
        .into_iter()
        .filter_map(|member| object_ir_section(member).map(<[u8]>::to_vec))
        .collect()
}

pub fn rlib_has_ir(path: &Path) -> bool {
    let Ok(archive) = std::fs::read(path) else {
        return false;
    };
    archive_members(&archive)
        .into_iter()
        .any(|member| object_ir_section(member).is_some())
}

pub struct Upstream {
    pub units: Vec<Unit>,
    pub without_ir: Vec<PathBuf>,
}

pub fn load_upstream(rlibs: &[PathBuf], threads: usize) -> Result<Upstream, String> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut order: Vec<(u64, usize)> = rlibs
        .iter()
        .enumerate()
        .map(|(index, path)| (std::fs::metadata(path).map_or(0, |meta| meta.len()), index))
        .collect();
    order.sort_by(|a, b| b.cmp(a));
    let order: Vec<usize> = order.into_iter().map(|(_, index)| index).collect();
    let mut results: Vec<(usize, Result<Vec<Unit>, String>)> = Vec::new();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.clamp(1, rlibs.len().max(1)))
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let slot = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(&index) = order.get(slot) else {
                            break;
                        };
                        let path = &rlibs[index];
                        let units: Result<Vec<Unit>, String> = rlib_payloads(path)
                            .iter()
                            .map(|payload| deserialize(payload).map_err(|error| format!("{}: {error}", path.display())))
                            .collect();
                        done.push((index, units));
                    }
                    done
                })
            })
            .collect();
        for worker in workers {
            results.extend(worker.join().expect("IR loader panicked"));
        }
    });
    results.sort_by_key(|(index, _)| *index);
    let mut upstream = Upstream {
        units: Vec::new(),
        without_ir: Vec::new(),
    };
    for (index, units) in results {
        let units = units?;
        if units.is_empty() {
            upstream.without_ir.push(rlibs[index].clone());
        }
        upstream.units.extend(units);
    }
    Ok(upstream)
}

pub fn in_sysroot(path: &Path) -> bool {
    path.components().any(|component| component.as_os_str() == "rustlib")
}

pub fn always_kept(name: &str) -> bool {
    name == "main"
        || name == "rust_eh_personality"
        || ["__rust_", "__rdl_", "__rg_", "___rustc"]
            .iter()
            .any(|marker| name.contains(marker))
}
