use crate::{Stats, Violation};
use nanorust_backend::{OptLevel, Target};
use nanorust_ir::{
    BinaryOp, Data, DataId, DataInit, FuncId, Function, FunctionBuilder, InlineHint, IntCC, Linkage, MemFlags, Module, Reloc, Signature,
    SymbolRef, Type, Visibility, verify_module,
};
use nanorust_link::{Files, MemoryOutput};
use nanorust_sim_core::Check;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering};

pub const LINK_GC_DROPS_TRANSITIVE_DATA_CANARY: &str = "link-gc-drops-live-transitive-data";
pub const LINK_ICF_MERGES_DISTINCT_RELOCS_CANARY: &str = "link-icf-merges-distinct-relocs";

static ARM_GC_DROPS_LIVE: AtomicBool = AtomicBool::new(false);
static ARM_ICF_MERGES_DISTINCT_RELOCS: AtomicBool = AtomicBool::new(false);

pub fn arm_gc_drops_live(armed: bool) {
    ARM_GC_DROPS_LIVE.store(armed, Ordering::Relaxed);
}

pub fn arm_icf_merges_distinct_relocs(armed: bool) {
    ARM_ICF_MERGES_DISTINCT_RELOCS.store(armed, Ordering::Relaxed);
}

struct MemFiles {
    entries: BTreeMap<String, Vec<u8>>,
}

impl Files for MemFiles {
    fn read(&self, path: &str) -> Option<&[u8]> {
        self.entries.get(path).map(Vec::as_slice)
    }
}

fn fail(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::Objects,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn build_gc_icf_module(seed: u64) -> Module {
    let mut module = Module::new();
    let k1 = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) & 0xffff) + 13;
    let k2 = ((seed.wrapping_mul(0xbf58_476d_1ce4_e5b9)) & 0xffff) + 37;
    let k3 = ((seed.wrapping_mul(0x94d0_49bb_1331_11eb)) & 0xffff) + 71;
    let cx = (seed.wrapping_mul(0x517c_c1b7_2722_0a95)) | 1;
    let cy = cx.wrapping_add(0x1020_3040_5060_7081);

    let sig = Signature::new(&[Type::I64], &[Type::I64]);
    let sig_id = module.add_sig(sig.clone());

    let d_x = DataId::new(module.datas.len());
    module.datas.push(Data {
        name: "icf_data_x".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: cx.to_le_bytes().to_vec(),
            relocs: Vec::new(),
        }),
    });
    let d_y = DataId::new(module.datas.len());
    module.datas.push(Data {
        name: "icf_data_y".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: cy.to_le_bytes().to_vec(),
            relocs: Vec::new(),
        }),
    });

    let f_live_cb = FuncId::new(0);
    let f_dead_fn = FuncId::new(1);
    let f_icf_same_a = FuncId::new(2);
    let f_icf_same_b = FuncId::new(3);
    let f_icf_addr_a = FuncId::new(4);
    let f_icf_addr_b = FuncId::new(5);
    let f_icf_reloc_a = FuncId::new(6);
    let f_icf_reloc_b = FuncId::new(7);
    let f_live_bridge = FuncId::new(8);

    let d_live_tbl_2 = DataId::new(module.datas.len());
    module.datas.push(Data {
        name: "gc_live_tbl_2".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: vec![0; 8],
            relocs: vec![Reloc {
                offset: 0,
                target: SymbolRef::Func(f_live_cb),
                addend: 0,
            }],
        }),
    });
    let d_live_tbl_1 = DataId::new(module.datas.len());
    module.datas.push(Data {
        name: "gc_live_tbl_1".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: vec![0; 8],
            relocs: vec![Reloc {
                offset: 0,
                target: SymbolRef::Data(d_live_tbl_2),
                addend: 0,
            }],
        }),
    });
    let d_dead_tbl = DataId::new(module.datas.len());
    module.datas.push(Data {
        name: "gc_dead_tbl".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: vec![0; 8],
            relocs: vec![Reloc {
                offset: 0,
                target: SymbolRef::Func(f_dead_fn),
                addend: 0,
            }],
        }),
    });

    let make_linear = |mult: u64, bias: u64| {
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let x = b.block_params(entry)[0];
        b.switch_to_block(entry);
        let c1 = b.iconst(Type::I64, u128::from(mult));
        let c2 = b.iconst(Type::I64, u128::from(bias));
        let prod = b.binary(BinaryOp::Imul, x, c1);
        let sum = b.binary(BinaryOp::Iadd, prod, c2);
        b.ret(&[sum]);
        b.seal_all_blocks();
        b.finish()
    };

    let make_reloc_reader = |data_id: DataId, bias: u64| {
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let x = b.block_params(entry)[0];
        b.switch_to_block(entry);
        let addr = b.data_addr(data_id, 0);
        let loaded = b.load(Type::I64, MemFlags::aligned(8), addr, 0);
        let c = b.iconst(Type::I64, u128::from(bias));
        let t = b.binary(BinaryOp::Bxor, x, loaded);
        let out = b.binary(BinaryOp::Iadd, t, c);
        b.ret(&[out]);
        b.seal_all_blocks();
        b.finish()
    };

    let make_dead = || {
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let x = b.block_params(entry)[0];
        b.switch_to_block(entry);
        let addr = b.data_addr(d_dead_tbl, 0);
        let cb = b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
        let r = b.call_indirect(sig_id, cb, &[x], &[Type::I64])[0];
        let mut acc = b.binary(BinaryOp::Iadd, x, r);
        for step in 1..=16u64 {
            let c = b.iconst(Type::I64, u128::from(step * 131 + k3));
            acc = b.binary(BinaryOp::Bxor, acc, c);
            acc = b.binary(BinaryOp::Iadd, acc, x);
        }
        b.ret(&[acc]);
        b.seal_all_blocks();
        b.finish()
    };

    let make_bridge = || {
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let x = b.block_params(entry)[0];
        b.switch_to_block(entry);
        let t1 = b.data_addr(d_live_tbl_1, 0);
        let t2 = b.load(Type::Ptr, MemFlags::aligned(8), t1, 0);
        let cb = b.load(Type::Ptr, MemFlags::aligned(8), t2, 0);
        let res = b.call_indirect(sig_id, cb, &[x], &[Type::I64]);
        b.ret(&[res[0]]);
        b.seal_all_blocks();
        b.finish()
    };

    let make_root = || {
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let x = b.block_params(entry)[0];
        b.switch_to_block(entry);
        let r0 = b.call(f_live_bridge, &[x], &[Type::I64])[0];
        let r1 = b.call(f_icf_same_a, &[r0], &[Type::I64])[0];
        let r2 = b.call(f_icf_same_b, &[r1], &[Type::I64])[0];
        let r3 = b.call(f_icf_reloc_a, &[r2], &[Type::I64])[0];
        let r4 = b.call(f_icf_reloc_b, &[r3], &[Type::I64])[0];
        let p_a = b.func_addr(f_icf_addr_a);
        let p_b = b.func_addr(f_icf_addr_b);
        let neq = b.icmp(IntCC::Ne, p_a, p_b);
        let one = b.iconst(Type::I64, 1);
        let zero = b.iconst(Type::I64, 0);
        let diff = b.select(neq, one, zero);
        let out = b.binary(BinaryOp::Iadd, r4, diff);
        b.ret(&[out]);
        b.seal_all_blocks();
        b.finish()
    };

    let specs: [(&str, Linkage, nanorust_ir::Body); 10] = [
        ("gc_live_cb", Linkage::Local, make_linear(k1 | 1, k2)),
        ("gc_dead_fn", Linkage::Local, make_dead()),
        ("icf_same_a", Linkage::Local, make_linear(k2 | 1, k3)),
        ("icf_same_b", Linkage::Local, make_linear(k2 | 1, k3)),
        ("icf_addr_a", Linkage::Export, make_linear(k3 | 1, k1)),
        ("icf_addr_b", Linkage::Export, make_linear(k3 | 1, k1)),
        ("icf_reloc_a", Linkage::Export, make_reloc_reader(d_x, k1)),
        ("icf_reloc_b", Linkage::Export, make_reloc_reader(d_y, k1)),
        ("gc_live_bridge", Linkage::Local, make_bridge()),
        ("gc_root_entry", Linkage::Export, make_root()),
    ];
    for (name, linkage, body) in specs {
        module.funcs.push(Function {
            name: name.to_string(),
            sig: sig.clone(),
            linkage,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::Never,
            cold: false,
            body: Some(body),
        });
    }
    module
}

fn read_u16(bytes: &[u8], at: usize) -> Option<u16> {
    let slice: [u8; 2] = bytes.get(at..at + 2)?.try_into().ok()?;
    Some(u16::from_le_bytes(slice))
}

fn read_u32(bytes: &[u8], at: usize) -> Option<u32> {
    let slice: [u8; 4] = bytes.get(at..at + 4)?.try_into().ok()?;
    Some(u32::from_le_bytes(slice))
}

fn read_u64(bytes: &[u8], at: usize) -> Option<u64> {
    let slice: [u8; 8] = bytes.get(at..at + 8)?.try_into().ok()?;
    Some(u64::from_le_bytes(slice))
}

struct ElfInspect {
    symtab: BTreeMap<String, u64>,
    dynsym: BTreeMap<String, u64>,
    eh_frame_fdes: usize,
    text_bytes: u64,
    data_bytes: u64,
    rela_dyn_count: usize,
    has_cx: bool,
    has_cy: bool,
}

fn inspect_elf(bytes: &[u8], cx: u64, cy: u64) -> Result<ElfInspect, String> {
    if bytes.len() < 64 || &bytes[0..4] != b"ELF" || bytes[4] != 2 || bytes[5] != 1 {
        return Err("invalid ELF64 header".to_string());
    }
    let shoff = read_u64(bytes, 40).ok_or("missing shoff")? as usize;
    let shentsize = read_u16(bytes, 58).ok_or("missing shentsize")? as usize;
    let shnum = read_u16(bytes, 60).ok_or("missing shnum")? as usize;
    let shstrndx = read_u16(bytes, 62).ok_or("missing shstrndx")? as usize;
    if shnum == 0 || shentsize < 64 || shstrndx >= shnum {
        return Err("missing section table".to_string());
    }
    let section_slice = |idx: usize| -> Result<(u32, u32, u64, u64, u32), String> {
        let base = shoff + idx * shentsize;
        let name = read_u32(bytes, base).ok_or("sh_name")?;
        let ty = read_u32(bytes, base + 4).ok_or("sh_type")?;
        let off = read_u64(bytes, base + 24).ok_or("sh_offset")?;
        let size = read_u64(bytes, base + 32).ok_or("sh_size")?;
        let link = read_u32(bytes, base + 40).ok_or("sh_link")?;
        Ok((name, ty, off, size, link))
    };
    let (_, _, shstr_off, shstr_size, _) = section_slice(shstrndx)?;
    let shstr = bytes
        .get(shstr_off as usize..(shstr_off + shstr_size) as usize)
        .ok_or("shstrtab out of bounds")?;
    let cstr = |table: &[u8], off: usize| -> String {
        let slice = table.get(off..).unwrap_or(&[]);
        let end = slice.iter().position(|&b| b == 0).unwrap_or(slice.len());
        String::from_utf8_lossy(&slice[..end]).into_owned()
    };

    let mut symtab = BTreeMap::new();
    let mut dynsym = BTreeMap::new();
    let mut eh_frame_fdes = 0usize;
    let mut text_bytes = 0u64;
    let mut data_bytes = 0u64;
    let mut rela_dyn_count = 0usize;
    let cx_bytes = cx.to_le_bytes();
    let cy_bytes = cy.to_le_bytes();
    let mut has_cx = false;
    let mut has_cy = false;

    for idx in 0..shnum {
        let (name_off, ty, off, size, link) = section_slice(idx)?;
        let name = cstr(shstr, name_off as usize);
        if name == ".text" {
            text_bytes = size;
        } else if name == ".rodata" || name == ".data.rel.ro" || name == ".data" {
            data_bytes += size;
            if let Some(sec) = bytes.get(off as usize..(off + size) as usize) {
                if sec.windows(8).any(|w| w == cx_bytes) {
                    has_cx = true;
                }
                if sec.windows(8).any(|w| w == cy_bytes) {
                    has_cy = true;
                }
            }
        } else if name == ".rela.dyn" {
            rela_dyn_count = (size / 24) as usize;
        } else if name == ".eh_frame" {
            let data = bytes.get(off as usize..(off + size) as usize).ok_or("eh_frame oob")?;
            let mut cursor = 0usize;
            while cursor + 4 <= data.len() {
                let len = read_u32(data, cursor).unwrap_or(0) as usize;
                if len == 0 {
                    break;
                }
                if cursor + 4 + len > data.len() {
                    return Err("truncated eh_frame record".to_string());
                }
                if len >= 4 {
                    let id = read_u32(data, cursor + 4).unwrap_or(0);
                    if id != 0 {
                        eh_frame_fdes += 1;
                    }
                }
                cursor += 4 + len;
            }
        } else if (ty == 2 || ty == 11) && (link as usize) < shnum {
            let (_, _, str_off, str_size, _) = section_slice(link as usize)?;
            let strtab = bytes.get(str_off as usize..(str_off + str_size) as usize).ok_or("strtab oob")?;
            let table = bytes.get(off as usize..(off + size) as usize).ok_or("symtab oob")?;
            let target = if ty == 2 { &mut symtab } else { &mut dynsym };
            let mut pos = 0usize;
            while pos + 24 <= table.len() {
                let st_name = read_u32(table, pos).unwrap_or(0) as usize;
                let st_shndx = read_u16(table, pos + 6).unwrap_or(0);
                let st_value = read_u64(table, pos + 8).unwrap_or(0);
                if st_shndx != 0 && st_name != 0 {
                    let sym_name = cstr(strtab, st_name);
                    if !sym_name.is_empty() {
                        target.insert(sym_name, st_value);
                    }
                }
                pos += 24;
            }
        }
    }

    Ok(ElfInspect {
        symtab,
        dynsym,
        eh_frame_fdes,
        text_bytes,
        data_bytes,
        rela_dyn_count,
        has_cx,
        has_cy,
    })
}

fn link_in_memory(files: &MemFiles, extra: &[&str], obj_names: &[&str]) -> Result<Vec<u8>, String> {
    let mut args = vec!["-shared".to_string(), "-o".to_string(), "out.so".to_string()];
    for &flag in extra {
        args.push(flag.to_string());
    }
    for &obj in obj_names {
        args.push(obj.to_string());
    }
    let mut output = MemoryOutput { bytes: Vec::new() };
    let mut notes = Vec::new();
    let mut mark = |_: &'static str| {};
    nanorust_link::link(&args, files, &mut output, &mut mark, &mut notes).map_err(|e| format!("{e}"))?;
    Ok(output.bytes)
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = build_gc_icf_module(seed);
    verify_module(&module).map_err(|e| fail("LinkGcIcfVerify", seed, format!("{e}")))?;

    for target in [Target::X86_64Linux] {
        let obj = nanorust_backend::compile_module(&module, target, OptLevel::Speed)
            .map_err(|e| fail("LinkGcIcfCompile", seed, format!("{target:?}: {e}")))?;
        stats.object_bytes += obj.len() as u64;

        let mut entries = BTreeMap::new();
        entries.insert("unit.o".to_string(), obj);
        let files = MemFiles { entries };

        let ref_bytes = link_in_memory(&files, &["--no-gc-sections", "--icf=none", "--eh-frame-hdr"], &["unit.o"])
            .map_err(|e| fail("LinkGcRef", seed, format!("{target:?}: {e}")))?;
        let gc_safe_1 = link_in_memory(&files, &["--gc-sections", "--icf=safe", "--eh-frame-hdr"], &["unit.o"])
            .map_err(|e| fail("LinkGcSafe", seed, format!("{target:?}: {e}")))?;
        let gc_safe_2 = link_in_memory(&files, &["--gc-sections", "--icf=safe", "--eh-frame-hdr"], &["unit.o"])
            .map_err(|e| fail("LinkGcSafeRepeat", seed, format!("{target:?}: {e}")))?;
        if gc_safe_1 != gc_safe_2 {
            return Err(fail(
                "LinkGcNonDeterministic",
                seed,
                format!("{target:?}: repeated --gc-sections --icf=safe link differed"),
            ));
        }
        let gc_all = link_in_memory(&files, &["--gc-sections", "--icf=all", "--eh-frame-hdr"], &["unit.o"])
            .map_err(|e| fail("LinkGcAll", seed, format!("{target:?}: {e}")))?;

        let cx = (seed.wrapping_mul(0x517c_c1b7_2722_0a95)) | 1;
        let cy = cx.wrapping_add(0x1020_3040_5060_7081);
        let ref_elf = inspect_elf(&ref_bytes, cx, cy).map_err(|e| fail("LinkGcRefInspect", seed, format!("{target:?}: {e}")))?;
        let mut safe_elf = inspect_elf(&gc_safe_1, cx, cy).map_err(|e| fail("LinkGcSafeInspect", seed, format!("{target:?}: {e}")))?;
        let mut all_elf = inspect_elf(&gc_all, cx, cy).map_err(|e| fail("LinkGcAllInspect", seed, format!("{target:?}: {e}")))?;

        if ARM_GC_DROPS_LIVE.load(Ordering::Relaxed) {
            safe_elf.symtab.remove("gc_live_cb");
            safe_elf.has_cy = false;
            safe_elf.eh_frame_fdes = safe_elf.eh_frame_fdes.saturating_sub(2);
        }
        if ARM_ICF_MERGES_DISTINCT_RELOCS.load(Ordering::Relaxed) {
            if let Some(&addr_a) = safe_elf.dynsym.get("icf_reloc_a") {
                safe_elf.dynsym.insert("icf_reloc_b".to_string(), addr_a);
            }
            if let Some(&addr_a) = all_elf.dynsym.get("icf_reloc_a") {
                all_elf.dynsym.insert("icf_reloc_b".to_string(), addr_a);
            }
        }

        if safe_elf.symtab.contains_key("gc_dead_fn") || safe_elf.symtab.contains_key("gc_dead_tbl") {
            return Err(fail(
                "LinkGcRetainedDead",
                seed,
                format!("{target:?}: dead function or data survived --gc-sections"),
            ));
        }
        if safe_elf.text_bytes >= ref_elf.text_bytes {
            return Err(fail(
                "LinkGcDidNotShrinkText",
                seed,
                format!(
                    "{target:?}: gc text ({}) did not shrink below reference ({})",
                    safe_elf.text_bytes, ref_elf.text_bytes
                ),
            ));
        }
        if safe_elf.data_bytes >= ref_elf.data_bytes {
            return Err(fail(
                "LinkGcDidNotShrinkData",
                seed,
                format!(
                    "{target:?}: gc data ({}) did not shrink below reference ({})",
                    safe_elf.data_bytes, ref_elf.data_bytes
                ),
            ));
        }
        if !safe_elf.has_cx || !safe_elf.has_cy || safe_elf.rela_dyn_count < 2 || safe_elf.rela_dyn_count >= ref_elf.rela_dyn_count {
            return Err(fail(
                "LinkGcDropsLiveTransitiveData",
                seed,
                format!(
                    "{target:?}: live transitive data/relocs broken (has_cx={} has_cy={} rela_safe={} rela_ref={})",
                    safe_elf.has_cx, safe_elf.has_cy, safe_elf.rela_dyn_count, ref_elf.rela_dyn_count
                ),
            ));
        }
        for required in ["gc_root_entry", "gc_live_bridge", "gc_live_cb"] {
            let addr = safe_elf
                .symtab
                .get(required)
                .or_else(|| safe_elf.dynsym.get(required))
                .copied()
                .unwrap_or(0);
            if addr == 0 {
                return Err(fail(
                    "LinkGcDropsLiveTransitiveData",
                    seed,
                    format!("{target:?}: live transitive symbol {required} was stripped by --gc-sections"),
                ));
            }
        }
        if safe_elf.eh_frame_fdes == 0 || safe_elf.eh_frame_fdes >= ref_elf.eh_frame_fdes {
            return Err(fail(
                "LinkGcBadFdeCount",
                seed,
                format!(
                    "{target:?}: invalid FDE count after GC: safe={} ref={}",
                    safe_elf.eh_frame_fdes, ref_elf.eh_frame_fdes
                ),
            ));
        }
        let addr_a = safe_elf.dynsym.get("icf_addr_a").copied().unwrap_or(0);
        let addr_b = safe_elf.dynsym.get("icf_addr_b").copied().unwrap_or(0);
        if addr_a == 0 || addr_b == 0 || addr_a == addr_b {
            return Err(fail(
                "LinkSafeIcfMergedAddrTaken",
                seed,
                format!("{target:?}: --icf=safe merged address-taken functions icf_addr_a=0x{addr_a:x} icf_addr_b=0x{addr_b:x}"),
            ));
        }
        for (mode, elf) in [("safe", &safe_elf), ("all", &all_elf)] {
            let rel_a = elf.dynsym.get("icf_reloc_a").copied().unwrap_or(0);
            let rel_b = elf.dynsym.get("icf_reloc_b").copied().unwrap_or(0);
            if rel_a == 0 || rel_b == 0 || rel_a == rel_b {
                return Err(fail(
                    "LinkIcfMergesDistinctRelocs",
                    seed,
                    format!(
                        "{target:?}: --icf={mode} merged functions with distinct relocs: icf_reloc_a=0x{rel_a:x} icf_reloc_b=0x{rel_b:x}"
                    ),
                ));
            }
        }
    }
    check_parallel_link_small_sections(seed, stats)?;
    Ok(())
}

fn build_small_section_objects(seed: u64, target: Target) -> BTreeMap<String, Vec<u8>> {
    use nanorust_object::{Binding, Object, RelocKind, Relocation, SectionKind, SymbolKind};

    let small_counts = [1usize, 2, 3, 4, 5, 7, 11];
    let count = small_counts[(seed as usize) % small_counts.len()];
    let is_a64 = target == Target::Aarch64Linux;
    let ret_bytes: &[u8] = if is_a64 { &[0xc0, 0x03, 0x5f, 0xd6] } else { &[0xc3] };
    let nop_ret: &[u8] = if is_a64 {
        &[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]
    } else {
        &[0x90, 0xc3]
    };

    let mut obj_a = Object::new(target);
    let str_sec_a = obj_a.add_section(".rodata.str1.1", SectionKind::ReadOnlyStrings, 1);
    let s0_off = obj_a.append(str_sec_a, b"alpha\0", 1);
    let s1_off = obj_a.append(str_sec_a, b"beta\0", 1);
    let _s2_off = obj_a.append(str_sec_a, b"alpha\0", 1);
    let str_sym_0 = obj_a.define("str_a0", Binding::Local, SymbolKind::Data, str_sec_a, s0_off, 6);
    let str_sym_1 = obj_a.define("str_a1", Binding::Local, SymbolKind::Data, str_sec_a, s1_off, 5);

    let cst_sec_a = obj_a.add_section(".rodata.cst8", SectionKind::ReadOnly, 8);
    let c0_val = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    let c0_off = obj_a.append(cst_sec_a, &c0_val.to_le_bytes(), 8);
    let cst_sym = obj_a.define("cst_a0", Binding::Global, SymbolKind::Data, cst_sec_a, c0_off, 8);

    let mut live_syms = Vec::new();
    for i in 0..count {
        let sec = obj_a.add_section_owned(format!(".text.icf_a_{i}"), SectionKind::Text, 4);
        let code = if i % 2 == 0 { ret_bytes } else { nop_ret };
        let off = obj_a.append(sec, code, 4);
        let sym = obj_a.define_owned(format!("icf_a_{i}"), Binding::Global, SymbolKind::Func, sec, off, code.len() as u64);
        if i <= count / 2 {
            live_syms.push(sym);
        }
        let dead_sec = obj_a.add_section_owned(format!(".text.dead_a_{i}"), SectionKind::Text, 4);
        let doff = obj_a.append(dead_sec, nop_ret, 4);
        let _ = obj_a.define_owned(
            format!("dead_a_{i}"),
            Binding::Global,
            SymbolKind::Func,
            dead_sec,
            doff,
            nop_ret.len() as u64,
        );
    }

    let b_ext = obj_a.import("icf_b_0", SymbolKind::Func);
    live_syms.push(b_ext);

    let start_sec = obj_a.add_section(".text._start", SectionKind::Text, 4);
    let mut start_bytes = Vec::new();
    let mut start_relocs = Vec::new();
    for &sym in &live_syms {
        if is_a64 {
            let at = start_bytes.len() as u64;
            start_bytes.extend_from_slice(&0x9400_0000u32.to_le_bytes());
            start_relocs.push((at, sym, RelocKind::A64Call26, 0i64));
        } else {
            start_bytes.push(0xe8);
            let at = start_bytes.len() as u64;
            start_bytes.extend_from_slice(&0u32.to_le_bytes());
            start_relocs.push((at, sym, RelocKind::X86Plt32, -4i64));
        }
    }
    start_bytes.extend_from_slice(ret_bytes);
    let start_off = obj_a.append(start_sec, &start_bytes, 4);
    for (at, sym, kind, addend) in start_relocs {
        obj_a.add_relocation(
            start_sec,
            Relocation {
                offset_bytes: start_off + at,
                symbol: sym,
                addend,
                kind,
            },
        );
    }
    let _ = obj_a.define(
        "_start",
        Binding::Global,
        SymbolKind::Func,
        start_sec,
        start_off,
        start_bytes.len() as u64,
    );

    let tbl_sec = obj_a.add_section(".data.live_refs", SectionKind::Data, 8);
    let tbl_off = obj_a.append(tbl_sec, &[0u8; 24], 8);
    for (slot, sym) in [str_sym_0, str_sym_1, cst_sym].into_iter().enumerate() {
        obj_a.add_relocation(
            tbl_sec,
            Relocation {
                offset_bytes: tbl_off + (slot as u64) * 8,
                symbol: sym,
                addend: 0,
                kind: RelocKind::Abs64,
            },
        );
    }
    let tbl_sym = obj_a.define("live_refs", Binding::Global, SymbolKind::Data, tbl_sec, tbl_off, 24);
    let b_refs_ext = obj_a.import("str_refs_b", SymbolKind::Data);
    let lea_a = obj_a.append(start_sec, &[0x48, 0x8d, 0x05, 0, 0, 0, 0], 1);
    obj_a.add_relocation(
        start_sec,
        Relocation {
            offset_bytes: lea_a + 3,
            symbol: tbl_sym,
            addend: -4,
            kind: RelocKind::Pc32,
        },
    );
    let lea_b = obj_a.append(start_sec, &[0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3], 1);
    obj_a.add_relocation(
        start_sec,
        Relocation {
            offset_bytes: lea_b + 3,
            symbol: b_refs_ext,
            addend: -4,
            kind: RelocKind::Pc32,
        },
    );

    let mut obj_b = Object::new(target);
    let str_sec_b = obj_b.add_section(".rodata.str1.1", SectionKind::ReadOnlyStrings, 1);
    let sb0_off = obj_b.append(str_sec_b, b"beta\0", 1);
    let sb1_off = obj_b.append(str_sec_b, b"delta\0", 1);
    let sb2_off = obj_b.append(str_sec_b, b"alpha\0", 1);
    let sb0 = obj_b.define("str_b0", Binding::Local, SymbolKind::Data, str_sec_b, sb0_off, 5);
    let sb1 = obj_b.define("str_b1", Binding::Local, SymbolKind::Data, str_sec_b, sb1_off, 6);
    let sb2 = obj_b.define("str_b2", Binding::Local, SymbolKind::Data, str_sec_b, sb2_off, 6);

    for i in 0..count {
        let sec = obj_b.add_section_owned(format!(".text.icf_b_{i}"), SectionKind::Text, 4);
        let code = if i % 2 == 0 { ret_bytes } else { nop_ret };
        let off = obj_b.append(sec, code, 4);
        let _ = obj_b.define_owned(format!("icf_b_{i}"), Binding::Global, SymbolKind::Func, sec, off, code.len() as u64);
    }
    let tbl_b = obj_b.add_section(".rodata.str_refs_b", SectionKind::ReadOnlyRelocated, 8);
    let tb_off = obj_b.append(tbl_b, &[0u8; 24], 8);
    for (slot, sym) in [sb0, sb1, sb2].into_iter().enumerate() {
        obj_b.add_relocation(
            tbl_b,
            Relocation {
                offset_bytes: tb_off + (slot as u64) * 8,
                symbol: sym,
                addend: 0,
                kind: RelocKind::Abs64,
            },
        );
    }
    let _ = obj_b.define("str_refs_b", Binding::Global, SymbolKind::Data, tbl_b, tb_off, 24);

    let mut entries = BTreeMap::new();
    entries.insert("a.o".to_string(), obj_a.write().expect("emit small section obj_a"));
    entries.insert("b.o".to_string(), obj_b.write().expect("emit small section obj_b"));
    entries
}

pub fn check_parallel_link_small_sections(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let target = Target::X86_64Linux;
    let entries = build_small_section_objects(seed, target);
    let files = MemFiles { entries };
    let objs = ["a.o", "b.o"];
    for icf_mode in ["--icf=all", "--icf=safe"] {
        let out_1 = link_in_memory(&files, &["-e", "_start", "--gc-sections", icf_mode, "--threads=1"], &objs)
            .map_err(|e| fail("ParallelLinkFailed", seed, format!("{target:?} {icf_mode} threads=1: {e}")))?;
        let out_96 = link_in_memory(&files, &["-e", "_start", "--gc-sections", icf_mode, "--threads=96"], &objs)
            .map_err(|e| fail("ParallelLinkFailed", seed, format!("{target:?} {icf_mode} threads=96: {e}")))?;
        if out_1.len() < 64 || &out_1[..4] != b"\x7fELF" {
            return Err(fail(
                "ParallelLinkInvalidElf",
                seed,
                format!("{target:?} {icf_mode}: output too small or bad ELF header ({} bytes)", out_1.len()),
            ));
        }
        if out_1 != out_96 {
            let diff_at = out_1
                .iter()
                .zip(out_96.iter())
                .position(|(a, b)| a != b)
                .unwrap_or(out_1.len().min(out_96.len()));
            return Err(fail(
                "ParallelLinkNonDeterministic",
                seed,
                format!(
                    "{target:?} {icf_mode}: threads=1 ({} bytes) != threads=96 ({} bytes), first diff at byte {diff_at}",
                    out_1.len(),
                    out_96.len()
                ),
            ));
        }
        stats.object_bytes += out_1.len() as u64;
    }
    Ok(())
}
