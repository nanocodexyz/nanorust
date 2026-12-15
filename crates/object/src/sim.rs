use crate::read::{Summary, SummaryReloc, SummarySection, SummarySymbol, SummaryTarget, canonical_kind, masks_bytes, read};
use crate::unwind::{self, Cfi};
use crate::{
    Arch, Binding, Definition, Format, Object, ObjectError, RelocKind, Relocation, SectionKind, Symbol, SymbolId, SymbolKind, Target,
    Visibility, elf, macho,
};

pub const SECTION_COUNT_RANDOM_MAX: u64 = 12;
pub const SYMBOL_COUNT_RANDOM_MAX: u64 = 24;
pub const RELOCATION_COUNT_PER_SECTION_MAX: u64 = 10;
pub const SECTION_RANDOM_SIZE_MAX_BYTES: u64 = 256;
pub const EXTENDED_SECTION_COUNT: u64 = 65_300;

pub struct Rng {
    state: u64,
}

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng {
            state: seed ^ 0x9e37_79b9_7f4a_7c15,
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        assert!(bound > 0);
        self.next_u64() % bound
    }

    pub fn chance(&mut self, numerator: u64, denominator: u64) -> bool {
        self.below(denominator) < numerator
    }

    pub fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }

    pub fn range_i64(&mut self, min: i64, max: i64) -> i64 {
        assert!(min <= max);
        let span = (max as i128 - min as i128 + 1) as u128;
        (min as i128 + (u128::from(self.next_u64()) % span) as i128) as i64
    }
}

fn section_name(target: Target, kind: SectionKind, index: u64, rng: &mut Rng) -> String {
    if target.format() == Format::MachO {
        if kind == SectionKind::Unallocated {
            return rng
                .pick(&[
                    ".debug_info",
                    ".debug_line",
                    ".debug_str",
                    ".debug_abbrev",
                    ".nanorust.fnid",
                    ".nanorust.ir",
                    ".comment",
                    ".nanorust.custom_metadata_long_name",
                ])
                .to_string();
        }
        if kind == SectionKind::InitArray && rng.chance(1, 2) {
            return "__DATA,__mod_init_func,mod_init_funcs".to_string();
        }
        if kind == SectionKind::FiniArray && rng.chance(1, 2) {
            return "__DATA,__mod_term_func,mod_term_funcs".to_string();
        }
        if kind == SectionKind::ReadOnlyStrings && rng.chance(1, 2) {
            return "__TEXT,__my_cstr,cstring_literals".to_string();
        }
        if kind == SectionKind::ZeroFill && rng.chance(1, 3) {
            return "__DATA,__my_bss,zerofill".to_string();
        }
        if kind == SectionKind::Data && rng.chance(1, 3) {
            return rng
                .pick(&[
                    "__DATA,__nr0",
                    "__DATA,__nr1,regular,no_dead_strip",
                    "__DATA,__nr2,regular,live_support+no_dead_strip",
                    "__DATA,__nr3,coalesced,strip_static_syms+live_support",
                ])
                .to_string();
        }
        return format!("piece{index}");
    }
    let prefix = match kind {
        SectionKind::Text => ".text",
        SectionKind::Data => ".data",
        SectionKind::ReadOnly => ".rodata",
        SectionKind::ReadOnlyStrings => ".rodata.str1.1",
        SectionKind::ReadOnlyRelocated => ".data.rel.ro",
        SectionKind::ZeroFill => ".bss",
        SectionKind::TlsData => ".tdata",
        SectionKind::TlsZeroFill => ".tbss",
        SectionKind::InitArray => ".init_array",
        SectionKind::FiniArray => ".fini_array",
        SectionKind::EhFrame => ".eh_frame",
        SectionKind::Note => ".note.nanorust",
        SectionKind::Unallocated => ".comment",
    };
    format!("{prefix}.s{index}")
}

fn random_addend(target: Target, kind: RelocKind, rng: &mut Rng) -> i64 {
    if rng.chance(1, 3) {
        return 0;
    }
    if target.format() == Format::MachO {
        return match kind {
            RelocKind::A64GotPage21
            | RelocKind::A64GotLo12
            | RelocKind::A64TlvPage21
            | RelocKind::A64TlvLo12
            | RelocKind::PointerToGotPc32 => 0,
            RelocKind::Abs64 => rng.range_i64(i64::from(i32::MIN), i64::from(i32::MAX)),
            RelocKind::Pc32 | RelocKind::Pc64 => rng.range_i64(-(1 << 20), 1 << 20),
            _ => rng.range_i64(-(1 << 23), (1 << 23) - 1),
        };
    }
    rng.range_i64(i64::from(i32::MIN), i64::from(i32::MAX))
}

pub fn random_object(seed: u64, target: Target) -> Object {
    let mut rng = Rng::new(seed.wrapping_mul(3).wrapping_add(target as u64));
    let mut object = Object::new(target);
    let kinds: Vec<SectionKind> = SectionKind::ALL
        .iter()
        .copied()
        .filter(|&k| k != SectionKind::EhFrame && (target.format() == Format::Elf || k != SectionKind::Note))
        .collect();
    let section_count = rng.below(SECTION_COUNT_RANDOM_MAX);
    for index in 0..section_count {
        let kind = rng.pick(&kinds);
        let name = section_name(target, kind, index, &mut rng);
        let minimum_align: u64 = if kind == SectionKind::Text && target.arch() == Arch::Aarch64 {
            4
        } else {
            1
        };
        let random_align = (1u64 << rng.below(6)).max(minimum_align);
        let align = if kind == SectionKind::Note { 4 } else { random_align };
        let id = object.add_section(&name, kind, align);
        object.section_mut(id).retain = rng.chance(1, 8);
        if kind.is_zero_fill() {
            let size = rng.below(SECTION_RANDOM_SIZE_MAX_BYTES * 2);
            object.reserve_zero_fill(id, size, align);
            continue;
        }
        let mut length = rng.below(SECTION_RANDOM_SIZE_MAX_BYTES);
        if matches!(kind, SectionKind::InitArray | SectionKind::FiniArray) {
            length -= length % 8;
        }
        let mut bytes: Vec<u8> = (0..length).map(|_| rng.next_u64() as u8).collect();
        if kind == SectionKind::Note {
            let words = rng.below(8);
            bytes = Vec::with_capacity(24 + words as usize * 4);
            bytes.extend_from_slice(&9u32.to_le_bytes());
            bytes.extend_from_slice(&((words * 4) as u32).to_le_bytes());
            bytes.extend_from_slice(&1u32.to_le_bytes());
            bytes.extend_from_slice(b"nanorust\0\0\0\0");
            bytes.extend((0..words * 4).map(|_| rng.next_u64() as u8));
        }
        if kind == SectionKind::ReadOnlyStrings {
            for byte in &mut bytes {
                if *byte == 0 || rng.chance(1, 8) {
                    *byte = if rng.chance(1, 2) { 0 } else { b'a' + rng.below(26) as u8 };
                }
            }
            bytes.push(0);
        }
        object.append(id, &bytes, align);
    }
    if target.format() == Format::Elf && rng.chance(1, 200) {
        for index in 0..EXTENDED_SECTION_COUNT {
            let id = object.add_section(&format!(".data.x{index}"), SectionKind::Data, 1);
            object.append(id, &[index as u8], 1);
        }
        let last = crate::SectionId(object.sections.len() as u32 - 1);
        object.define(&format!("extended_{seed}"), Binding::Global, SymbolKind::Data, last, 0, 1);
    }

    let symbol_count = rng.below(SYMBOL_COUNT_RANDOM_MAX);
    for index in 0..symbol_count {
        let name = format!("sym_{seed}_{index}");
        let choice = rng.below(10);
        let section_total = object.sections.len() as u64;
        let (binding, definition) = if choice < 6 && section_total > 0 {
            let section = crate::SectionId(rng.below(section_total) as u32);
            let limit = object.section(section).size_bytes();
            let offset_bytes = rng.below(limit + 1);
            let size_bytes = rng.below(limit - offset_bytes + 1);
            let binding = rng.pick(&[Binding::Local, Binding::Global, Binding::Weak]);
            (
                binding,
                Definition::Defined {
                    section,
                    offset_bytes,
                    size_bytes,
                },
            )
        } else if choice < 8 {
            (rng.pick(&[Binding::Global, Binding::Weak]), Definition::Undefined)
        } else if choice < 9 {
            (
                rng.pick(&[Binding::Local, Binding::Global]),
                Definition::Absolute {
                    value: rng.next_u64() >> rng.below(64),
                },
            )
        } else {
            (
                Binding::Global,
                Definition::Common {
                    size_bytes: 1 + rng.below(512),
                    align_bytes: 1 << rng.below(7),
                },
            )
        };
        let visibilities: &[Visibility] = if target.format() == Format::MachO {
            &[Visibility::Default, Visibility::Hidden]
        } else {
            &[Visibility::Default, Visibility::Hidden, Visibility::Protected]
        };
        let in_tls = match definition {
            Definition::Defined { section, .. } => object.section(section).kind.is_tls(),
            _ => false,
        };
        let kind = if in_tls {
            SymbolKind::Tls
        } else {
            rng.pick(&[SymbolKind::NoType, SymbolKind::Func, SymbolKind::Data])
        };
        let visibility = rng.pick(visibilities);
        object.add_symbol(Symbol {
            name,
            binding,
            visibility,
            kind,
            definition,
        });
    }

    let kinds: Vec<RelocKind> = RelocKind::ALL.iter().copied().filter(|k| k.supported(target)).collect();
    for index in 0..object.sections.len() {
        let section = &object.sections[index];
        if section.kind.is_zero_fill() || section.kind == SectionKind::Note || section.bytes.len() < 8 {
            continue;
        }
        let length = section.bytes.len() as u64;
        let count = rng.below(RELOCATION_COUNT_PER_SECTION_MAX);
        let mut taken: Vec<(u64, u64)> = Vec::new();
        for _ in 0..count {
            let kind = rng.pick(&kinds);
            let width = kind.width_bytes();
            let slots = (length - width) / 4 + 1;
            let offset_bytes = rng.below(slots) * 4;
            if taken.iter().any(|&(start, end)| offset_bytes < end && start < offset_bytes + width) {
                continue;
            }
            taken.push((offset_bytes, offset_bytes + width));
            let symbol = if object.symbols.is_empty() || rng.chance(1, 6) {
                object.import(&format!("import_{}", rng.below(4)), SymbolKind::NoType)
            } else {
                SymbolId(rng.below(object.symbols.len() as u64) as u32)
            };
            let addend = random_addend(target, kind, &mut rng);
            object.add_relocation(
                crate::SectionId(index as u32),
                Relocation {
                    offset_bytes,
                    symbol,
                    addend,
                    kind,
                },
            );
        }
    }

    add_random_frames(&mut object, &mut rng);

    if target.format() == Format::Elf && !object.sections.is_empty() && !object.symbols.is_empty() {
        for _ in 0..rng.below(3) {
            let signature = SymbolId(rng.below(object.symbols.len() as u64) as u32);
            let group = object.add_group(signature);
            for _ in 0..1 + rng.below(3) {
                let section = crate::SectionId(rng.below(object.sections.len() as u64) as u32);
                object.set_group(section, group);
            }
        }
    }
    object
}

fn mask(summary: &mut Summary, fields: &[(usize, u64, u64)]) {
    summary.normalize(fields);
}

fn binding_char(symbol: &Symbol, format: Format) -> char {
    match symbol.binding {
        Binding::Local => 'L',
        Binding::Global => 'G',
        Binding::Weak
            if format == Format::MachO && matches!(symbol.definition, Definition::Absolute { .. } | Definition::Common { .. }) =>
        {
            'G'
        }
        Binding::Weak => 'W',
    }
}

pub fn summarize(object: &Object) -> Result<Summary, ObjectError> {
    object.validate()?;
    let lowered;
    let object = if object.frames.is_empty() {
        object
    } else {
        lowered = object.lowered()?;
        &lowered
    };
    match object.target.format() {
        Format::Elf => Ok(summarize_elf(object)),
        Format::MachO => summarize_macho(object),
    }
}

fn summarize_elf(object: &Object) -> Summary {
    let mut summary = Summary {
        target: object.target,
        sections: Vec::new(),
        symbols: Vec::new(),
        relocations: Vec::new(),
        groups: Vec::new(),
    };
    let mut fields = Vec::new();
    let mut index_of = vec![usize::MAX; object.sections.len()];
    for (index, section) in object.sections.iter().enumerate() {
        if section.name == ".note.GNU-stack" {
            continue;
        }
        index_of[index] = summary.sections.len();
        let (kind, mut flags, entsize) = elf::section_type_flags(object, section.kind);
        if section.group.is_some() {
            flags |= 0x200;
        }
        if section.retain {
            flags |= 0x20_0000;
        }
        summary.sections.push(SummarySection {
            name: section.name.clone(),
            attributes: format!("type={kind:#x} flags={flags:#x} entsize={entsize}"),
            align_bytes: section.align_bytes.max(1),
            size_bytes: section.size_bytes(),
            bytes: if section.kind.is_zero_fill() {
                Vec::new()
            } else {
                section.bytes.clone()
            },
        });
    }
    for symbol in &object.symbols {
        let definition = match symbol.definition {
            Definition::Undefined => "undefined".to_string(),
            Definition::Absolute { value } => format!("absolute:{value:#x}"),
            Definition::Common { align_bytes, .. } => format!("common:align={align_bytes}"),
            Definition::Defined { section, offset_bytes, .. } => format!("section{}+{offset_bytes:#x}", index_of[section.index()]),
        };
        let size_bytes = match symbol.definition {
            Definition::Defined { size_bytes, .. } | Definition::Common { size_bytes, .. } => size_bytes,
            _ => 0,
        };
        summary.symbols.push(SummarySymbol {
            name: crate::elf::mangle(&symbol.name).to_string(),
            binding: binding_char(symbol, Format::Elf),
            visibility: match symbol.visibility {
                Visibility::Default => 'D',
                Visibility::Hidden => 'H',
                Visibility::Protected => 'P',
            },
            kind: match symbol.kind {
                SymbolKind::NoType => 'N',
                SymbolKind::Data => 'O',
                SymbolKind::Func => 'F',
                SymbolKind::Tls => 'T',
            },
            definition,
            size_bytes,
        });
    }
    for (index, section) in object.sections.iter().enumerate() {
        for relocation in &section.relocations {
            let symbol = object.symbol(relocation.symbol);
            let target = match symbol.definition {
                Definition::Defined { section, offset_bytes, .. } if symbol.binding == Binding::Local => SummaryTarget::Section {
                    index: index_of[section.index()],
                    addend: relocation.addend.wrapping_add(offset_bytes as i64),
                },
                _ => SummaryTarget::Named {
                    name: crate::elf::mangle(&symbol.name).to_string(),
                    addend: relocation.addend,
                },
            };
            if masks_bytes(relocation.kind) {
                fields.push((index_of[index], relocation.offset_bytes, relocation.kind.width_bytes()));
            }
            summary.relocations.push(SummaryReloc {
                section: index_of[index],
                offset_bytes: relocation.offset_bytes,
                kind: relocation.kind,
                target,
            });
        }
    }
    for (group, info) in object.groups.iter().enumerate() {
        let members: Vec<usize> = object
            .sections
            .iter()
            .enumerate()
            .filter(|(_, s)| s.group.is_some_and(|g| g.index() == group))
            .map(|(i, _)| index_of[i])
            .collect();
        if !members.is_empty() {
            summary.groups.push((object.symbol(info.signature).name.clone(), members));
        }
    }
    mask(&mut summary, &fields);
    summary
}

fn summarize_macho(object: &Object) -> Result<Summary, ObjectError> {
    macho::check_visibility(object)?;
    let object = &macho::lower_thread_locals(object);
    let layout = macho::layout(object)?;
    let position = |merged: usize| layout.number[merged] as usize - 1;
    let mut summary = Summary {
        target: object.target,
        sections: Vec::new(),
        symbols: Vec::new(),
        relocations: Vec::new(),
        groups: Vec::new(),
    };
    for &at in &layout.order {
        let merged = &layout.merged[at];
        let bytes = if merged.is_zero_fill() {
            Vec::new()
        } else {
            vec![0u8; merged.size_bytes as usize]
        };
        summary.sections.push(SummarySection {
            name: crate::macho::canonical_section_name(&merged.segment, &merged.section),
            attributes: format!("flags={:#x}", merged.flags),
            align_bytes: merged.align_bytes,
            size_bytes: merged.size_bytes,
            bytes,
        });
    }
    let mut fields = Vec::new();
    for (index, section) in object.sections.iter().enumerate() {
        let merged_index = layout.piece_merged[index];
        let at = position(merged_index);
        let base = layout.piece_offset[index];
        if !layout.merged[merged_index].is_zero_fill() {
            summary.sections[at].bytes[base as usize..base as usize + section.bytes.len()].copy_from_slice(&section.bytes);
        }
        for relocation in &section.relocations {
            let symbol = object.symbol(relocation.symbol);
            let target = match symbol.definition {
                Definition::Defined {
                    section: owner,
                    offset_bytes,
                    ..
                } if symbol.binding == Binding::Local => SummaryTarget::Section {
                    index: position(layout.piece_merged[owner.index()]),
                    addend: relocation.addend + (layout.piece_offset[owner.index()] + offset_bytes) as i64,
                },
                _ => SummaryTarget::Named {
                    name: macho::mangle(&symbol.name),
                    addend: relocation.addend,
                },
            };
            let offset_bytes = base + relocation.offset_bytes;
            if masks_bytes(relocation.kind) {
                fields.push((at, offset_bytes, relocation.kind.width_bytes()));
            }
            summary.relocations.push(SummaryReloc {
                section: at,
                offset_bytes,
                kind: canonical_kind(object.target, relocation.kind),
                target,
            });
        }
    }
    for symbol in &object.symbols {
        let external = symbol.binding != Binding::Local;
        let (definition, size_bytes) = match symbol.definition {
            Definition::Undefined => ("undefined".to_string(), 0),
            Definition::Absolute { value } => (format!("absolute:{value:#x}"), 0),
            Definition::Common { size_bytes, align_bytes } => (format!("common:align={align_bytes}"), size_bytes),
            Definition::Defined { section, offset_bytes, .. } => {
                let merged = layout.piece_merged[section.index()];
                (
                    format!(
                        "section{}+{:#x}",
                        position(merged),
                        layout.piece_offset[section.index()] + offset_bytes
                    ),
                    0,
                )
            }
        };
        summary.symbols.push(SummarySymbol {
            name: macho::mangle(&symbol.name),
            binding: binding_char(symbol, Format::MachO),
            visibility: if external && symbol.visibility == Visibility::Hidden {
                'H'
            } else {
                'D'
            },
            kind: '-',
            definition,
            size_bytes,
        });
    }
    mask(&mut summary, &fields);
    Ok(summary)
}

pub fn check_object(object: &Object) -> Result<usize, String> {
    let bytes = object.write().map_err(|error| format!("write: {error}"))?;
    let again = object.write().map_err(|error| format!("second write: {error}"))?;
    if bytes != again {
        return Err("two writes of the same object differ".to_string());
    }
    let actual_summary = read(&bytes).map_err(|error| format!("read back: {error}"))?;
    actual_summary.validate_macho_compact_unwind()?;
    let actual = actual_summary.lines();
    let expected = summarize(object).map_err(|error| format!("summarize: {error}"))?.lines();
    for (line, (want, got)) in expected.iter().zip(&actual).enumerate() {
        if want != got {
            return Err(format!("line {line}: expected\n  {want}\ngot\n  {got}"));
        }
    }
    if expected.len() != actual.len() {
        let extra = if expected.len() > actual.len() {
            &expected[actual.len()]
        } else {
            &actual[expected.len()]
        };
        return Err(format!(
            "expected {} summary lines, got {}; first unmatched: {extra}",
            expected.len(),
            actual.len()
        ));
    }
    Ok(bytes.len())
}

pub fn check_seed(seed: u64) -> Result<usize, String> {
    let mut total = 0;
    for target in Target::ALL {
        let object = random_object(seed, target);
        total += check_object(&object).map_err(|error| format!("seed {seed} {}: {error}", target.name()))?;
    }
    Ok(total)
}

fn random_cfi(rng: &mut Rng, target: Target) -> Cfi {
    let (stack, frame, link, saved): (u16, u16, u16, &[u16]) = match target.arch() {
        Arch::X86_64 => (unwind::X86_64_RSP, unwind::X86_64_RBP, unwind::X86_64_RIP, &[3, 12, 13, 14, 15]),
        Arch::Aarch64 => (
            unwind::AARCH64_SP,
            unwind::AARCH64_FP,
            unwind::AARCH64_LR,
            &[19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 72, 73],
        ),
    };
    let slot = -8 * (1 + rng.below(32) as i64);
    let callee = rng.pick(saved);
    match rng.below(9) {
        0 => Cfi::DefCfa {
            register: rng.pick(&[stack, frame]),
            offset: 16 * rng.below(64) as i64,
        },
        1 | 2 => Cfi::DefCfaOffset(16 * rng.below(256) as i64),
        3 => Cfi::DefCfaRegister(rng.pick(&[stack, frame])),
        4..=6 => Cfi::Offset {
            register: rng.pick(&[frame, link, callee, 70, 100]),
            cfa_offset: slot,
        },
        7 => Cfi::Restore(rng.pick(saved)),
        _ => rng.pick(&[Cfi::RememberState, Cfi::RestoreState]),
    }
}

fn add_random_frames(object: &mut Object, rng: &mut Rng) {
    let functions: Vec<(SymbolId, u64)> = object
        .symbols
        .iter()
        .enumerate()
        .filter_map(|(index, symbol)| match symbol.definition {
            Definition::Defined { section, size_bytes, .. }
                if object.sections[section.index()].kind == SectionKind::Text && size_bytes > 0 =>
            {
                Some((SymbolId(index as u32), size_bytes))
            }
            _ => None,
        })
        .collect();
    let lsda_candidates: Vec<SymbolId> = (0..object.symbols.len())
        .filter(|&index| match object.symbols[index].definition {
            Definition::Defined { section, .. } => object.sections[section.index()].kind == SectionKind::ReadOnly,
            _ => false,
        })
        .map(|index| SymbolId(index as u32))
        .collect();
    for (function, size_bytes) in functions {
        if !rng.chance(2, 3) {
            continue;
        }
        let mut cfi = Vec::new();
        let shape = if object.target.arch() == Arch::Aarch64 { rng.below(3) } else { 2 };
        if shape == 0 {
            cfi.push((
                0,
                Cfi::DefCfa {
                    register: unwind::AARCH64_FP,
                    offset: 16,
                },
            ));
            cfi.push((
                0,
                Cfi::Offset {
                    register: unwind::AARCH64_FP,
                    cfa_offset: -16,
                },
            ));
            cfi.push((
                0,
                Cfi::Offset {
                    register: unwind::AARCH64_LR,
                    cfa_offset: -8,
                },
            ));
            if rng.chance(1, 2) {
                cfi.push((
                    0,
                    Cfi::Offset {
                        register: 19,
                        cfa_offset: -24,
                    },
                ));
                cfi.push((
                    0,
                    Cfi::Offset {
                        register: 20,
                        cfa_offset: -32,
                    },
                ));
            }
        } else if shape == 1 {
            cfi.push((0, Cfi::DefCfaOffset(16 * (1 + rng.below(16) as i64))));
            if rng.chance(1, 2) {
                cfi.push((
                    0,
                    Cfi::Offset {
                        register: 19,
                        cfa_offset: -8,
                    },
                ));
                cfi.push((
                    0,
                    Cfi::Offset {
                        register: 20,
                        cfa_offset: -16,
                    },
                ));
            }
        } else {
            let mut at = 0u64;
            let mut depth = 0u32;
            for _ in 0..rng.below(12) {
                at = (at + rng.below(24)).min(size_bytes);
                let op = match random_cfi(rng, object.target) {
                    Cfi::RestoreState if depth == 0 => Cfi::RememberState,
                    other => other,
                };
                match op {
                    Cfi::RememberState => depth += 1,
                    Cfi::RestoreState => depth -= 1,
                    _ => {}
                }
                cfi.push((at as u32, op));
            }
        }
        let personality = if rng.chance(1, 3) {
            Some(object.import(rng.pick(&["__gxx_personality_v0", "rust_eh_personality"]), SymbolKind::NoType))
        } else {
            None
        };
        let lsda = if !lsda_candidates.is_empty() && rng.chance(1, 2) {
            Some(rng.pick(&lsda_candidates))
        } else {
            None
        };
        object.add_frame(unwind::Frame {
            function,
            size_bytes,
            cfi,
            personality,
            lsda,
        });
    }
}
