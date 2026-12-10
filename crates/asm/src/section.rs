use crate::expand::{DirectiveEffect, GlobalDirectives};
use crate::{AsmError, CODE_BYTES_MAX, DataReloc, GlobalData, GlobalSymbol};

pub const DATA_SECTIONS_MAX: usize = 64;
pub const SECTION_STACK_MAX: usize = 16;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SectionSpec {
    pub name: String,
    pub writable: bool,
    pub zero_fill: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SectionChange {
    Set(Option<SectionSpec>),
    Push(Option<SectionSpec>),
    Pop,
}

struct DataBuffer {
    spec: SectionSpec,
    align: usize,
    bytes: Vec<u8>,
    relocs: Vec<DataReloc>,
    labels: Vec<(String, usize)>,
}

#[derive(Default)]
pub struct Sections {
    current: Option<usize>,
    stack: Vec<Option<usize>>,
    buffers: Vec<DataBuffer>,
}

impl Sections {
    pub fn in_text(&self) -> bool {
        self.current.is_none()
    }

    pub fn change(&mut self, change: SectionChange) -> Result<(), AsmError> {
        match change {
            SectionChange::Set(spec) => self.current = self.select(spec)?,
            SectionChange::Push(spec) => {
                if self.stack.len() >= SECTION_STACK_MAX {
                    return Err(AsmError::Unsupported("section stack too deep".to_string()));
                }
                self.stack.push(self.current);
                self.current = self.select(spec)?;
            }
            SectionChange::Pop => {
                let Some(previous) = self.stack.pop() else {
                    return Err(AsmError::Unsupported(".popsection without .pushsection".to_string()));
                };
                self.current = previous;
            }
        }
        Ok(())
    }

    fn select(&mut self, spec: Option<SectionSpec>) -> Result<Option<usize>, AsmError> {
        let Some(spec) = spec else {
            return Ok(None);
        };
        if let Some(index) = self.buffers.iter().position(|buffer| buffer.spec.name == spec.name) {
            if self.buffers[index].spec != spec {
                return Err(AsmError::Unsupported(format!("section {} redeclared with other flags", spec.name)));
            }
            return Ok(Some(index));
        }
        if self.buffers.len() >= DATA_SECTIONS_MAX {
            return Err(AsmError::Unsupported("too many data sections".to_string()));
        }
        self.buffers.push(DataBuffer {
            spec,
            align: 1,
            bytes: Vec::new(),
            relocs: Vec::new(),
            labels: Vec::new(),
        });
        Ok(Some(self.buffers.len() - 1))
    }

    fn buffer(&mut self) -> &mut DataBuffer {
        let index = self.current.expect("data section selected");
        &mut self.buffers[index]
    }

    pub fn labels(&mut self, labels: Vec<(String, usize)>) {
        let buffer = self.buffer();
        let offset = buffer.bytes.len();
        buffer.labels.extend(labels.into_iter().map(|(name, _)| (name, offset)));
    }

    pub fn data(&mut self, effect: DirectiveEffect, line: &str) -> Result<(), AsmError> {
        let buffer = self.buffer();
        match effect {
            DirectiveEffect::None | DirectiveEffect::SyntaxAtt(_) | DirectiveEffect::Section(_) => {}
            DirectiveEffect::EmitBytes(bytes) => buffer.bytes.extend_from_slice(&bytes),
            DirectiveEffect::EmitData(bytes, relocs) => {
                let base = buffer.bytes.len();
                buffer.relocs.extend(relocs.into_iter().map(|reloc| DataReloc {
                    offset: base + reloc.offset,
                    ..reloc
                }));
                buffer.bytes.extend_from_slice(&bytes);
            }
            DirectiveEffect::Align { bytes, fill, max } => {
                let pad = (bytes - buffer.bytes.len() % bytes) % bytes;
                if max.is_some() {
                    return Err(AsmError::Unsupported(format!("alignment limit in data section {line}")));
                }
                buffer.align = buffer.align.max(bytes);
                buffer.bytes.resize(buffer.bytes.len() + pad, fill.unwrap_or(0));
            }
        }
        if buffer.bytes.len() > CODE_BYTES_MAX {
            return Err(AsmError::Unsupported("data section too large".to_string()));
        }
        Ok(())
    }

    pub fn finish(self, directives: &GlobalDirectives, text_labels: &[(String, usize)]) -> Result<Vec<GlobalData>, AsmError> {
        let mut datas: Vec<GlobalData> = Vec::with_capacity(self.buffers.len());
        for buffer in self.buffers {
            if buffer.labels.len() > 1 {
                return Err(AsmError::Unsupported(format!(
                    "several labels in data section {}",
                    buffer.spec.name
                )));
            }
            let label = match buffer.labels.into_iter().next() {
                None => None,
                Some((name, offset)) => {
                    if offset != 0 || buffer.bytes.is_empty() || name.chars().all(|c| c.is_ascii_digit()) {
                        return Err(AsmError::Unsupported(format!(
                            "label {name} inside data section {}",
                            buffer.spec.name
                        )));
                    }
                    let taken_by_text = text_labels.iter().any(|(text, _)| *text == name);
                    let taken_by_data = datas.iter().any(|data| data.label.as_ref().is_some_and(|sym| sym.name == name));
                    if taken_by_text || taken_by_data {
                        return Err(AsmError::Syntax(format!("label {name} defined twice")));
                    }
                    let attrs = directives.attrs.get(&name);
                    Some(GlobalSymbol {
                        offset: 0,
                        size: buffer.bytes.len(),
                        global: attrs.is_some_and(|a| a.global),
                        weak: attrs.is_some_and(|a| a.weak),
                        hidden: attrs.is_some_and(|a| a.hidden),
                        protected: attrs.is_some_and(|a| a.protected),
                        name,
                    })
                }
            };
            if buffer.spec.zero_fill && (buffer.bytes.iter().any(|&b| b != 0) || !buffer.relocs.is_empty()) {
                return Err(AsmError::Unsupported(format!(
                    "initialized bytes in zero-fill section {}",
                    buffer.spec.name
                )));
            }
            if buffer.bytes.is_empty() {
                continue;
            }
            datas.push(GlobalData {
                section: buffer.spec.name,
                writable: buffer.spec.writable,
                zero_fill: buffer.spec.zero_fill,
                align: buffer.align,
                bytes: buffer.bytes,
                relocs: buffer.relocs,
                label,
            });
        }
        Ok(datas)
    }
}

pub fn parse_named(head: &str, tail: &str, macho: bool) -> Result<SectionSpec, AsmError> {
    if !tail.trim().is_empty() {
        return Err(AsmError::Unsupported(format!("directive {head} {tail}")));
    }
    let (name, writable, zero_fill) = match (head, macho) {
        (".data", false) => (".data", true, false),
        (".bss", false) => (".bss", true, true),
        (".rodata", false) => (".rodata", false, false),
        (".data", true) => ("__DATA,__data", true, false),
        (".const_data", true) => ("__DATA,__const", true, false),
        (".const", true) => ("__TEXT,__const", false, false),
        _ => return Err(AsmError::Unsupported(format!("directive {head}"))),
    };
    Ok(SectionSpec {
        name: name.to_string(),
        writable,
        zero_fill,
    })
}

pub fn parse_section(spec: &str, macho: bool) -> Result<SectionSpec, AsmError> {
    let parts = split_args(spec);
    if parts.is_empty() || parts.iter().any(|part| part.is_empty()) {
        return Err(AsmError::Unsupported(format!("section {spec}")));
    }
    if macho {
        parse_macho(&parts, spec)
    } else {
        parse_elf(&parts, spec)
    }
}

fn split_args(spec: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut current = String::new();
    let mut in_quote = false;
    for c in spec.chars() {
        match c {
            '"' => in_quote = !in_quote,
            ',' if !in_quote => parts.push(std::mem::take(&mut current).trim().to_string()),
            _ => current.push(c),
        }
    }
    parts.push(current.trim().to_string());
    parts
}

fn parse_elf(parts: &[String], spec: &str) -> Result<SectionSpec, AsmError> {
    let unsupported = || AsmError::Unsupported(format!("section {spec}"));
    let name = parts[0].as_str();
    let is = |prefix: &str| name == prefix || name.starts_with(&format!("{prefix}."));
    let is_init = is(".init_array");
    let is_fini = is(".fini_array");
    let default_writable = is(".data") || is(".bss") || is_init || is_fini;
    let default_known = default_writable || is(".rodata");
    if is(".tdata") || is(".tbss") || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '$') {
        return Err(unsupported());
    }
    let writable = match parts.get(1) {
        None => {
            if !default_known {
                return Err(unsupported());
            }
            default_writable
        }
        Some(flags) => {
            if !flags.contains('a') || !flags.chars().all(|c| matches!(c, 'a' | 'w' | 'M' | 'S')) {
                return Err(unsupported());
            }
            flags.contains('w')
        }
    };
    let mut zero_fill = is(".bss");
    if let Some(kind) = parts.get(2) {
        match kind.trim_start_matches(['@', '%']) {
            "progbits" => {}
            "nobits" => zero_fill = true,
            "init_array" if is_init => {}
            "fini_array" if is_fini => {}
            _ => return Err(unsupported()),
        }
    }
    let merge = parts.get(1).is_some_and(|flags| flags.contains('M'));
    let extra = parts.len().saturating_sub(3);
    let entsize_ok = parts.get(3).is_none_or(|size| size.chars().all(|c| c.is_ascii_digit()));
    if extra > usize::from(merge) || !entsize_ok {
        return Err(unsupported());
    }
    Ok(SectionSpec {
        name: name.to_string(),
        writable,
        zero_fill,
    })
}

fn parse_macho(parts: &[String], spec: &str) -> Result<SectionSpec, AsmError> {
    let unsupported = || AsmError::Unsupported(format!("section {spec}"));
    if parts.len() < 2 || parts.len() > 4 {
        return Err(unsupported());
    }
    let segment = parts[0].as_str();
    let section = parts[1].as_str();
    let valid_name = |name: &str| name.len() <= 16 && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.');
    if !valid_name(segment) || !valid_name(section) || !matches!(segment, "__DATA" | "__DATA_CONST" | "__TEXT") {
        return Err(unsupported());
    }
    let mut zero_fill = section == "__bss" || section == "__common";
    if let Some(kind) = parts.get(2) {
        match kind.as_str() {
            "zerofill" => zero_fill = true,
            "regular" | "cstring_literals" | "4byte_literals" | "8byte_literals" | "16byte_literals" | "literal_pointers"
            | "mod_init_funcs" | "mod_term_funcs" => {}
            _ => return Err(unsupported()),
        }
    }
    if let Some(attrs) = parts.get(3)
        && !attrs
            .split('+')
            .all(|attr| matches!(attr.trim(), "no_dead_strip" | "live_support" | "strip_static_syms" | "no_toc"))
    {
        return Err(unsupported());
    }
    if zero_fill && segment == "__TEXT" {
        return Err(unsupported());
    }
    Ok(SectionSpec {
        name: parts.join(","),
        writable: segment == "__DATA",
        zero_fill,
    })
}
