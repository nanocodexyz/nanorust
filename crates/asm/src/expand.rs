use crate::{AsmError, CODE_BYTES_MAX, GlobalSymbol};
use std::collections::BTreeMap;

pub const REPEAT_NEST_DEPTH_MAX: usize = 32;
pub const EXPANDED_LINES_MAX: usize = 8192;
pub const ALIGN_BYTES_MAX: usize = 4096;

pub fn strip_block_comments(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0usize;
    let mut in_quote = false;
    while i < bytes.len() {
        if in_quote {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                out.push(bytes[i] as char);
                out.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_quote = false;
            }
            out.push(bytes[i] as char);
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_quote = true;
            out.push('"');
            i += 1;
            continue;
        }
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            if i + 1 < bytes.len() {
                i += 2;
            } else {
                break;
            }
            continue;
        }
        let ch = text[i..].chars().next().expect("valid utf8 boundary");
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

pub fn split_statements(text: &str, hash_comments: bool) -> Vec<String> {
    let cleaned = strip_block_comments(text);
    let mut statements = Vec::new();
    for raw_line in cleaned.split('\n') {
        let mut current = String::new();
        let bytes = raw_line.as_bytes();
        let mut i = 0usize;
        let mut in_quote = false;
        while i < bytes.len() {
            if in_quote {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    current.push(bytes[i] as char);
                    current.push(bytes[i + 1] as char);
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    in_quote = false;
                }
                let ch = raw_line[i..].chars().next().expect("utf8");
                current.push(ch);
                i += ch.len_utf8();
                continue;
            }
            if bytes[i] == b'"' {
                in_quote = true;
                current.push('"');
                i += 1;
                continue;
            }
            if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                break;
            }
            if hash_comments && bytes[i] == b'#' {
                break;
            }
            if bytes[i] == b';' {
                let trimmed = current.trim();
                if !trimmed.is_empty() {
                    statements.push(trimmed.to_string());
                }
                current.clear();
                i += 1;
                continue;
            }
            let ch = raw_line[i..].chars().next().expect("utf8");
            current.push(ch);
            i += ch.len_utf8();
        }
        let trimmed = current.trim();
        if !trimmed.is_empty() {
            statements.push(trimmed.to_string());
        }
    }
    statements
}

fn directive_head(line: &str) -> Option<(String, &str)> {
    let trimmed = line.trim();
    if !trimmed.starts_with('.') {
        return None;
    }
    match trimmed.split_once(|c: char| c.is_ascii_whitespace()) {
        Some((head, tail)) => Some((head.to_ascii_lowercase(), tail.trim())),
        None => Some((trimmed.to_ascii_lowercase(), "")),
    }
}

fn is_repeat_open(line: &str) -> bool {
    matches!(
        directive_head(line).as_ref().map(|(head, _)| head.as_str()),
        Some(".irp" | ".irpc" | ".rept")
    )
}

fn is_repeat_close(line: &str) -> bool {
    matches!(directive_head(line).as_ref().map(|(head, _)| head.as_str()), Some(".endr"))
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}

fn parse_param_and_rest<'a>(tail: &'a str, directive: &str) -> Result<(&'a str, &'a str), AsmError> {
    let bytes = tail.as_bytes();
    let mut end = 0usize;
    while end < bytes.len() && is_ident_char(bytes[end]) {
        end += 1;
    }
    if end == 0 {
        return Err(AsmError::Syntax(format!("{directive} missing parameter name")));
    }
    let param = &tail[..end];
    let rest = tail[end..].trim_start();
    let rest = rest.strip_prefix(',').map_or(rest, |after| after.trim_start());
    Ok((param, rest))
}

fn split_irp_values(rest: &str) -> Vec<String> {
    if rest.is_empty() {
        return Vec::new();
    }
    let mut values = Vec::new();
    let mut current = String::new();
    let mut in_quote = false;
    let bytes = rest.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if in_quote {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                current.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_quote = false;
                i += 1;
                continue;
            }
            let ch = rest[i..].chars().next().expect("utf8");
            current.push(ch);
            i += ch.len_utf8();
            continue;
        }
        if bytes[i] == b'"' {
            in_quote = true;
            i += 1;
            continue;
        }
        if bytes[i] == b',' {
            values.push(current.trim().to_string());
            current.clear();
            i += 1;
            continue;
        }
        let ch = rest[i..].chars().next().expect("utf8");
        current.push(ch);
        i += ch.len_utf8();
    }
    values.push(current.trim().to_string());
    values
}

fn parse_irpc_chars(rest: &str) -> Vec<String> {
    let trimmed = rest.trim();
    let body = trimmed.strip_prefix('"').and_then(|s| s.strip_suffix('"')).unwrap_or(trimmed);
    body.chars().map(|c| c.to_string()).collect()
}

fn parse_int(text: &str) -> Option<i64> {
    let text = text.trim();
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        return i64::from_str_radix(hex, 16).ok();
    }
    if let Some(neg) = text.strip_prefix('-') {
        return parse_int(neg).and_then(i64::checked_neg);
    }
    if let Some(bin) = text.strip_prefix("0b").or_else(|| text.strip_prefix("0B")) {
        return i64::from_str_radix(bin, 2).ok();
    }
    text.parse::<i64>().ok()
}

fn substitute_param(line: &str, param: &str, value: &str) -> String {
    if !line.contains('\\') {
        return line.to_string();
    }
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() && is_ident_char(bytes[i + 1]) {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() && is_ident_char(bytes[end]) {
                end += 1;
            }
            if &line[start..end] == param {
                out.push_str(value);
                i = end;
                if bytes[i..].starts_with(b"\\()") {
                    i += 3;
                }
                continue;
            }
            out.push_str(&line[i..end]);
            i = end;
            continue;
        }
        let ch = line[i..].chars().next().expect("utf8");
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn expand_list(lines: &[String], depth: usize, out: &mut Vec<String>) -> Result<(), AsmError> {
    if depth > REPEAT_NEST_DEPTH_MAX {
        return Err(AsmError::Unsupported("nested repeat directives too deep".to_string()));
    }
    let mut i = 0usize;
    while i < lines.len() {
        let line = &lines[i];
        if is_repeat_close(line) {
            return Err(AsmError::Syntax("unmatched .endr".to_string()));
        }
        if let Some((head, tail)) = directive_head(line)
            && matches!(head.as_str(), ".irp" | ".irpc" | ".rept")
        {
            let mut nest = 1usize;
            let body_start = i + 1;
            let mut end_index = None;
            let mut scan = body_start;
            while scan < lines.len() {
                if is_repeat_open(&lines[scan]) {
                    nest += 1;
                } else if is_repeat_close(&lines[scan]) {
                    nest -= 1;
                    if nest == 0 {
                        end_index = Some(scan);
                        break;
                    }
                }
                scan += 1;
            }
            let Some(body_end) = end_index else {
                return Err(AsmError::Syntax(format!("unterminated {head}")));
            };
            let body = &lines[body_start..body_end];
            match head.as_str() {
                ".irp" => {
                    let (param, rest) = parse_param_and_rest(tail, ".irp")?;
                    let values = split_irp_values(rest);
                    for value in &values {
                        let substituted: Vec<String> = body.iter().map(|body_line| substitute_param(body_line, param, value)).collect();
                        expand_list(&substituted, depth + 1, out)?;
                    }
                }
                ".irpc" => {
                    let (param, rest) = parse_param_and_rest(tail, ".irpc")?;
                    let values = parse_irpc_chars(rest);
                    for value in &values {
                        let substituted: Vec<String> = body.iter().map(|body_line| substitute_param(body_line, param, value)).collect();
                        expand_list(&substituted, depth + 1, out)?;
                    }
                }
                ".rept" => {
                    let Some(count) = parse_int(tail).filter(|&n| n >= 0 && n as usize <= EXPANDED_LINES_MAX) else {
                        return Err(AsmError::Syntax(format!("invalid .rept count {tail}")));
                    };
                    for _ in 0..count as usize {
                        expand_list(body, depth + 1, out)?;
                    }
                }
                _ => unreachable!(),
            }
            i = body_end + 1;
            continue;
        }
        if out.len() >= EXPANDED_LINES_MAX {
            return Err(AsmError::Unsupported("expanded assembly too large".to_string()));
        }
        out.push(line.clone());
        i += 1;
    }
    Ok(())
}

pub fn expand(text: &str, hash_comments: bool) -> Result<Vec<String>, AsmError> {
    let lines = split_statements(text, hash_comments);
    let mut out = Vec::with_capacity(lines.len());
    expand_list(&lines, 0, &mut out)?;
    Ok(out)
}

#[derive(Clone, Default)]
pub struct SymbolAttrs {
    pub global: bool,
    pub weak: bool,
    pub hidden: bool,
    pub protected: bool,
}

#[derive(Default)]
pub struct GlobalDirectives {
    pub attrs: BTreeMap<String, SymbolAttrs>,
}

pub enum DirectiveEffect {
    None,
    SyntaxAtt(bool),
    EmitBytes(Vec<u8>),
    Align(usize),
}

fn is_text_section(spec: &str) -> bool {
    let first = spec.split(',').next().unwrap_or("").trim().trim_matches('"');
    if first == ".text" || first.starts_with(".text.") || first == ".note.GNU-stack" {
        return true;
    }
    let parts: Vec<&str> = spec.split(',').map(|p| p.trim().trim_matches('"')).collect();
    parts.len() >= 2 && parts[0] == "__TEXT" && (parts[1] == "__text" || parts[1].starts_with("__text"))
}

pub fn parse_global_directive(
    state: &mut GlobalDirectives,
    line: &str,
    aarch64: bool,
    macho: bool,
) -> Result<Option<DirectiveEffect>, AsmError> {
    let Some((head, tail)) = directive_head(line) else {
        return Ok(None);
    };
    match head.as_str() {
        ".globl" | ".global" => {
            for sym in tail.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                state.attrs.entry(sym.to_string()).or_default().global = true;
            }
            Ok(Some(DirectiveEffect::None))
        }
        ".weak" | ".weak_definition" | ".weak_reference" => {
            for sym in tail.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                state.attrs.entry(sym.to_string()).or_default().weak = true;
            }
            Ok(Some(DirectiveEffect::None))
        }
        ".local" => Ok(Some(DirectiveEffect::None)),
        ".hidden" | ".private_extern" => {
            for sym in tail.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                state.attrs.entry(sym.to_string()).or_default().hidden = true;
            }
            Ok(Some(DirectiveEffect::None))
        }
        ".protected" => {
            for sym in tail.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                state.attrs.entry(sym.to_string()).or_default().protected = true;
            }
            Ok(Some(DirectiveEffect::None))
        }
        ".type"
        | ".size"
        | ".arch"
        | ".arch_extension"
        | ".subsections_via_symbols"
        | ".ident"
        | ".file"
        | ".loc"
        | ".altmacro"
        | ".noaltmacro" => Ok(Some(DirectiveEffect::None)),
        _ if head.starts_with(".cfi_") => Ok(Some(DirectiveEffect::None)),
        ".text" => Ok(Some(DirectiveEffect::None)),
        ".section" | ".pushsection" | ".popsection" => {
            if head == ".popsection" || is_text_section(tail) {
                Ok(Some(DirectiveEffect::None))
            } else {
                Err(AsmError::Unsupported(format!("directive {line}")))
            }
        }
        ".intel_syntax" => Ok(Some(DirectiveEffect::SyntaxAtt(false))),
        ".att_syntax" => Ok(Some(DirectiveEffect::SyntaxAtt(true))),
        ".p2align" | ".align" | ".balign" => {
            let first = tail.split(',').next().unwrap_or("").trim();
            let Some(raw) = parse_int(first).filter(|&v| v >= 0) else {
                return Err(AsmError::Syntax(format!("alignment directive {line}")));
            };
            let power = head == ".p2align" || (head == ".align" && (aarch64 || macho));
            let bytes = if power {
                if raw > 12 {
                    return Err(AsmError::Unsupported(format!("alignment {line}")));
                }
                1usize << (raw as u32)
            } else {
                let b = raw as usize;
                if b == 0 || !b.is_power_of_two() || b > ALIGN_BYTES_MAX {
                    return Err(AsmError::Unsupported(format!("alignment {line}")));
                }
                b
            };
            if bytes > ALIGN_BYTES_MAX {
                return Err(AsmError::Unsupported(format!("alignment {line}")));
            }
            Ok(Some(DirectiveEffect::Align(bytes)))
        }
        ".byte" | ".2byte" | ".short" | ".hword" | ".4byte" | ".word" | ".long" | ".8byte" | ".quad" => {
            let width = match head.as_str() {
                ".byte" => 1usize,
                ".2byte" | ".short" | ".hword" => 2,
                ".4byte" | ".word" | ".long" => 4,
                _ => 8,
            };
            let mut bytes = Vec::new();
            for item in tail.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                let Some(val) = parse_int(item) else {
                    return Err(AsmError::Unsupported(format!("directive {line}")));
                };
                bytes.extend_from_slice(&val.to_le_bytes()[..width]);
            }
            Ok(Some(DirectiveEffect::EmitBytes(bytes)))
        }
        ".zero" | ".space" | ".skip" => {
            let mut parts = tail.split(',').map(str::trim);
            let Some(count) = parts.next().and_then(parse_int).filter(|&n| n >= 0 && n as usize <= CODE_BYTES_MAX) else {
                return Err(AsmError::Unsupported(format!("directive {line}")));
            };
            let fill = match parts.next() {
                Some(v) if !v.is_empty() => parse_int(v).ok_or_else(|| AsmError::Unsupported(format!("directive {line}")))? as u8,
                _ => 0u8,
            };
            Ok(Some(DirectiveEffect::EmitBytes(vec![fill; count as usize])))
        }
        _ => Err(AsmError::Unsupported(format!("directive {line}"))),
    }
}

pub fn build_global_symbols(labels: &[(String, usize)], state: &GlobalDirectives, code_len: usize) -> Vec<GlobalSymbol> {
    let mut defined: Vec<(String, usize)> = Vec::new();
    for (name, offset) in labels {
        if name.chars().all(|c| c.is_ascii_digit()) {
            continue;
        }
        let attrs = state.attrs.get(name);
        let exported = attrs.is_some_and(|a| a.global || a.weak);
        if !exported && (name.starts_with(".L") || name.starts_with('L')) {
            continue;
        }
        defined.push((name.clone(), *offset));
    }
    let mut symbols = Vec::with_capacity(defined.len());
    for (index, (name, offset)) in defined.iter().enumerate() {
        let next_offset = defined
            .iter()
            .skip(index + 1)
            .map(|(_, off)| *off)
            .find(|&off| off > *offset)
            .unwrap_or(code_len);
        let attrs = state.attrs.get(name);
        symbols.push(GlobalSymbol {
            name: name.clone(),
            offset: *offset,
            size: next_offset.saturating_sub(*offset),
            global: attrs.is_some_and(|a| a.global),
            weak: attrs.is_some_and(|a| a.weak),
            hidden: attrs.is_some_and(|a| a.hidden),
            protected: attrs.is_some_and(|a| a.protected),
        });
    }
    symbols
}
