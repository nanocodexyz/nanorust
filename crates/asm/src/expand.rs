use crate::section::SectionChange;
use crate::{AsmError, CODE_BYTES_MAX, GlobalSymbol};
use std::collections::{BTreeMap, BTreeSet};

pub const REPEAT_NEST_DEPTH_MAX: usize = 64;
pub const EXPANDED_LINES_MAX: usize = 32768;
pub const ALIGN_BYTES_MAX: usize = 4096;
const EXPR_DEPTH_MAX: usize = 64;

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

fn is_macro_open(line: &str) -> bool {
    matches!(directive_head(line).as_ref().map(|(head, _)| head.as_str()), Some(".macro"))
}

fn is_macro_close(line: &str) -> bool {
    matches!(
        directive_head(line).as_ref().map(|(head, _)| head.as_str()),
        Some(".endm" | ".endmacro")
    )
}

fn is_cond_open_head(head: &str) -> bool {
    matches!(
        head,
        ".if" | ".ifeq" | ".ifne" | ".iflt" | ".ifle" | ".ifgt" | ".ifge" | ".ifc" | ".ifnc" | ".ifdef" | ".ifndef" | ".ifb" | ".ifnb"
    )
}

fn is_cond_elseif_head(head: &str) -> bool {
    matches!(
        head,
        ".elseif" | ".elseifc" | ".elseifnc" | ".elseifdef" | ".elseifndef" | ".elseifb" | ".elseifnb"
    )
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}

fn is_symbol_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '$'
}

fn is_symbol_name(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if first.is_ascii_digit() || !is_symbol_char(first) {
        return false;
    }
    chars.all(is_symbol_char)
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
        return u64::from_str_radix(hex, 16).ok().map(|v| v as i64);
    }
    if let Some(neg) = text.strip_prefix('-') {
        return parse_int(neg).map(i64::wrapping_neg);
    }
    if let Some(pos) = text.strip_prefix('+') {
        return parse_int(pos);
    }
    if let Some(bin) = text.strip_prefix("0b").or_else(|| text.strip_prefix("0B")) {
        return u64::from_str_radix(bin, 2).ok().map(|v| v as i64);
    }
    if text.len() > 1 && text.starts_with('0') && text.bytes().all(|b| (b'0'..=b'7').contains(&b)) {
        return u64::from_str_radix(&text[1..], 8).ok().map(|v| v as i64);
    }
    text.parse::<i64>().ok().or_else(|| text.parse::<u64>().ok().map(|v| v as i64))
}

struct ExprParser<'a> {
    src: &'a [u8],
    pos: usize,
    consts: &'a BTreeMap<String, i64>,
    depth: usize,
}

impl<'a> ExprParser<'a> {
    fn new(text: &'a str, consts: &'a BTreeMap<String, i64>) -> Self {
        Self {
            src: text.as_bytes(),
            pos: 0,
            consts,
            depth: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn eat(&mut self, token: &[u8]) -> bool {
        self.skip_ws();
        if self.src[self.pos..].starts_with(token) {
            self.pos += token.len();
            true
        } else {
            false
        }
    }

    fn eat_single(&mut self, ch: u8, not_next: u8) -> bool {
        self.skip_ws();
        if self.pos < self.src.len() && self.src[self.pos] == ch && self.src.get(self.pos + 1).copied() != Some(not_next) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn parse(&mut self) -> Result<i64, AsmError> {
        let val = self.parse_log_or()?;
        self.skip_ws();
        if self.pos != self.src.len() {
            let rest = std::str::from_utf8(&self.src[self.pos..]).unwrap_or("");
            return Err(AsmError::Syntax(format!("unexpected token in expression: {rest}")));
        }
        Ok(val)
    }

    fn parse_log_or(&mut self) -> Result<i64, AsmError> {
        let mut lhs = self.parse_log_and()?;
        while self.eat(b"||") {
            let rhs = self.parse_log_and()?;
            lhs = i64::from(lhs != 0 || rhs != 0);
        }
        Ok(lhs)
    }

    fn parse_log_and(&mut self) -> Result<i64, AsmError> {
        let mut lhs = self.parse_bit_or()?;
        while self.eat(b"&&") {
            let rhs = self.parse_bit_or()?;
            lhs = i64::from(lhs != 0 && rhs != 0);
        }
        Ok(lhs)
    }

    fn parse_bit_or(&mut self) -> Result<i64, AsmError> {
        let mut lhs = self.parse_bit_xor()?;
        while self.eat_single(b'|', b'|') {
            let rhs = self.parse_bit_xor()?;
            lhs |= rhs;
        }
        Ok(lhs)
    }

    fn parse_bit_xor(&mut self) -> Result<i64, AsmError> {
        let mut lhs = self.parse_bit_and()?;
        while self.eat(b"^") {
            let rhs = self.parse_bit_and()?;
            lhs ^= rhs;
        }
        Ok(lhs)
    }

    fn parse_bit_and(&mut self) -> Result<i64, AsmError> {
        let mut lhs = self.parse_equality()?;
        while self.eat_single(b'&', b'&') {
            let rhs = self.parse_equality()?;
            lhs &= rhs;
        }
        Ok(lhs)
    }

    fn parse_equality(&mut self) -> Result<i64, AsmError> {
        let mut lhs = self.parse_relational()?;
        loop {
            if self.eat(b"==") {
                let rhs = self.parse_relational()?;
                lhs = i64::from(lhs == rhs);
            } else if self.eat(b"!=") || self.eat(b"<>") {
                let rhs = self.parse_relational()?;
                lhs = i64::from(lhs != rhs);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_relational(&mut self) -> Result<i64, AsmError> {
        let mut lhs = self.parse_shift()?;
        loop {
            if self.eat(b"<=") {
                let rhs = self.parse_shift()?;
                lhs = i64::from(lhs <= rhs);
            } else if self.eat(b">=") {
                let rhs = self.parse_shift()?;
                lhs = i64::from(lhs >= rhs);
            } else if self.eat_single(b'<', b'<') {
                let rhs = self.parse_shift()?;
                lhs = i64::from(lhs < rhs);
            } else if self.eat_single(b'>', b'>') {
                let rhs = self.parse_shift()?;
                lhs = i64::from(lhs > rhs);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<i64, AsmError> {
        let mut lhs = self.parse_additive()?;
        loop {
            if self.eat(b"<<") {
                let rhs = self.parse_additive()?;
                lhs = if !(0..64).contains(&rhs) { 0 } else { lhs.wrapping_shl(rhs as u32) };
            } else if self.eat(b">>") {
                let rhs = self.parse_additive()?;
                lhs = if rhs < 0 {
                    0
                } else if rhs >= 64 {
                    if lhs < 0 { -1 } else { 0 }
                } else {
                    lhs.wrapping_shr(rhs as u32)
                };
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_additive(&mut self) -> Result<i64, AsmError> {
        let mut lhs = self.parse_multiplicative()?;
        loop {
            if self.eat(b"+") {
                let rhs = self.parse_multiplicative()?;
                lhs = lhs.wrapping_add(rhs);
            } else if self.eat(b"-") {
                let rhs = self.parse_multiplicative()?;
                lhs = lhs.wrapping_sub(rhs);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_multiplicative(&mut self) -> Result<i64, AsmError> {
        let mut lhs = self.parse_unary()?;
        loop {
            if self.eat(b"*") {
                let rhs = self.parse_unary()?;
                lhs = lhs.wrapping_mul(rhs);
            } else if self.eat(b"/") {
                let rhs = self.parse_unary()?;
                if rhs == 0 {
                    return Err(AsmError::Syntax("division by zero in expression".to_string()));
                }
                lhs = lhs.wrapping_div(rhs);
            } else if self.eat(b"%") {
                let rhs = self.parse_unary()?;
                if rhs == 0 {
                    return Err(AsmError::Syntax("modulo by zero in expression".to_string()));
                }
                lhs = lhs.wrapping_rem(rhs);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<i64, AsmError> {
        if self.depth >= EXPR_DEPTH_MAX {
            return Err(AsmError::Unsupported("expression too deeply nested".to_string()));
        }
        self.depth += 1;
        let res = if self.eat(b"+") {
            self.parse_unary()
        } else if self.eat(b"-") {
            self.parse_unary().map(i64::wrapping_neg)
        } else if self.eat(b"~") {
            self.parse_unary().map(|v| !v)
        } else if self.eat_single(b'!', b'=') {
            self.parse_unary().map(|v| i64::from(v == 0))
        } else {
            self.parse_primary()
        };
        self.depth -= 1;
        res
    }

    fn parse_primary(&mut self) -> Result<i64, AsmError> {
        self.skip_ws();
        if self.pos >= self.src.len() {
            return Err(AsmError::Syntax("expected expression".to_string()));
        }
        if self.src[self.pos] == b'(' {
            self.pos += 1;
            let val = self.parse_log_or()?;
            if !self.eat(b")") {
                return Err(AsmError::Syntax("unclosed parenthesis in expression".to_string()));
            }
            return Ok(val);
        }
        if self.src[self.pos] == b'\'' {
            self.pos += 1;
            if self.pos >= self.src.len() {
                return Err(AsmError::Syntax("unterminated character literal".to_string()));
            }
            let ch = if self.src[self.pos] == b'\\' && self.pos + 1 < self.src.len() {
                self.pos += 1;
                let esc = self.src[self.pos];
                self.pos += 1;
                match esc {
                    b'n' => b'\n',
                    b'r' => b'\r',
                    b't' => b'\t',
                    b'0' => 0,
                    other => other,
                }
            } else {
                let b = self.src[self.pos];
                self.pos += 1;
                b
            };
            if self.pos < self.src.len() && self.src[self.pos] == b'\'' {
                self.pos += 1;
            }
            return Ok(i64::from(ch));
        }
        if self.src[self.pos].is_ascii_digit() {
            let start = self.pos;
            while self.pos < self.src.len() && (self.src[self.pos].is_ascii_alphanumeric() || self.src[self.pos] == b'_') {
                self.pos += 1;
            }
            let token = std::str::from_utf8(&self.src[start..self.pos]).unwrap_or("");
            return parse_int(token).ok_or_else(|| AsmError::Syntax(format!("invalid integer literal {token}")));
        }
        if is_ident_char(self.src[self.pos]) || self.src[self.pos] == b'.' {
            let start = self.pos;
            while self.pos < self.src.len() && (is_ident_char(self.src[self.pos]) || self.src[self.pos] == b'.') {
                self.pos += 1;
            }
            let ident = std::str::from_utf8(&self.src[start..self.pos]).unwrap_or("");
            return self
                .consts
                .get(ident)
                .copied()
                .ok_or_else(|| AsmError::Unsupported(format!("unknown symbol {ident} in expression")));
        }
        let ch = self.src[self.pos] as char;
        Err(AsmError::Syntax(format!("unexpected character '{ch}' in expression")))
    }
}

fn eval_expr(text: &str, consts: &BTreeMap<String, i64>) -> Result<i64, AsmError> {
    let mut parser = ExprParser::new(text, consts);
    parser.parse()
}

fn split_ifc_pair(tail: &str) -> Result<(&str, &str), AsmError> {
    let bytes = tail.as_bytes();
    let mut in_quote = false;
    let mut i = 0usize;
    while i < bytes.len() {
        if in_quote {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_quote = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_quote = true;
            i += 1;
            continue;
        }
        if bytes[i] == b',' {
            return Ok((tail[..i].trim(), tail[i + 1..].trim()));
        }
        i += 1;
    }
    Err(AsmError::Syntax(format!("expected comma in .ifc/.ifnc: {tail}")))
}

fn eval_condition(head: &str, tail: &str, state: &ExpandState) -> Result<bool, AsmError> {
    match head {
        ".if" | ".ifne" | ".elseif" => Ok(eval_expr(tail, &state.consts)? != 0),
        ".ifeq" => Ok(eval_expr(tail, &state.consts)? == 0),
        ".iflt" => Ok(eval_expr(tail, &state.consts)? < 0),
        ".ifle" => Ok(eval_expr(tail, &state.consts)? <= 0),
        ".ifgt" => Ok(eval_expr(tail, &state.consts)? > 0),
        ".ifge" => Ok(eval_expr(tail, &state.consts)? >= 0),
        ".ifc" | ".elseifc" => {
            let (lhs, rhs) = split_ifc_pair(tail)?;
            Ok(lhs == rhs)
        }
        ".ifnc" | ".elseifnc" => {
            let (lhs, rhs) = split_ifc_pair(tail)?;
            Ok(lhs != rhs)
        }
        ".ifdef" | ".elseifdef" => {
            let sym = tail.trim();
            Ok(state.consts.contains_key(sym) || state.defined.contains(sym))
        }
        ".ifndef" | ".elseifndef" => {
            let sym = tail.trim();
            Ok(!state.consts.contains_key(sym) && !state.defined.contains(sym))
        }
        ".ifb" | ".elseifb" => Ok(tail.trim().is_empty()),
        ".ifnb" | ".elseifnb" => Ok(!tail.trim().is_empty()),
        _ => Err(AsmError::Unsupported(format!("directive {head} {tail}"))),
    }
}

#[derive(Clone)]
struct MacroParam {
    name: String,
    default: Option<String>,
    required: bool,
    vararg: bool,
}

#[derive(Clone)]
struct MacroDef {
    params: Vec<MacroParam>,
    body: Vec<String>,
}

#[derive(Default)]
struct ExpandState {
    macros: BTreeMap<String, MacroDef>,
    consts: BTreeMap<String, i64>,
    defined: BTreeSet<String>,
    invocation_counter: u64,
}

fn parse_macro_header(tail: &str) -> Result<(String, Vec<MacroParam>), AsmError> {
    let tail = tail.trim();
    if tail.is_empty() {
        return Err(AsmError::Syntax(".macro missing name".to_string()));
    }
    let bytes = tail.as_bytes();
    let mut name_end = 0usize;
    while name_end < bytes.len() && !bytes[name_end].is_ascii_whitespace() && bytes[name_end] != b',' {
        name_end += 1;
    }
    let name = tail[..name_end].to_ascii_lowercase();
    let mut rest = tail[name_end..].trim_start();
    if let Some(after) = rest.strip_prefix(',') {
        rest = after.trim_start();
    }
    let mut params = Vec::new();
    let mut i = 0usize;
    let rbytes = rest.as_bytes();
    while i < rbytes.len() {
        while i < rbytes.len() && (rbytes[i].is_ascii_whitespace() || rbytes[i] == b',') {
            i += 1;
        }
        if i >= rbytes.len() {
            break;
        }
        let start = i;
        while i < rbytes.len() && is_ident_char(rbytes[i]) {
            i += 1;
        }
        if i == start {
            return Err(AsmError::Syntax(format!("invalid .macro parameter list: {tail}")));
        }
        let pname = rest[start..i].to_string();
        let mut required = false;
        let mut vararg = false;
        let mut default = None;
        while i < rbytes.len() && rbytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i < rbytes.len() && rbytes[i] == b':' {
            i += 1;
            let qstart = i;
            while i < rbytes.len() && is_ident_char(rbytes[i]) {
                i += 1;
            }
            let qual = rest[qstart..i].to_ascii_lowercase();
            match qual.as_str() {
                "req" => required = true,
                "vararg" => vararg = true,
                _ => return Err(AsmError::Unsupported(format!("macro parameter qualifier :{qual}"))),
            }
            while i < rbytes.len() && rbytes[i].is_ascii_whitespace() {
                i += 1;
            }
        }
        if i < rbytes.len() && rbytes[i] == b'=' {
            i += 1;
            while i < rbytes.len() && rbytes[i].is_ascii_whitespace() {
                i += 1;
            }
            let vstart = i;
            let mut in_quote = false;
            let mut depth = 0usize;
            while i < rbytes.len() {
                if in_quote {
                    if rbytes[i] == b'\\' && i + 1 < rbytes.len() {
                        i += 2;
                        continue;
                    }
                    if rbytes[i] == b'"' {
                        in_quote = false;
                    }
                    i += 1;
                    continue;
                }
                match rbytes[i] {
                    b'"' => in_quote = true,
                    b'(' | b'[' | b'{' | b'<' => depth += 1,
                    b')' | b']' | b'}' | b'>' => depth = depth.saturating_sub(1),
                    b',' if depth == 0 => break,
                    b if b.is_ascii_whitespace() && depth == 0 => break,
                    _ => {}
                }
                i += 1;
            }
            let raw_val = rest[vstart..i].trim();
            default = Some(unquote_macro_arg(raw_val));
        }
        params.push(MacroParam {
            name: pname,
            default,
            required,
            vararg,
        });
    }
    Ok((name, params))
}

fn unquote_macro_arg(arg: &str) -> String {
    let trimmed = arg.trim();
    if let Some(inner) = trimmed.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        return inner.to_string();
    }
    trimmed.to_string()
}

fn has_top_level_comma(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut in_quote = false;
    let mut in_single = false;
    let mut depth = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if in_quote {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_quote = false;
            }
            i += 1;
            continue;
        }
        if in_single {
            if bytes[i] == b'\'' {
                in_single = false;
            }
            i += 1;
            continue;
        }
        match bytes[i] {
            b'"' => in_quote = true,
            b'\'' => in_single = true,
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b')' | b']' | b'}' | b'>' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => return true,
            _ => {}
        }
        i += 1;
    }
    false
}

fn split_macro_args(tail: &str, params: &[MacroParam]) -> Vec<String> {
    let trimmed = tail.trim();
    if trimmed.is_empty() {
        return Vec::new();
    }
    let has_vararg = params.last().is_some_and(|p| p.vararg);
    let comma_mode = has_top_level_comma(trimmed);
    if !comma_mode && params.len() == 1 {
        return vec![unquote_macro_arg(trimmed)];
    }
    let bytes = trimmed.as_bytes();
    let mut args = Vec::new();
    let mut i = 0usize;
    let mut start = 0usize;
    let mut in_quote = false;
    let mut in_single = false;
    let mut depth = 0usize;
    let max_regular = if has_vararg { params.len() - 1 } else { usize::MAX };
    while i < bytes.len() {
        if args.len() == max_regular {
            let rest = trimmed[start..].trim();
            args.push(rest.to_string());
            return args;
        }
        if in_quote {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_quote = false;
            }
            i += 1;
            continue;
        }
        if in_single {
            if bytes[i] == b'\'' {
                in_single = false;
            }
            i += 1;
            continue;
        }
        match bytes[i] {
            b'"' => in_quote = true,
            b'\'' => in_single = true,
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b')' | b']' | b'}' | b'>' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
                args.push(unquote_macro_arg(&trimmed[start..i]));
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                start = i;
                continue;
            }
            b if !comma_mode && b.is_ascii_whitespace() && depth == 0 => {
                if i > start {
                    args.push(unquote_macro_arg(&trimmed[start..i]));
                }
                while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if comma_mode || start < bytes.len() {
        args.push(unquote_macro_arg(&trimmed[start..]));
    }
    args
}

fn bind_macro_args(def: &MacroDef, tail: &str, name: &str) -> Result<BTreeMap<String, String>, AsmError> {
    let raw_args = split_macro_args(tail, &def.params);
    let mut bound: Vec<Option<String>> = vec![None; def.params.len()];
    let mut positional = 0usize;
    for arg in raw_args {
        let mut matched_named = false;
        if let Some((lhs, rhs)) = arg.split_once('=') {
            let key = lhs.trim();
            if !key.is_empty() && key.bytes().all(is_ident_char) {
                if let Some(idx) = def.params.iter().position(|p| p.name == key) {
                    bound[idx] = Some(unquote_macro_arg(rhs));
                    matched_named = true;
                }
            }
        }
        if !matched_named {
            while positional < def.params.len() && bound[positional].is_some() {
                positional += 1;
            }
            if positional >= def.params.len() {
                return Err(AsmError::Syntax(format!("too many arguments to macro {name}")));
            }
            bound[positional] = Some(arg);
            positional += 1;
        }
    }
    let mut map = BTreeMap::new();
    for (param, slot) in def.params.iter().zip(bound) {
        let value = match slot {
            Some(v) => v,
            None => {
                if param.required {
                    return Err(AsmError::Syntax(format!(
                        "missing required argument {} for macro {name}",
                        param.name
                    )));
                }
                param.default.clone().unwrap_or_default()
            }
        };
        map.insert(param.name.clone(), value);
    }
    Ok(map)
}

fn substitute_map(line: &str, bindings: &BTreeMap<String, String>, counter: Option<u64>) -> String {
    if !line.contains('\\') {
        return line.to_string();
    }
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'@' {
                if let Some(n) = counter {
                    out.push_str(&n.to_string());
                    i += 2;
                    continue;
                }
            }
            if bytes[i..].starts_with(b"\\()") && counter.is_some() {
                i += 3;
                continue;
            }
            if is_ident_char(bytes[i + 1]) {
                let start = i + 1;
                let mut end = start;
                while end < bytes.len() && is_ident_char(bytes[end]) {
                    end += 1;
                }
                if let Some(value) = bindings.get(&line[start..end]) {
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
        }
        let ch = line[i..].chars().next().expect("utf8");
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn substitute_param(line: &str, param: &str, value: &str) -> String {
    let mut map = BTreeMap::new();
    map.insert(param.to_string(), value.to_string());
    substitute_map(line, &map, None)
}

fn split_leading_labels(line: &str) -> (Vec<&str>, &str) {
    let mut labels = Vec::new();
    let mut rest = line.trim();
    while let Some((label, after)) = rest.split_once(':') {
        let label = label.trim();
        if label.is_empty() || !label.chars().all(is_symbol_char) {
            break;
        }
        labels.push(label);
        rest = after.trim();
    }
    (labels, rest)
}

fn expand_list(lines: &[String], state: &mut ExpandState, depth: usize, in_macro: bool, out: &mut Vec<String>) -> Result<bool, AsmError> {
    if depth > REPEAT_NEST_DEPTH_MAX {
        return Err(AsmError::Unsupported("nested assembly directives too deep".to_string()));
    }
    let mut i = 0usize;
    while i < lines.len() {
        let line = &lines[i];
        if is_repeat_close(line) {
            return Err(AsmError::Syntax("unmatched .endr".to_string()));
        }
        if is_macro_close(line) {
            return Err(AsmError::Syntax("unmatched .endm".to_string()));
        }
        if let Some((head, tail)) = directive_head(line) {
            if head == ".else" || is_cond_elseif_head(&head) || head == ".endif" {
                return Err(AsmError::Syntax(format!("unmatched {head}")));
            }
            if head == ".exitm" {
                if !in_macro {
                    return Err(AsmError::Syntax(".exitm outside .macro".to_string()));
                }
                return Ok(true);
            }
            if head == ".macro" {
                let (name, params) = parse_macro_header(tail)?;
                let mut nest = 1usize;
                let body_start = i + 1;
                let mut end_index = None;
                let mut scan = body_start;
                while scan < lines.len() {
                    if is_macro_open(&lines[scan]) {
                        nest += 1;
                    } else if is_macro_close(&lines[scan]) {
                        nest -= 1;
                        if nest == 0 {
                            end_index = Some(scan);
                            break;
                        }
                    }
                    scan += 1;
                }
                let Some(body_end) = end_index else {
                    return Err(AsmError::Syntax(format!("unterminated .macro {name}")));
                };
                state.macros.insert(
                    name,
                    MacroDef {
                        params,
                        body: lines[body_start..body_end].to_vec(),
                    },
                );
                i = body_end + 1;
                continue;
            }
            if head == ".purgem" {
                for name in tail.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    state.macros.remove(&name.to_ascii_lowercase());
                }
                i += 1;
                continue;
            }
            if matches!(head.as_str(), ".set" | ".equ" | ".equiv") {
                if let Some((lhs, rhs)) = tail.split_once(',') {
                    let sym = lhs.trim();
                    if is_symbol_name(sym) {
                        if let Ok(val) = eval_expr(rhs.trim(), &state.consts) {
                            state.consts.insert(sym.to_string(), val);
                            state.defined.insert(sym.to_string());
                            i += 1;
                            continue;
                        }
                    }
                }
            }
            if is_cond_open_head(&head) {
                let mut branches: Vec<(Option<(String, String)>, usize, usize)> = Vec::new();
                let mut cur_cond: Option<(String, String)> = Some((head.clone(), tail.to_string()));
                let mut cur_start = i + 1;
                let mut nest = 1usize;
                let mut scan = i + 1;
                let mut end_index = None;
                let mut saw_else = false;
                while scan < lines.len() {
                    if let Some((sh, st)) = directive_head(&lines[scan]) {
                        if is_cond_open_head(&sh) {
                            nest += 1;
                        } else if sh == ".endif" {
                            nest -= 1;
                            if nest == 0 {
                                branches.push((cur_cond.take(), cur_start, scan));
                                end_index = Some(scan);
                                break;
                            }
                        } else if nest == 1 && (sh == ".else" || is_cond_elseif_head(&sh)) {
                            if saw_else {
                                return Err(AsmError::Syntax(format!("unexpected {sh} after .else")));
                            }
                            branches.push((cur_cond.take(), cur_start, scan));
                            if sh == ".else" {
                                saw_else = true;
                                cur_cond = None;
                            } else {
                                cur_cond = Some((sh, st.to_string()));
                            }
                            cur_start = scan + 1;
                        }
                    }
                    scan += 1;
                }
                let Some(cond_end) = end_index else {
                    return Err(AsmError::Syntax(format!("unterminated {head}")));
                };
                for (cond, start, end) in branches {
                    let take = match cond {
                        Some((ch, ct)) => eval_condition(&ch, &ct, state)?,
                        None => true,
                    };
                    if take {
                        let exited = expand_list(&lines[start..end], state, depth + 1, in_macro, out)?;
                        if exited {
                            return Ok(true);
                        }
                        break;
                    }
                }
                i = cond_end + 1;
                continue;
            }
            if matches!(head.as_str(), ".irp" | ".irpc" | ".rept") {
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
                            if expand_list(&substituted, state, depth + 1, in_macro, out)? {
                                return Ok(true);
                            }
                        }
                    }
                    ".irpc" => {
                        let (param, rest) = parse_param_and_rest(tail, ".irpc")?;
                        let values = parse_irpc_chars(rest);
                        for value in &values {
                            let substituted: Vec<String> = body.iter().map(|body_line| substitute_param(body_line, param, value)).collect();
                            if expand_list(&substituted, state, depth + 1, in_macro, out)? {
                                return Ok(true);
                            }
                        }
                    }
                    ".rept" => {
                        let count = eval_expr(tail, &state.consts)?;
                        if count < 0 || count as usize > EXPANDED_LINES_MAX {
                            return Err(AsmError::Syntax(format!("invalid .rept count {tail}")));
                        }
                        for _ in 0..count as usize {
                            if expand_list(body, state, depth + 1, in_macro, out)? {
                                return Ok(true);
                            }
                        }
                    }
                    _ => unreachable!(),
                }
                i = body_end + 1;
                continue;
            }
        }
        let (labels, rest) = split_leading_labels(line);
        for label in &labels {
            if !label.chars().all(|c| c.is_ascii_digit()) {
                state.defined.insert((*label).to_string());
            }
        }
        if !rest.is_empty() && !rest.starts_with('.') {
            let (first, tail) = match rest.split_once(|c: char| c.is_ascii_whitespace()) {
                Some((head, tail)) => (head, tail.trim()),
                None => (rest, ""),
            };
            let lookup = first.to_ascii_lowercase();
            if let Some(def) = state.macros.get(&lookup).cloned() {
                for label in &labels {
                    if out.len() >= EXPANDED_LINES_MAX {
                        return Err(AsmError::Unsupported("expanded assembly too large".to_string()));
                    }
                    out.push(format!("{label}:"));
                }
                let bindings = bind_macro_args(&def, tail, first)?;
                let counter = state.invocation_counter;
                state.invocation_counter += 1;
                let substituted: Vec<String> = def
                    .body
                    .iter()
                    .map(|body_line| substitute_map(body_line, &bindings, Some(counter)))
                    .collect();
                let _ = expand_list(&substituted, state, depth + 1, true, out)?;
                i += 1;
                continue;
            }
        }
        if out.len() >= EXPANDED_LINES_MAX {
            return Err(AsmError::Unsupported("expanded assembly too large".to_string()));
        }
        out.push(line.clone());
        i += 1;
    }
    Ok(false)
}

pub fn expand(text: &str, hash_comments: bool) -> Result<Vec<String>, AsmError> {
    let lines = split_statements(text, hash_comments);
    let mut state = ExpandState::default();
    let mut out = Vec::with_capacity(lines.len());
    let _ = expand_list(&lines, &mut state, 0, false, &mut out)?;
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
    EmitData(Vec<u8>, Vec<crate::DataReloc>),
    Align {
        bytes: usize,
        fill: Option<u8>,
        max: Option<usize>,
    },
    Section(SectionChange),
}

fn parse_symbol_ref(item: &str) -> Option<(String, i64)> {
    let split = item.find(['+', '-']).unwrap_or(item.len());
    let (name, offset) = item.split_at(split);
    let name = name.trim();
    let valid = name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '$');
    if name.is_empty() || name == "." || name.starts_with(|c: char| c.is_ascii_digit()) || !valid {
        return None;
    }
    let addend = if offset.is_empty() {
        0
    } else if let Some(positive) = offset.strip_prefix('+') {
        parse_int(positive).filter(|&value| value >= 0)?
    } else {
        parse_int(offset)?
    };
    Some((name.to_string(), addend))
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
        ".text" => Ok(Some(DirectiveEffect::Section(SectionChange::Set(None)))),
        ".data" | ".bss" | ".rodata" | ".const" | ".const_data" => Ok(Some(DirectiveEffect::Section(SectionChange::Set(Some(
            crate::section::parse_named(&head, tail, macho)?,
        ))))),
        ".popsection" => Ok(Some(DirectiveEffect::Section(SectionChange::Pop))),
        ".section" | ".pushsection" => {
            let spec = if is_text_section(tail) {
                None
            } else {
                Some(crate::section::parse_section(tail, macho)?)
            };
            if head == ".section" {
                Ok(Some(DirectiveEffect::Section(SectionChange::Set(spec))))
            } else {
                Ok(Some(DirectiveEffect::Section(SectionChange::Push(spec))))
            }
        }
        ".intel_syntax" => Ok(Some(DirectiveEffect::SyntaxAtt(false))),
        ".att_syntax" => Ok(Some(DirectiveEffect::SyntaxAtt(true))),
        ".p2align" | ".align" | ".balign" => {
            let mut args = tail.split(',').map(str::trim);
            let first = args.next().unwrap_or("");
            let fill = match args.next() {
                Some(v) if !v.is_empty() => Some(parse_int(v).ok_or_else(|| AsmError::Unsupported(format!("alignment {line}")))? as u8),
                _ => None,
            };
            let max = match args.next() {
                Some(v) if !v.is_empty() => Some(
                    parse_int(v)
                        .filter(|&n| n >= 0)
                        .ok_or_else(|| AsmError::Unsupported(format!("alignment {line}")))? as usize,
                ),
                _ => None,
            };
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
            Ok(Some(DirectiveEffect::Align { bytes, fill, max }))
        }
        ".byte" | ".2byte" | ".short" | ".hword" | ".4byte" | ".word" | ".long" | ".8byte" | ".quad" => {
            let width = match head.as_str() {
                ".byte" => 1usize,
                ".2byte" | ".short" | ".hword" => 2,
                ".4byte" | ".word" | ".long" => 4,
                _ => 8,
            };
            let mut bytes = Vec::new();
            let mut relocs = Vec::new();
            for item in tail.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                let Some(val) = parse_int(item) else {
                    let Some((symbol, addend)) = parse_symbol_ref(item).filter(|_| width == 8) else {
                        return Err(AsmError::Unsupported(format!("directive {line}")));
                    };
                    relocs.push(crate::DataReloc {
                        offset: bytes.len(),
                        symbol,
                        addend,
                    });
                    bytes.extend_from_slice(&[0; 8]);
                    continue;
                };
                bytes.extend_from_slice(&val.to_le_bytes()[..width]);
            }
            if relocs.is_empty() {
                Ok(Some(DirectiveEffect::EmitBytes(bytes)))
            } else {
                Ok(Some(DirectiveEffect::EmitData(bytes, relocs)))
            }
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
