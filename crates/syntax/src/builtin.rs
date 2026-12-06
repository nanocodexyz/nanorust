use crate::ast::{Ast, N};
use crate::lex::Tokens;
use crate::token::T;
use nanorust_sim_core::{Canary, armed};

pub const TEMPLATE_PIECES_MAX: usize = 1 << 16;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArgRef {
    Next,
    Index(usize),
    Name(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Count {
    Implied,
    Is(String),
    Param(ArgRef),
    Star,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub fill: Option<char>,
    pub align: Option<char>,
    pub sign: Option<char>,
    pub alternate: bool,
    pub zero: bool,
    pub width: Count,
    pub precision: Count,
    pub ty: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    Literal(String),
    Argument(ArgRef, Spec),
}

pub fn unescape(literal: &str) -> Option<String> {
    if let Some(raw) = literal.strip_prefix('r') {
        let hashes = raw.bytes().take_while(|&b| b == b'#').count();
        return raw.get(hashes + 1..raw.len().checked_sub(hashes + 1)?).map(str::to_string);
    }
    let inner = literal.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(if c == '\r' && chars.peek() == Some(&'\n') { continue } else { c });
            continue;
        }
        match chars.next()? {
            'n' => out.push('\n'),
            't' => out.push('\t'),
            'r' => out.push('\r'),
            '0' => out.push('\0'),
            '\\' => out.push('\\'),
            '\'' => out.push('\''),
            '"' => out.push('"'),
            'x' => {
                let high = chars.next()?.to_digit(16)?;
                let low = chars.next()?.to_digit(16)?;
                out.push(char::from_u32(high * 16 + low)?);
            }
            'u' => {
                if chars.next()? != '{' {
                    return None;
                }
                let mut value = 0u32;
                loop {
                    let c = chars.next()?;
                    if c == '}' {
                        break;
                    }
                    if c == '_' {
                        continue;
                    }
                    value = value.checked_mul(16)? + c.to_digit(16)?;
                }
                out.push(char::from_u32(value)?);
            }
            '\n' => {
                while chars.peek().is_some_and(|c| matches!(c, ' ' | '\t' | '\n' | '\r')) {
                    chars.next();
                }
            }
            _ => return None,
        }
    }
    Some(out)
}

fn is_ident_start(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

fn is_ident_continue(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

struct Cursor<'a> {
    chars: Vec<char>,
    at: usize,
    _text: &'a str,
}

impl Cursor<'_> {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.at).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<char> {
        self.chars.get(self.at + offset).copied()
    }

    fn integer(&mut self) -> Option<String> {
        let start = self.at;
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.at += 1;
        }
        (self.at > start).then(|| self.chars[start..self.at].iter().collect())
    }

    fn identifier(&mut self) -> Option<String> {
        if !self.peek().is_some_and(is_ident_start) {
            return None;
        }
        let start = self.at;
        while self.peek().is_some_and(is_ident_continue) {
            self.at += 1;
        }
        Some(self.chars[start..self.at].iter().collect())
    }

    fn count(&mut self) -> Count {
        let save = self.at;
        if let Some(number) = self.integer() {
            if self.peek() == Some('$') {
                self.at += 1;
                return Count::Param(ArgRef::Index(number.parse().unwrap_or(usize::MAX)));
            }
            return Count::Is(number);
        }
        if let Some(name) = self.identifier()
            && self.peek() == Some('$')
        {
            self.at += 1;
            return Count::Param(ArgRef::Name(name));
        }
        self.at = save;
        Count::Implied
    }
}

pub fn parse_template(template: &str) -> Option<Vec<Piece>> {
    let mut cursor = Cursor {
        chars: template.chars().collect(),
        at: 0,
        _text: template,
    };
    let mut pieces = Vec::new();
    let mut literal = String::new();
    while let Some(c) = cursor.peek() {
        cursor.at += 1;
        match c {
            '{' if cursor.peek() == Some('{') => {
                cursor.at += 1;
                literal.push('{');
            }
            '}' if cursor.peek() == Some('}') => {
                cursor.at += 1;
                literal.push('}');
            }
            '}' => return None,
            '{' => {
                if !literal.is_empty() {
                    pieces.push(Piece::Literal(std::mem::take(&mut literal)));
                }
                while cursor.peek().is_some_and(|c| c == ' ') {
                    cursor.at += 1;
                }
                let argument = if let Some(number) = cursor.integer() {
                    ArgRef::Index(number.parse().ok()?)
                } else if let Some(name) = cursor.identifier() {
                    ArgRef::Name(name)
                } else {
                    ArgRef::Next
                };
                let mut spec = Spec {
                    fill: None,
                    align: None,
                    sign: None,
                    alternate: false,
                    zero: false,
                    width: Count::Implied,
                    precision: Count::Implied,
                    ty: String::new(),
                };
                if cursor.peek() == Some(':') {
                    cursor.at += 1;
                    if matches!(cursor.peek_at(1), Some('<' | '^' | '>')) {
                        spec.fill = cursor.peek();
                        spec.align = cursor.peek_at(1);
                        cursor.at += 2;
                    } else if matches!(cursor.peek(), Some('<' | '^' | '>')) {
                        spec.align = cursor.peek();
                        cursor.at += 1;
                    }
                    if matches!(cursor.peek(), Some('+' | '-')) {
                        spec.sign = cursor.peek();
                        cursor.at += 1;
                    }
                    if cursor.peek() == Some('#') {
                        spec.alternate = true;
                        cursor.at += 1;
                    }
                    if cursor.peek() == Some('0') && cursor.peek_at(1) != Some('$') {
                        spec.zero = true;
                        cursor.at += 1;
                    }
                    spec.width = cursor.count();
                    if cursor.peek() == Some('.') {
                        cursor.at += 1;
                        if cursor.peek() == Some('*') {
                            cursor.at += 1;
                            spec.precision = Count::Star;
                        } else {
                            spec.precision = cursor.count();
                            if spec.precision == Count::Implied {
                                return None;
                            }
                        }
                    }
                    if cursor.peek() == Some('?') {
                        cursor.at += 1;
                        spec.ty = "?".to_string();
                    } else if let Some(name) = cursor.identifier() {
                        spec.ty = name;
                        if cursor.peek() == Some('?') && matches!(spec.ty.as_str(), "x" | "X") {
                            cursor.at += 1;
                            spec.ty.push('?');
                        }
                    }
                }
                while cursor.peek().is_some_and(|c| c == ' ') {
                    cursor.at += 1;
                }
                if cursor.peek() != Some('}') {
                    return None;
                }
                cursor.at += 1;
                pieces.push(Piece::Argument(argument, spec));
                if pieces.len() > TEMPLATE_PIECES_MAX {
                    return None;
                }
            }
            _ => literal.push(c),
        }
    }
    if !literal.is_empty() {
        pieces.push(Piece::Literal(literal));
    }
    Some(pieces)
}

pub struct FormatCall {
    pub template: String,
    pub arguments: Vec<String>,
}

pub fn normalize_format(pieces: &[Piece], positional: usize, named: &[String], newline: bool) -> Option<FormatCall> {
    let mut captured: Vec<String> = Vec::new();
    let mut next = 0usize;
    let explicit = positional + named.len();
    let resolve = |reference: &ArgRef, next: &mut usize, captured: &mut Vec<String>| -> Option<usize> {
        match reference {
            ArgRef::Next => {
                let index = *next;
                *next += 1;
                Some(index)
            }
            ArgRef::Index(index) => Some(*index),
            ArgRef::Name(name) => {
                if let Some(at) = named.iter().position(|candidate| candidate == name) {
                    return Some(positional + at);
                }
                if let Some(at) = captured.iter().position(|candidate| candidate == name) {
                    return Some(explicit + at);
                }
                captured.push(name.clone());
                Some(explicit + captured.len() - 1)
            }
        }
    };
    let mut template = String::new();
    for piece in pieces {
        match piece {
            Piece::Literal(text) => {
                for c in text.chars() {
                    match c {
                        '{' => template.push_str("{{"),
                        '}' => template.push_str("}}"),
                        _ => template.push(c),
                    }
                }
            }
            Piece::Argument(reference, spec) => {
                let precision = match &spec.precision {
                    Count::Star => Some(format!(".{}$", resolve(&ArgRef::Next, &mut next, &mut captured)?)),
                    Count::Param(param) => Some(format!(".{}$", resolve(param, &mut next, &mut captured)?)),
                    Count::Is(number) => Some(format!(".{number}")),
                    Count::Implied => None,
                };
                let index = resolve(reference, &mut next, &mut captured)?;
                let width = match &spec.width {
                    Count::Param(param) => Some(format!("{}$", resolve(param, &mut next, &mut captured)?)),
                    Count::Is(number) => Some(number.clone()),
                    _ => None,
                };
                let mut text = String::new();
                if let Some(align) = spec.align {
                    if let Some(fill) = spec.fill.filter(|&fill| fill != ' ') {
                        text.push(fill);
                    }
                    text.push(align);
                }
                if let Some(sign) = spec.sign {
                    text.push(sign);
                }
                if spec.alternate {
                    text.push('#');
                }
                if spec.zero {
                    text.push('0');
                }
                if let Some(width) = width {
                    text.push_str(&width);
                }
                if let Some(precision) = precision {
                    text.push_str(&precision);
                }
                text.push_str(&spec.ty);
                if text.is_empty() {
                    template.push_str(&format!("{{{index}}}"));
                } else {
                    template.push_str(&format!("{{{index}:{text}}}"));
                }
            }
        }
    }
    if newline && !armed(Canary::SyntaxFormatArgsNlDropsNewline) {
        template.push('\n');
    }
    let arguments = captured
        .into_iter()
        .map(|name| {
            let reserved = name.len() <= 8
                && name != "_"
                && crate::token::keyword_packed(crate::token::pack(name.as_bytes()), crate::token::Edition::E2024) != T::Ident;
            if reserved { format!("r#{name}") } else { name }
        })
        .collect();
    Some(FormatCall { template, arguments })
}

pub fn string_literal(value: &str) -> String {
    format!("\"{}\"", value.escape_debug())
}

fn space_between(kinds: &[T], at: usize) -> bool {
    let (first, second) = (kinds[at], kinds[at + 1]);
    let punct = |kind: T| kind.is_punct() && !kind.is_open() && !kind.is_close();
    if matches!(first, T::DocOuterLine | T::DocInnerLine) {
        return false;
    }
    if first == T::Dot && !punct(second) {
        return false;
    }
    if first == T::Dollar && second.is_ident_like() {
        return false;
    }
    if matches!(second, T::Comma | T::Semi | T::Dot) && !punct(first) {
        return false;
    }
    if second == T::OpenParen && matches!(first, T::Ident | T::RawIdent | T::KwFn | T::KwSelfType | T::KwPub) {
        return false;
    }
    if first == T::Pound && second == T::OpenBracket {
        return false;
    }
    if first.is_open() || second.is_close() {
        return false;
    }
    true
}

pub fn print_tokens(kinds: &[T], texts: &[&str], adjacent: &[bool]) -> String {
    let visible: Vec<usize> = (0..kinds.len())
        .filter(|&at| !matches!(texts[at], "\u{2e28}" | "\u{2e29}"))
        .collect();
    let kinds: Vec<T> = visible.iter().map(|&at| kinds[at]).collect();
    let mut out = String::new();
    for (index, &at) in visible.iter().enumerate() {
        out.push_str(texts[at]);
        let invisible_next = at + 1 < texts.len() && matches!(texts[at + 1], "\u{2e28}" | "\u{2e29}");
        if index + 1 < visible.len() && (invisible_next || !adjacent[at]) && space_between(&kinds, index) {
            out.push(' ');
        }
    }
    out
}

pub fn concat_piece(kind: T, text: &str, negative: bool) -> Option<String> {
    let sign = if negative { "-" } else { "" };
    match kind {
        T::Str | T::RawStr => unescape(text),
        T::Char => {
            let inner = text.strip_prefix('\'')?.strip_suffix('\'')?;
            unescape(&format!("\"{inner}\""))
        }
        T::Int => {
            let (radix, digits) = match text.get(..2) {
                Some("0x") => (16, &text[2..]),
                Some("0o") => (8, &text[2..]),
                Some("0b") => (2, &text[2..]),
                _ => (10, text),
            };
            let mut value: u128 = 0;
            for c in digits.chars() {
                if c == '_' {
                    continue;
                }
                match c.to_digit(radix) {
                    Some(digit) => value = value.checked_mul(radix as u128)?.checked_add(digit as u128)?,
                    None => break,
                }
            }
            Some(format!("{sign}{value}"))
        }
        T::Float => {
            let end = text.find('f').unwrap_or(text.len());
            Some(format!("{sign}{}", &text[..end]))
        }
        T::KwTrue | T::KwFalse => Some(text.to_string()),
        _ => None,
    }
}

pub struct Printer<'a> {
    pub ast: &'a Ast,
    pub tokens: &'a Tokens,
    pub source: &'a str,
    pub children: Vec<u32>,
}

impl Printer<'_> {
    fn text(&self, token: u32) -> &str {
        &self.source[self.tokens.start[token as usize] as usize..self.tokens.end[token as usize] as usize]
    }

    fn kids(&mut self, node: u32) -> Vec<u32> {
        self.ast.children(node, &mut self.children);
        self.children.clone()
    }

    fn tokens_between(&self, lo: u32, hi: u32) -> String {
        let kinds: Vec<T> = (lo..hi).map(|at| self.tokens.kind[at as usize]).collect();
        let texts: Vec<&str> = (lo..hi).map(|at| self.text(at)).collect();
        let adjacent: Vec<bool> = (lo..hi)
            .map(|at| at + 1 < hi && self.tokens.end[at as usize] == self.tokens.start[at as usize + 1])
            .collect();
        print_tokens(&kinds, &texts, &adjacent)
    }

    fn path(&mut self, node: u32) -> Option<String> {
        let mut out = String::new();
        let lo = self.ast.lo[node as usize];
        if self.tokens.kind[lo as usize] == T::Colon {
            out.push_str("::");
        }
        let kids = self.kids(node);
        let mut first = true;
        for seg in kids {
            if self.ast.kind[seg as usize] != N::PathSeg {
                return None;
            }
            if !first {
                out.push_str("::");
            }
            first = false;
            let seg_lo = self.ast.lo[seg as usize];
            out.push_str(self.text(seg_lo));
            let args = self.kids(seg);
            for arg in args {
                if self.ast.kind[arg as usize] != N::GenericArgs {
                    return None;
                }
                let turbofish = self.tokens.kind[self.ast.lo[arg as usize] as usize - 1] == T::Colon;
                if turbofish {
                    out.push_str("::");
                }
                let items = self.kids(arg);
                let mut parts = Vec::new();
                for item in items {
                    parts.push(self.ty_or_expr(item)?);
                }
                out.push_str(&format!("<{}>", parts.join(", ")));
            }
        }
        Some(out)
    }

    fn ty_or_expr(&mut self, node: u32) -> Option<String> {
        match self.ast.kind[node as usize] {
            N::Lifetime => Some(self.text(self.ast.lo[node as usize]).to_string()),
            kind if kind.category() == crate::ast::Category::Ty => self.ty(node),
            N::ConstArg => {
                let kids = self.kids(node);
                self.expr(*kids.first()?)
            }
            _ => self.expr(node),
        }
    }

    pub fn ty(&mut self, node: u32) -> Option<String> {
        let kids = self.kids(node);
        match self.ast.kind[node as usize] {
            N::TyPath => self.path(*kids.first()?),
            N::TyRef => {
                let lo = self.ast.lo[node as usize];
                let mut out = String::from("&");
                let mut rest = kids.as_slice();
                if let Some(&first) = rest.first().filter(|&&first| self.ast.kind[first as usize] == N::Lifetime) {
                    out.push_str(self.text(self.ast.lo[first as usize]));
                    out.push(' ');
                    rest = &rest[1..];
                }
                let inner = *rest.first()?;
                if self.tokens.kind[self.ast.lo[inner as usize] as usize - 1] == T::KwMut && self.ast.lo[inner as usize] > lo + 1 {
                    out.push_str("mut ");
                }
                out.push_str(&self.ty(inner)?);
                Some(out)
            }
            N::TyTuple => {
                let parts: Option<Vec<String>> = kids.iter().map(|&kid| self.ty(kid)).collect();
                let parts = parts?;
                Some(if parts.len() == 1 {
                    format!("({},)", parts[0])
                } else {
                    format!("({})", parts.join(", "))
                })
            }
            N::TySlice => Some(format!("[{}]", self.ty(*kids.first()?)?)),
            N::TyArray => Some(format!("[{}; {}]", self.ty(*kids.first()?)?, self.expr(*kids.get(1)?)?)),
            N::TyNever => Some("!".to_string()),
            N::TyInfer => Some("_".to_string()),
            _ => None,
        }
    }

    pub fn expr(&mut self, node: u32) -> Option<String> {
        let kind = self.ast.kind[node as usize];
        let lo = self.ast.lo[node as usize];
        let kids = self.kids(node);
        if kids.iter().any(|&kid| matches!(self.ast.kind[kid as usize], N::Attr | N::DocAttr)) {
            return None;
        }
        match kind {
            N::ExprLit => Some(self.text(lo).to_string()),
            N::ExprPath => {
                if kids.is_empty() {
                    return Some(self.text(lo).to_string());
                }
                self.path(kids[0])
            }
            N::ExprParen => Some(format!("({})", self.expr(*kids.first()?)?)),
            N::ExprUnary => {
                let operator = self.text(lo).to_string();
                Some(format!("{operator}{}", self.expr(*kids.first()?)?))
            }
            N::ExprRef => {
                let inner = *kids.first()?;
                let between = self.ast.lo[inner as usize] - lo;
                let prefix = match between {
                    1 => "&".to_string(),
                    2 if self.tokens.kind[lo as usize + 1] == T::KwMut => "&mut ".to_string(),
                    _ => return None,
                };
                Some(format!("{prefix}{}", self.expr(inner)?))
            }
            N::ExprBinary | N::ExprAssign | N::ExprAssignOp => {
                let (left, right) = (*kids.first()?, *kids.get(1)?);
                let operator = self
                    .tokens_between(self.ast.hi[left as usize], self.ast.lo[right as usize])
                    .replace(' ', "");
                Some(format!("{} {operator} {}", self.expr(left)?, self.expr(right)?))
            }
            N::ExprCast => Some(format!("{} as {}", self.expr(*kids.first()?)?, self.ty(*kids.get(1)?)?)),
            N::ExprCall => {
                let callee = self.expr(*kids.first()?)?;
                let args: Option<Vec<String>> = kids[1..].iter().map(|&kid| self.expr(kid)).collect();
                Some(format!("{callee}({})", args?.join(", ")))
            }
            N::ExprMethod => {
                let receiver = *kids.first()?;
                let name_token = self.ast.hi[receiver as usize] + 1;
                let mut out = format!("{}.{}", self.expr(receiver)?, self.text(name_token));
                let mut rest = &kids[1..];
                if let Some(&args) = rest.first().filter(|&&args| self.ast.kind[args as usize] == N::GenericArgs) {
                    let items = self.kids(args);
                    let parts: Option<Vec<String>> = items.iter().map(|&item| self.ty_or_expr(item)).collect();
                    out.push_str(&format!("::<{}>", parts?.join(", ")));
                    rest = &rest[1..];
                }
                let args: Option<Vec<String>> = rest.iter().map(|&kid| self.expr(kid)).collect();
                Some(format!("{out}({})", args?.join(", ")))
            }
            N::ExprField => {
                let receiver = *kids.first()?;
                Some(format!("{}.{}", self.expr(receiver)?, self.text(self.ast.hi[node as usize] - 1)))
            }
            N::ExprIndex => Some(format!("{}[{}]", self.expr(*kids.first()?)?, self.expr(*kids.get(1)?)?)),
            N::ExprTry => Some(format!("{}?", self.expr(*kids.first()?)?)),
            N::ExprAwait => Some(format!("{}.await", self.expr(*kids.first()?)?)),
            N::ExprTuple => {
                let parts: Option<Vec<String>> = kids.iter().map(|&kid| self.expr(kid)).collect();
                let parts = parts?;
                Some(if parts.len() == 1 {
                    format!("({},)", parts[0])
                } else {
                    format!("({})", parts.join(", "))
                })
            }
            N::ExprArray => {
                let parts: Option<Vec<String>> = kids.iter().map(|&kid| self.expr(kid)).collect();
                Some(format!("[{}]", parts?.join(", ")))
            }
            N::ExprRepeat => Some(format!("[{}; {}]", self.expr(*kids.first()?)?, self.expr(*kids.get(1)?)?)),
            N::ExprClosure => {
                let mut params = Vec::new();
                let mut body = None;
                for &kid in &kids {
                    match self.ast.kind[kid as usize] {
                        N::ClosureParam => {
                            let parts = self.kids(kid);
                            if parts.len() != 1
                                || self.ast.kind[parts[0] as usize] != N::PatIdent
                                || self.ast.hi[parts[0] as usize] != self.ast.lo[parts[0] as usize] + 1
                            {
                                return None;
                            }
                            params.push(self.text(self.ast.lo[parts[0] as usize]).to_string());
                        }
                        _ => body = Some(kid),
                    }
                }
                if matches!(self.tokens.kind[lo as usize], T::KwMove | T::KwAsync | T::KwStatic) {
                    return None;
                }
                Some(format!("|{}| {}", params.join(", "), self.expr(body?)?))
            }
            N::ExprMac => {
                let path = *kids.first()?;
                let args = *kids.get(1)?;
                let (args_lo, args_hi) = (self.ast.lo[args as usize], self.ast.hi[args as usize]);
                Some(format!("{}!{}", self.path(path)?, self.tokens_between(args_lo, args_hi)))
            }
            _ => None,
        }
    }
}
