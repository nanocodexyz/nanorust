use crate::ast::{Ast, N};
use crate::lex::Tokens;
use crate::token::T;
use nanorust_index::DenseBitSet;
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

pub fn string_literal_escaped(value: &str) -> String {
    format!("\"{}\"", value.escape_default())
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

pub fn print_tokens(kinds: &[T], texts: &[&str], adjacent: &DenseBitSet<usize>) -> String {
    let visible: Vec<usize> = (0..kinds.len())
        .filter(|&at| !matches!(texts[at], "\u{2e28}" | "\u{2e29}"))
        .collect();
    let kinds: Vec<T> = visible.iter().map(|&at| kinds[at]).collect();
    let mut out = String::new();
    for (index, &at) in visible.iter().enumerate() {
        out.push_str(texts[at]);
        let invisible_next = at + 1 < texts.len() && matches!(texts[at + 1], "\u{2e28}" | "\u{2e29}");
        if index + 1 < visible.len() && (invisible_next || !adjacent.contains(at)) && space_between(&kinds, index) {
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
    pub pp: crate::pp::Pp,
}

const INVISIBLE_OPEN: &str = "\u{2e28}";
const INVISIBLE_CLOSE: &str = "\u{2e29}";

impl Printer<'_> {
    fn text(&self, token: u32) -> &str {
        &self.source[self.tokens.start[token as usize] as usize..self.tokens.end[token as usize] as usize]
    }

    fn kids(&mut self, node: u32) -> Vec<u32> {
        self.ast.children(node, &mut self.children);
        self.children.clone()
    }

    fn word_token(&mut self, token: u32) {
        let text = self.text(token).to_string();
        self.pp.word(&text);
    }

    fn token_trees(&mut self, lo: u32, hi: u32) {
        let visible: Vec<u32> = (lo..hi)
            .filter(|&at| !matches!(self.text(at), INVISIBLE_OPEN | INVISIBLE_CLOSE))
            .collect();
        let kinds: Vec<T> = visible.iter().map(|&at| self.tokens.kind[at as usize]).collect();
        let mut braces: Vec<bool> = Vec::new();
        for at in lo..hi {
            let text = self.text(at).to_string();
            let kind = self.tokens.kind[at as usize];
            if kind == T::OpenBrace {
                let open_space = at + 1 < hi
                    && self.tokens.kind[at as usize + 1] != T::CloseBrace
                    && self.tokens.end[at as usize] != self.tokens.start[at as usize + 1];
                self.pp.cbox(crate::pp::INDENT_UNIT);
                self.pp.word("{");
                if open_space {
                    self.pp.space();
                }
                self.pp.ibox(0);
                braces.push(open_space);
                continue;
            }
            if kind == T::CloseBrace {
                self.pp.end();
                if braces.pop().unwrap_or(false) {
                    self.pp.break_offset(1, -crate::pp::INDENT_UNIT);
                }
                self.pp.word("}");
                self.pp.end();
            }
            if text == INVISIBLE_OPEN {
                self.pp.word("");
                self.pp.ibox(0);
                continue;
            }
            if text == INVISIBLE_CLOSE {
                self.pp.end();
                self.pp.word("");
                continue;
            }
            if kind != T::CloseBrace {
                if kind.is_close() {
                    self.pp.end();
                }
                self.pp.word(&text);
                if kind.is_open() {
                    self.pp.ibox(0);
                }
            }
            let Some(index) = visible.iter().position(|&token| token == at) else {
                continue;
            };
            if index + 1 >= visible.len() {
                continue;
            }
            let invisible_next = at + 1 < hi && matches!(self.text(at + 1), INVISIBLE_OPEN | INVISIBLE_CLOSE);
            let adjacent = self.tokens.end[at as usize] == self.tokens.start[at as usize + 1];
            if (invisible_next || !adjacent) && space_between(&kinds, index) {
                self.pp.space();
            }
        }
    }

    fn commasep(&mut self, items: &[u32], each: fn(&mut Self, u32) -> Option<()>) -> Option<()> {
        self.pp.rbox(0, crate::pp::Breaks::Inconsistent);
        for (index, &item) in items.iter().enumerate() {
            if index > 0 {
                self.pp.word(",");
                self.pp.space();
            }
            each(self, item)?;
        }
        self.pp.end();
        Some(())
    }

    fn path(&mut self, node: u32, colons_before_params: bool) -> Option<()> {
        let lo = self.ast.lo[node as usize];
        if self.tokens.kind[lo as usize] == T::Colon {
            self.pp.word("::");
        }
        let kids = self.kids(node);
        for (index, &seg) in kids.iter().enumerate() {
            if self.ast.kind[seg as usize] != N::PathSeg {
                return None;
            }
            if index > 0 {
                self.pp.word("::");
            }
            self.word_token(self.ast.lo[seg as usize]);
            let args = self.kids(seg);
            for arg in args {
                if self.ast.kind[arg as usize] != N::GenericArgs {
                    return None;
                }
                if colons_before_params {
                    self.pp.word("::");
                }
                self.pp.word("<");
                let items = self.kids(arg);
                self.commasep(&items, Self::ty_or_expr)?;
                self.pp.word(">");
            }
        }
        Some(())
    }

    fn ty_or_expr(&mut self, node: u32) -> Option<()> {
        match self.ast.kind[node as usize] {
            N::Lifetime => {
                self.word_token(self.ast.lo[node as usize]);
                Some(())
            }
            kind if kind.category() == crate::ast::Category::Ty => self.ty(node),
            N::ConstArg => {
                let kids = self.kids(node);
                self.expr(*kids.first()?)
            }
            _ => self.expr(node),
        }
    }

    pub fn ty(&mut self, node: u32) -> Option<()> {
        let kids = self.kids(node);
        self.pp.ibox(0);
        match self.ast.kind[node as usize] {
            N::TyPath => self.path(*kids.first()?, false)?,
            N::TyRef => {
                let lo = self.ast.lo[node as usize];
                self.pp.word("&");
                let mut rest = kids.as_slice();
                if let Some(&first) = rest.first().filter(|&&first| self.ast.kind[first as usize] == N::Lifetime) {
                    self.word_token(self.ast.lo[first as usize]);
                    self.pp.nbsp();
                    rest = &rest[1..];
                }
                let inner = *rest.first()?;
                if self.tokens.kind[self.ast.lo[inner as usize] as usize - 1] == T::KwMut && self.ast.lo[inner as usize] > lo + 1 {
                    self.pp.word_nbsp("mut");
                }
                self.ty(inner)?;
            }
            N::TyTuple => {
                self.pp.word("(");
                self.commasep(&kids, Self::ty)?;
                if kids.len() == 1 {
                    self.pp.word(",");
                }
                self.pp.word(")");
            }
            N::TySlice => {
                self.pp.word("[");
                self.ty(*kids.first()?)?;
                self.pp.word("]");
            }
            N::TyArray => {
                self.pp.word("[");
                self.ty(*kids.first()?)?;
                self.pp.word("; ");
                self.expr(*kids.get(1)?)?;
                self.pp.word("]");
            }
            N::TyPtr => {
                self.pp.word("*");
                let lo = self.ast.lo[node as usize];
                match self.tokens.kind[lo as usize + 1] {
                    T::KwMut => self.pp.word_nbsp("mut"),
                    T::KwConst => self.pp.word_nbsp("const"),
                    _ => return None,
                }
                self.ty(*kids.first()?)?;
            }
            N::TyNever => self.pp.word("!"),
            N::TyInfer => self.pp.word("_"),
            _ => return None,
        }
        self.pp.end();
        Some(())
    }

    fn call_arguments(&mut self, arguments: &[u32]) -> Option<()> {
        self.pp.word("(");
        self.commasep(arguments, Self::expr)?;
        self.pp.word(")");
        Some(())
    }

    fn closure_parameter(&mut self, node: u32) -> Option<()> {
        let parts = self.kids(node);
        self.pp.ibox(crate::pp::INDENT_UNIT);
        self.pat(*parts.first()?)?;
        if let Some(&ty) = parts.get(1) {
            self.pp.word(":");
            self.pp.space();
            self.ty(ty)?;
        }
        self.pp.end();
        Some(())
    }

    fn words(&mut self, node: u32) {
        let text: String = (self.ast.lo[node as usize]..self.ast.hi[node as usize])
            .map(|at| self.text(at).to_string())
            .collect();
        self.pp.word(&text);
    }

    fn pat(&mut self, node: u32) -> Option<()> {
        let kids = self.kids(node);
        let lo = self.ast.lo[node as usize];
        let hi = self.ast.hi[node as usize];
        match self.ast.kind[node as usize] {
            N::PatWild => self.pp.word("_"),
            N::PatRest => self.pp.word(".."),
            N::PatLit | N::PatRange => self.words(node),
            N::PatIdent => {
                let mut at = lo;
                while matches!(self.tokens.kind[at as usize], T::KwRef | T::KwMut) {
                    let keyword = self.text(at).to_string();
                    self.pp.word_nbsp(&keyword);
                    at += 1;
                }
                self.word_token(at);
                if let Some(&sub) = kids.first() {
                    self.pp.space();
                    self.pp.word_space("@");
                    self.pat(sub)?;
                }
            }
            N::PatTuple => {
                self.pp.word("(");
                self.commasep(&kids, Self::pat)?;
                if kids.len() == 1 {
                    self.pp.word(",");
                }
                self.pp.word(")");
            }
            N::PatSlice => {
                self.pp.word("[");
                self.commasep(&kids, Self::pat)?;
                self.pp.word("]");
            }
            N::PatParen => {
                self.pp.word("(");
                self.pat(*kids.first()?)?;
                self.pp.word(")");
            }
            N::PatRef => {
                self.pp.word("&");
                let inner = *kids.first()?;
                if self.tokens.kind[lo as usize + 1] == T::KwMut && self.ast.lo[inner as usize] > lo + 1 {
                    self.pp.word("mut ");
                }
                self.pat(inner)?;
            }
            N::PatPath => self.path(*kids.first()?, true)?,
            N::PatTupleStruct => {
                self.path(*kids.first()?, true)?;
                self.pp.word("(");
                self.commasep(&kids[1..], Self::pat)?;
                self.pp.word(")");
            }
            N::PatOr => {
                self.pp.rbox(0, crate::pp::Breaks::Inconsistent);
                for (index, &kid) in kids.iter().enumerate() {
                    if index > 0 {
                        self.pp.space();
                        self.pp.word_space("|");
                    }
                    self.pat(kid)?;
                }
                self.pp.end();
            }
            _ => return None,
        }
        let _ = hi;
        Some(())
    }

    pub fn expr(&mut self, node: u32) -> Option<()> {
        let kind = self.ast.kind[node as usize];
        let lo = self.ast.lo[node as usize];
        let kids = self.kids(node);
        if kids.iter().any(|&kid| matches!(self.ast.kind[kid as usize], N::Attr | N::DocAttr)) {
            return None;
        }
        self.pp.ibox(crate::pp::INDENT_UNIT);
        match kind {
            N::ExprLit => self.word_token(lo),
            N::ExprPath => {
                if kids.is_empty() {
                    self.word_token(lo);
                } else {
                    self.path(kids[0], true)?;
                }
            }
            N::ExprParen => {
                self.pp.word("(");
                self.expr(*kids.first()?)?;
                self.pp.word(")");
            }
            N::ExprUnary => {
                self.word_token(lo);
                self.expr(*kids.first()?)?;
            }
            N::ExprRef => {
                let inner = *kids.first()?;
                self.pp.word("&");
                match self.ast.lo[inner as usize] - lo {
                    1 => {}
                    2 if self.tokens.kind[lo as usize + 1] == T::KwMut => self.pp.word_nbsp("mut"),
                    _ => return None,
                }
                self.expr(inner)?;
            }
            N::ExprBinary | N::ExprAssign | N::ExprAssignOp => {
                let (left, right) = (*kids.first()?, *kids.get(1)?);
                let operator: String = (self.ast.hi[left as usize]..self.ast.lo[right as usize])
                    .map(|at| self.text(at).to_string())
                    .collect();
                self.expr(left)?;
                self.pp.space();
                self.pp.word_space(&operator);
                self.expr(right)?;
            }
            N::ExprCast => {
                self.expr(*kids.first()?)?;
                self.pp.space();
                self.pp.word_space("as");
                self.ty(*kids.get(1)?)?;
            }
            N::ExprCall => {
                self.expr(*kids.first()?)?;
                self.call_arguments(&kids[1..])?;
            }
            N::ExprMethod => {
                let receiver = *kids.first()?;
                let name_token = self.ast.hi[receiver as usize] + 1;
                self.expr(receiver)?;
                self.pp.word(".");
                self.word_token(name_token);
                let mut rest = &kids[1..];
                if let Some(&args) = rest.first().filter(|&&args| self.ast.kind[args as usize] == N::GenericArgs) {
                    let items = self.kids(args);
                    self.pp.word("::");
                    self.pp.word("<");
                    self.commasep(&items, Self::ty_or_expr)?;
                    self.pp.word(">");
                    rest = &rest[1..];
                }
                self.call_arguments(rest)?;
            }
            N::ExprField => {
                self.expr(*kids.first()?)?;
                self.pp.word(".");
                self.word_token(self.ast.hi[node as usize] - 1);
            }
            N::ExprIndex => {
                self.expr(*kids.first()?)?;
                self.pp.word("[");
                self.expr(*kids.get(1)?)?;
                self.pp.word("]");
            }
            N::ExprRange => {
                let starts_open = self.tokens.kind[lo as usize] == T::Dot;
                let (start, end) = match (starts_open, kids.len()) {
                    (true, 0) => (None, None),
                    (true, 1) => (None, Some(kids[0])),
                    (false, 1) => (Some(kids[0]), None),
                    (false, 2) => (Some(kids[0]), Some(kids[1])),
                    _ => return None,
                };
                let operator_lo = start.map(|start| self.ast.hi[start as usize]).unwrap_or(lo);
                let operator_hi = end.map(|end| self.ast.lo[end as usize]).unwrap_or(self.ast.hi[node as usize]);
                if let Some(start) = start {
                    self.expr(start)?;
                }
                let operator: String = (operator_lo..operator_hi).map(|at| self.text(at).to_string()).collect();
                self.pp.word(&operator);
                if let Some(end) = end {
                    self.expr(end)?;
                }
            }
            N::ExprStruct => {
                self.path(*kids.first()?, true)?;
                self.pp.nbsp();
                self.pp.word("{");
                let fields: Vec<u32> = kids
                    .iter()
                    .copied()
                    .filter(|&kid| self.ast.kind[kid as usize] == N::FieldInit)
                    .collect();
                let base = kids.iter().copied().find(|&kid| self.ast.kind[kid as usize] == N::StructBase);
                if fields.is_empty() && base.is_none() {
                    self.pp.word("}");
                } else {
                    self.pp.cbox(0);
                    for (index, &field) in fields.iter().enumerate() {
                        if index == 0 {
                            self.pp.space();
                        }
                        let parts = self.kids(field);
                        let value = *parts.last()?;
                        if parts.len() != 1 {
                            return None;
                        }
                        if self.ast.lo[field as usize] != self.ast.lo[value as usize] {
                            self.word_token(self.ast.lo[field as usize]);
                            self.pp.word_nbsp(":");
                        }
                        self.expr(value)?;
                        if index + 1 < fields.len() || base.is_some() {
                            self.pp.word_space(",");
                        } else {
                            self.pp.trailing_comma_or_space();
                        }
                    }
                    if let Some(base) = base {
                        if fields.is_empty() {
                            self.pp.space();
                        }
                        self.pp.word("..");
                        let parts = self.kids(base);
                        if let Some(&value) = parts.first() {
                            self.expr(value)?;
                        }
                        self.pp.space();
                    }
                    self.pp.offset(-crate::pp::INDENT_UNIT);
                    self.pp.end();
                    self.pp.word("}");
                }
            }
            N::ExprTry => {
                self.expr(*kids.first()?)?;
                self.pp.word("?");
            }
            N::ExprAwait => {
                self.expr(*kids.first()?)?;
                self.pp.word(".await");
            }
            N::ExprTuple => {
                self.pp.word("(");
                self.commasep(&kids, Self::expr)?;
                if kids.len() == 1 {
                    self.pp.word(",");
                }
                self.pp.word(")");
            }
            N::ExprArray => {
                self.pp.ibox(crate::pp::INDENT_UNIT);
                self.pp.word("[");
                self.commasep(&kids, Self::expr)?;
                self.pp.word("]");
                self.pp.end();
            }
            N::ExprRepeat => {
                self.pp.ibox(crate::pp::INDENT_UNIT);
                self.pp.word("[");
                self.expr(*kids.first()?)?;
                self.pp.word_space(";");
                self.expr(*kids.get(1)?)?;
                self.pp.word("]");
                self.pp.end();
            }
            N::ExprClosure => {
                if matches!(self.tokens.kind[lo as usize], T::KwMove | T::KwAsync | T::KwStatic) {
                    return None;
                }
                let params: Vec<u32> = kids
                    .iter()
                    .copied()
                    .filter(|&kid| self.ast.kind[kid as usize] == N::ClosureParam)
                    .collect();
                let body = kids.iter().copied().find(|&kid| self.ast.kind[kid as usize] != N::ClosureParam)?;
                self.pp.word("|");
                self.commasep(&params, Self::closure_parameter)?;
                self.pp.word("|");
                self.pp.space();
                self.expr(body)?;
            }
            N::ExprMac => {
                let path = *kids.first()?;
                let args = *kids.get(1)?;
                self.path(path, false)?;
                self.pp.word("!");
                self.token_trees(self.ast.lo[args as usize], self.ast.hi[args as usize]);
            }
            _ => return None,
        }
        self.pp.end();
        Some(())
    }
}
