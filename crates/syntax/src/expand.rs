use crate::ast::{Ast, N};
use crate::lex::{INVISIBLE_CLOSE, INVISIBLE_OPEN, Tokens, lex, lex_with};
use crate::parse::{Fragment, fragment_end, parse};
use crate::token::{Edition, T};
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeMap;

pub const PASSES_MAX: usize = 128;
pub const INVISIBLE_OPEN_TEXT: &str = "\u{2e28}";
pub const INVISIBLE_CLOSE_TEXT: &str = "\u{2e29}";
pub const FORMAT_ARGS_CALL: &str = "__nanorust_format_args__";
pub const EXPANSION_BYTES_MAX: usize = 64 << 20;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExpandError {
    Parse {
        pass: usize,
        offset: u32,
        what: &'static str,
        near: String,
    },
    NoRule {
        name: String,
        offset: u32,
    },
    Transcribe {
        name: String,
        what: &'static str,
    },
    TooLarge,
}

#[derive(Clone, Debug)]
struct Tok {
    kind: T,
    text: String,
    joint: bool,
    adjacent: bool,
}

#[derive(Clone, Debug)]
enum Matcher {
    Token(Tok),
    Group(T, Vec<Matcher>),
    Var(String, Fragment),
    Repeat(Vec<Matcher>, Option<Tok>, u8),
}

#[derive(Clone, Debug)]
enum Transcriber {
    Token(Tok),
    Group(T, Vec<Transcriber>),
    Var(String),
    Repeat(Vec<Transcriber>, Option<Tok>),
    Crate,
}

#[derive(Clone, Debug)]
struct Rule {
    matcher: Vec<Matcher>,
    transcriber: Vec<Transcriber>,
}

struct Macro {
    name: String,
    rules: Vec<Rule>,
    defined: u32,
    scope_end: u32,
}

#[derive(Clone, Debug)]
enum Binding {
    One(u32, u32, Fragment),
    Many(Vec<Binding>),
}

struct Stream<'a> {
    source: &'a str,
    tokens: &'a Tokens,
}

impl Stream<'_> {
    fn tok(&self, at: usize) -> Tok {
        let kind = self.tokens.kind[at];
        let next = at + 1;
        let joint = kind.is_punct()
            && next < self.tokens.kind.len()
            && self.tokens.kind[next].is_punct()
            && self.tokens.kind[next] != T::Dollar
            && !self.tokens.kind[next].is_open()
            && !self.tokens.kind[next].is_close()
            && !kind.is_open()
            && !kind.is_close()
            && self.tokens.end[at] == self.tokens.start[next];
        let adjacent = next < self.tokens.kind.len()
            && self.tokens.kind[next] != T::Dollar
            && self.tokens.kind[next] != T::Eof
            && self.tokens.end[at] == self.tokens.start[next];
        Tok {
            kind,
            text: self.source[self.tokens.start[at] as usize..self.tokens.end[at] as usize].to_string(),
            joint,
            adjacent,
        }
    }

    fn close(&self, open: usize) -> usize {
        let mut depth = 0u32;
        let mut at = open;
        loop {
            let kind = self.tokens.kind[at];
            if kind.is_open() {
                depth += 1;
            } else if kind.is_close() {
                depth -= 1;
                if depth == 0 {
                    return at;
                }
            }
            at += 1;
        }
    }
}

fn same(a: &Tok, b: &Tok) -> bool {
    a.kind == b.kind && a.text == b.text && (!a.joint || b.joint)
}

fn close_of(open: T) -> T {
    match open {
        T::OpenParen => T::CloseParen,
        T::OpenBracket => T::CloseBracket,
        _ => T::CloseBrace,
    }
}

fn text_of(kind: T) -> &'static str {
    match kind {
        T::OpenParen => "(",
        T::CloseParen => ")",
        T::OpenBracket => "[",
        T::CloseBracket => "]",
        T::OpenBrace => "{",
        _ => "}",
    }
}

fn parse_matcher(stream: &Stream, mut at: usize, end: usize) -> Option<Vec<Matcher>> {
    let mut out = Vec::new();
    let kinds = &stream.tokens.kind;
    while at < end {
        let kind = kinds[at];
        if kind == T::Dollar && at + 1 < end {
            let next = kinds[at + 1];
            if next == T::OpenParen {
                let close = stream.close(at + 1);
                let inner = parse_matcher(stream, at + 2, close)?;
                let mut after = close + 1;
                let mut separator = None;
                let op_at = |at: usize| at < end && matches!(kinds[at], T::Star | T::Plus | T::Question);
                if !op_at(after) {
                    if after >= end {
                        return None;
                    }
                    let mut token = stream.tok(after);
                    token.joint = false;
                    token.adjacent = false;
                    separator = Some(token);
                    after += 1;
                }
                if !op_at(after) {
                    return None;
                }
                let op = stream.tok(after).text.as_bytes()[0];
                out.push(Matcher::Repeat(inner, separator, op));
                at = after + 1;
                continue;
            }
            if next.is_ident_like() && at + 3 < end + 1 && at + 2 < end && kinds[at + 2] == T::Colon && at + 3 < end {
                let name = stream.tok(at + 1).text;
                let fragment = Fragment::parse(&stream.tok(at + 3).text)?;
                out.push(Matcher::Var(name, fragment));
                at += 4;
                continue;
            }
        }
        if kind.is_open() {
            let close = stream.close(at);
            out.push(Matcher::Group(kind, parse_matcher(stream, at + 1, close)?));
            at = close + 1;
            continue;
        }
        out.push(Matcher::Token(stream.tok(at)));
        at += 1;
    }
    Some(out)
}

fn parse_transcriber(stream: &Stream, mut at: usize, end: usize) -> Option<Vec<Transcriber>> {
    let mut out = Vec::new();
    let kinds = &stream.tokens.kind;
    while at < end {
        let kind = kinds[at];
        if kind == T::Dollar && at + 1 < end {
            let next = kinds[at + 1];
            if next == T::OpenParen {
                let close = stream.close(at + 1);
                let inner = parse_transcriber(stream, at + 2, close)?;
                let mut after = close + 1;
                let mut separator = None;
                let op_at = |at: usize| at < end && matches!(kinds[at], T::Star | T::Plus | T::Question);
                if !op_at(after) {
                    if after >= end {
                        return None;
                    }
                    let mut token = stream.tok(after);
                    token.joint = false;
                    token.adjacent = false;
                    separator = Some(token);
                    after += 1;
                }
                if !op_at(after) {
                    return None;
                }
                out.push(Transcriber::Repeat(inner, separator));
                at = after + 1;
                continue;
            }
            if next == T::KwCrate {
                out.push(Transcriber::Crate);
                at += 2;
                continue;
            }
            if next.is_ident_like() {
                out.push(Transcriber::Var(stream.tok(at + 1).text));
                at += 2;
                continue;
            }
        }
        if kind.is_open() {
            let close = stream.close(at);
            out.push(Transcriber::Group(kind, parse_transcriber(stream, at + 1, close)?));
            at = close + 1;
            continue;
        }
        out.push(Transcriber::Token(stream.tok(at)));
        at += 1;
    }
    Some(out)
}

fn parse_rules(stream: &Stream, open: usize, close: usize) -> Option<Vec<Rule>> {
    let kinds = &stream.tokens.kind;
    let mut rules = Vec::new();
    let mut at = open + 1;
    while at < close {
        if !kinds[at].is_open() {
            return None;
        }
        let matcher_close = stream.close(at);
        let matcher = parse_matcher(stream, at + 1, matcher_close)?;
        at = matcher_close + 1;
        if !(kinds[at] == T::Eq && kinds[at + 1] == T::Gt) {
            return None;
        }
        at += 2;
        if !kinds[at].is_open() {
            return None;
        }
        let body_close = stream.close(at);
        let transcriber = parse_transcriber(stream, at + 1, body_close)?;
        rules.push(Rule { matcher, transcriber });
        at = body_close + 1;
        if at < close && (kinds[at] == T::Semi || kinds[at] == T::Comma) {
            at += 1;
        }
    }
    Some(rules)
}

struct Input {
    source: String,
    tokens: Tokens,
    edition: Edition,
}

impl Input {
    fn tok(&self, at: usize) -> Tok {
        Stream {
            source: &self.source,
            tokens: &self.tokens,
        }
        .tok(at)
    }

    fn close(&self, open: usize) -> usize {
        Stream {
            source: &self.source,
            tokens: &self.tokens,
        }
        .close(open)
    }
}

fn desugar_doc(token: &Tok, out: &mut Vec<Tok>) {
    let inner = matches!(token.kind, T::DocInnerLine | T::DocInnerBlock);
    let body = match token.kind {
        T::DocOuterLine | T::DocInnerLine => &token.text[3..],
        _ => &token.text[3..token.text.len() - 2],
    };
    let mut hashes = String::from("#");
    while body.contains(&format!("\"{hashes}")) {
        hashes.push('#');
    }
    emit(out, T::Pound, "#", false);
    if inner {
        emit(out, T::Bang, "!", false);
    }
    emit(out, T::OpenBracket, "[", false);
    emit(out, T::Ident, "doc", false);
    emit(out, T::Eq, "=", false);
    out.push(Tok {
        kind: T::RawStr,
        text: format!("r{hashes}\"{body}\"{hashes}"),
        joint: false,
        adjacent: false,
    });
    emit(out, T::CloseBracket, "]", false);
}

fn var_names(matchers: &[Matcher], out: &mut Vec<String>) {
    for matcher in matchers {
        match matcher {
            Matcher::Var(name, _) => out.push(name.clone()),
            Matcher::Group(_, inner) | Matcher::Repeat(inner, _, _) => var_names(inner, out),
            Matcher::Token(_) => {}
        }
    }
}

fn match_seq(
    matchers: &[Matcher],
    input: &Input,
    mut at: usize,
    end: usize,
    bindings: &mut BTreeMap<String, Binding>,
    ast: &mut Ast,
) -> Option<usize> {
    for matcher in matchers {
        match matcher {
            Matcher::Token(token) => {
                if at >= end || !same(token, &input.tok(at)) {
                    return None;
                }
                at += 1;
            }
            Matcher::Group(open, inner) => {
                if at >= end || input.tokens.kind[at] != *open {
                    return None;
                }
                let close = input.close(at);
                if match_seq(inner, input, at + 1, close, bindings, ast)? != close {
                    return None;
                }
                at = close + 1;
            }
            Matcher::Var(name, fragment) => {
                if at >= end {
                    return None;
                }
                let stop = fragment_end(&input.tokens, &input.source, input.edition, at, *fragment, ast)?;
                if stop > end {
                    return None;
                }
                bindings.insert(name.clone(), Binding::One(at as u32, stop as u32, *fragment));
                at = stop;
            }
            Matcher::Repeat(inner, separator, op) => {
                let mut iterations: Vec<BTreeMap<String, Binding>> = Vec::new();
                let mut position = at;
                loop {
                    let mut attempt = position;
                    if let Some(separator) = separator.as_ref().filter(|_| !iterations.is_empty()) {
                        if attempt >= end || !same(separator, &input.tok(attempt)) {
                            break;
                        }
                        attempt += 1;
                    }
                    let mut iteration = BTreeMap::new();
                    match match_seq(inner, input, attempt, end, &mut iteration, ast) {
                        Some(next) if next > position || (next == attempt && attempt > position) => {
                            iterations.push(iteration);
                            position = next;
                        }
                        _ => break,
                    }
                    if *op == b'?' {
                        break;
                    }
                }
                if *op == b'+' && iterations.is_empty() {
                    return None;
                }
                let mut names = Vec::new();
                var_names(inner, &mut names);
                for name in names {
                    let values = iterations.iter_mut().filter_map(|iteration| iteration.remove(&name)).collect();
                    bindings.insert(name, Binding::Many(values));
                }
                at = position;
            }
        }
    }
    Some(at)
}

fn lookup<'b>(bindings: &'b BTreeMap<String, Binding>, name: &str, indices: &[usize]) -> Option<&'b Binding> {
    let mut binding = bindings.get(name)?;
    for &index in indices {
        match binding {
            Binding::Many(values) => binding = values.get(index)?,
            Binding::One(..) => return Some(binding),
        }
    }
    Some(binding)
}

fn repeat_count(transcribers: &[Transcriber], bindings: &BTreeMap<String, Binding>, indices: &[usize]) -> Option<usize> {
    let mut count: Option<usize> = None;
    for transcriber in transcribers {
        let found = match transcriber {
            Transcriber::Var(name) => match lookup(bindings, name, indices) {
                Some(Binding::Many(values)) => Some(values.len()),
                _ => None,
            },
            Transcriber::Group(_, inner) | Transcriber::Repeat(inner, _) => repeat_count(inner, bindings, indices),
            _ => None,
        };
        if let Some(found) = found {
            count = Some(count.map_or(found, |count| count.min(found)));
        }
    }
    count
}

fn emit(out: &mut Vec<Tok>, kind: T, text: &str, joint: bool) {
    out.push(Tok {
        kind,
        text: text.to_string(),
        joint,
        adjacent: joint,
    });
}

fn transcribe(
    name: &str,
    transcribers: &[Transcriber],
    input: &Input,
    bindings: &BTreeMap<String, Binding>,
    indices: &mut Vec<usize>,
    crate_path: &str,
    out: &mut Vec<Tok>,
) -> Result<(), ExpandError> {
    for transcriber in transcribers {
        match transcriber {
            Transcriber::Token(token) => out.push(token.clone()),
            Transcriber::Crate => {
                if let Some(name) = crate_path.strip_prefix("::") {
                    emit(out, T::Colon, ":", true);
                    emit(out, T::Colon, ":", false);
                    out.last_mut().expect("colon").adjacent = true;
                    emit(out, T::Ident, name, false);
                } else {
                    emit(out, T::KwCrate, crate_path, false);
                }
            }
            Transcriber::Group(open, inner) => {
                emit(out, *open, text_of(*open), false);
                transcribe(name, inner, input, bindings, indices, crate_path, out)?;
                emit(out, close_of(*open), text_of(close_of(*open)), false);
            }
            Transcriber::Var(var) => match lookup(bindings, var, indices) {
                Some(Binding::One(start, end, fragment)) => {
                    let (start, end) = (*start as usize, *end as usize);
                    let wrap = *fragment == Fragment::Expr
                        && end - start > 1
                        && !(input.tokens.kind[start].is_open() && input.close(start) + 1 == end);
                    if wrap {
                        emit(out, T::OpenParen, INVISIBLE_OPEN_TEXT, false);
                    }
                    for at in start..end {
                        let mut token = input.tok(at);
                        if at + 1 == end {
                            token.joint = false;
                            token.adjacent = false;
                        }
                        out.push(token);
                    }
                    if wrap {
                        emit(out, T::CloseParen, INVISIBLE_CLOSE_TEXT, false);
                    }
                }
                Some(Binding::Many(_)) => {
                    return Err(ExpandError::Transcribe {
                        name: name.to_string(),
                        what: "variable still repeating at this depth",
                    });
                }
                None => {
                    emit(out, T::Dollar, "$", false);
                    emit(out, T::Ident, var, false);
                }
            },
            Transcriber::Repeat(inner, separator) => {
                let count = repeat_count(inner, bindings, indices).ok_or(ExpandError::Transcribe {
                    name: name.to_string(),
                    what: "repetition without a repeating variable",
                })?;
                for index in 0..count {
                    if let Some(separator) = separator.as_ref().filter(|_| index > 0) {
                        let mut separator = separator.clone();
                        separator.joint = false;
                        out.push(separator);
                    }
                    indices.push(index);
                    transcribe(name, inner, input, bindings, indices, crate_path, out)?;
                    indices.pop();
                    if let Some(separator) = separator
                        .as_ref()
                        .filter(|_| index + 1 == count && armed(Canary::SyntaxMacroSeparatorAfterLast))
                    {
                        out.push(separator.clone());
                    }
                }
            }
        }
    }
    Ok(())
}

fn render(tokens: &[Tok], out: &mut String) {
    for (at, token) in tokens.iter().enumerate() {
        if at > 0 && !tokens[at - 1].joint && !tokens[at - 1].adjacent {
            out.push(' ');
        }
        out.push_str(&token.text);
        if matches!(token.kind, T::DocOuterLine | T::DocInnerLine) {
            out.push('\n');
        }
    }
}

fn parents(ast: &Ast, out: &mut Vec<u32>) {
    out.clear();
    out.resize(ast.kind.len(), u32::MAX);
    let mut children = Vec::new();
    for node in (0..ast.kind.len() as u32).rev() {
        ast.children(node, &mut children);
        for &child in &children {
            out[child as usize] = node;
        }
    }
}

struct Invocation {
    node: u32,
    name: String,
    path_lo: u32,
    open: u32,
    close: u32,
    replace_hi: u32,
    statement: bool,
    expression: bool,
}

fn single_ident_path(tokens: &Tokens, lo: u32, bang: u32) -> bool {
    bang == lo + 1 && tokens.kind[lo as usize].is_ident_like()
}

pub struct Expansion {
    pub source: String,
    pub expanded: usize,
    pub passes: usize,
    pub unsupported: Vec<String>,
}

#[derive(Clone, Debug)]
enum Definition {
    Rules(Vec<Rule>),
    Builtin(String),
}

#[derive(Clone, Debug)]
struct LibraryMacro {
    krate: String,
    module: String,
    name: String,
    definition: Definition,
}

#[derive(Clone, Debug, Default)]
pub struct Library {
    macros: Vec<LibraryMacro>,
}

pub const LIBRARY_CRATES: [&str; 3] = ["std", "alloc", "core"];

fn single_rule(stream: &Stream, matcher_open: usize) -> Option<Vec<Rule>> {
    let matcher_close = stream.close(matcher_open);
    let body_open = matcher_close + 1;
    if !stream.tokens.kind[body_open].is_open() {
        return None;
    }
    let body_close = stream.close(body_open);
    let matcher = parse_matcher(stream, matcher_open + 1, matcher_close)?;
    let transcriber = parse_transcriber(stream, body_open + 1, body_close)?;
    Some(vec![Rule { matcher, transcriber }])
}

impl Library {
    pub fn add_source(&mut self, krate: &str, module: &str, source: &str) -> usize {
        let mut tokens = Tokens::default();
        lex(source, Edition::E2024, &mut tokens);
        if !tokens.errors.is_empty() {
            return 0;
        }
        let stream = Stream { source, tokens: &tokens };
        let count = tokens.kind.len() - 1;
        let mut depth = 0i32;
        let mut stack: Vec<usize> = Vec::new();
        let mut added = 0;
        let mut at = 0;
        while at < count {
            let kind = tokens.kind[at];
            if kind.is_open() {
                stack.push(at);
                depth += 1;
            } else if kind.is_close() {
                stack.pop();
                depth -= 1;
                if depth < 0 {
                    return added;
                }
            }
            let rules_form = kind == T::Ident
                && stream.tok(at).text == "macro_rules"
                && at + 3 < count
                && tokens.kind[at + 1] == T::Bang
                && tokens.kind[at + 2].is_ident_like()
                && tokens.kind[at + 3].is_open();
            let macro_form = kind == T::KwMacro && at + 2 < count && tokens.kind[at + 1].is_ident_like() && tokens.kind[at + 2].is_open();
            if !(rules_form || macro_form) || stack.last().is_some_and(|&open| tokens.kind[open] != T::OpenBrace) {
                at += 1;
                continue;
            }
            let mut first = at;
            while first > 0 && matches!(tokens.kind[first - 1], T::KwPub | T::KwCrate) {
                first -= 1;
            }
            if first > 1 && tokens.kind[first - 1] == T::CloseParen {
                let mut back = first - 1;
                while back > 0 && tokens.kind[back] != T::OpenParen {
                    back -= 1;
                }
                if back > 0 && tokens.kind[back - 1] == T::KwPub {
                    first = back - 1;
                }
            }
            let mut attributes = String::new();
            while first > 1 && (tokens.kind[first - 1] == T::CloseBracket || tokens.kind[first - 1].is_doc()) {
                if tokens.kind[first - 1].is_doc() {
                    first -= 1;
                    continue;
                }
                let mut back = first - 1;
                let mut nested = 0i32;
                loop {
                    if tokens.kind[back].is_close() {
                        nested += 1;
                    } else if tokens.kind[back].is_open() {
                        nested -= 1;
                        if nested == 0 {
                            break;
                        }
                    }
                    if back == 0 {
                        break;
                    }
                    back -= 1;
                }
                if back == 0 || tokens.kind[back - 1] != T::Pound {
                    break;
                }
                attributes.push_str(&source[tokens.start[back - 1] as usize..tokens.end[first - 1] as usize]);
                first = back - 1;
            }
            let (name_at, open) = if rules_form { (at + 2, at + 3) } else { (at + 1, at + 2) };
            let name = stream.tok(name_at).text;
            let close = stream.close(open);
            let exported = attributes.contains("macro_export");
            let builtin = attributes.find("rustc_builtin_macro").map(|position| {
                let rest = &attributes[position + "rustc_builtin_macro".len()..];
                match rest.strip_prefix('(') {
                    Some(inner) => inner.split(')').next().unwrap_or("").trim().to_string(),
                    None => name.clone(),
                }
            });
            at = close + 1;
            if rules_form && !exported {
                continue;
            }
            let definition = match builtin {
                Some(builtin) => Definition::Builtin(builtin),
                None => {
                    let rules = if macro_form && tokens.kind[open] == T::OpenParen {
                        single_rule(&stream, open)
                    } else {
                        parse_rules(&stream, open, close)
                    };
                    match rules {
                        Some(rules) => Definition::Rules(rules),
                        None => continue,
                    }
                }
            };
            let module = if exported { String::new() } else { module.to_string() };
            self.macros.push(LibraryMacro {
                krate: krate.to_string(),
                module,
                name,
                definition,
            });
            added += 1;
        }
        added
    }

    fn find(&self, krate: Option<&str>, module: &str, name: &str) -> Option<&LibraryMacro> {
        let exact = |krate: &str, module: &str| {
            self.macros
                .iter()
                .find(|candidate| candidate.krate == krate && candidate.module == module && candidate.name == name)
        };
        if let Some(krate) = krate
            && let Some(found) = exact(krate, module).or_else(|| exact(krate, ""))
        {
            return Some(found);
        }
        LIBRARY_CRATES
            .iter()
            .find_map(|krate| exact(krate, module).or_else(|| exact(krate, "")))
            .or_else(|| {
                self.macros
                    .iter()
                    .find(|candidate| candidate.name == name && krate.is_none_or(|krate| candidate.krate == krate))
            })
            .or_else(|| self.macros.iter().find(|candidate| candidate.name == name))
    }

    pub fn len(&self) -> usize {
        self.macros.len()
    }

    pub fn is_empty(&self) -> bool {
        self.macros.is_empty()
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Options<'a> {
    pub edition: Edition,
    pub file_name: &'a str,
    pub crate_name: &'a str,
    pub cfg: &'a [(&'a str, Option<&'a str>)],
    pub env: Option<&'a [(&'a str, &'a str)]>,
    pub library: Option<&'a Library>,
}

#[derive(Clone, Copy, Debug)]
struct Piece {
    start: usize,
    end: usize,
    origin: usize,
    expanded: bool,
    edition: Edition,
    terminal: bool,
}

fn piece_at(pieces: &[Piece], offset: usize) -> Piece {
    let index = pieces.partition_point(|piece| piece.end <= offset).min(pieces.len() - 1);
    pieces[index]
}

fn origin_of(pieces: &[Piece], offset: usize) -> (usize, Edition) {
    let piece = piece_at(pieces, offset);
    if piece.expanded {
        (piece.origin, piece.edition)
    } else {
        (piece.origin + (offset - piece.start), piece.edition)
    }
}

fn cfg_true(input: &Input, mut at: usize, end: usize, cfg: &[(&str, Option<&str>)]) -> Option<(bool, usize)> {
    let name = input.tok(at);
    if !name.kind.is_ident_like() {
        return None;
    }
    at += 1;
    if at < end && input.tokens.kind[at] == T::OpenParen && matches!(name.text.as_str(), "all" | "any" | "not") {
        let close = input.close(at);
        let mut values = Vec::new();
        let mut inner = at + 1;
        while inner < close {
            let (value, next) = cfg_true(input, inner, close, cfg)?;
            values.push(value);
            inner = next;
            if inner < close && input.tokens.kind[inner] == T::Comma {
                inner += 1;
            }
        }
        let value = match name.text.as_str() {
            "all" => values.iter().all(|&value| value),
            "any" => values.iter().any(|&value| value),
            _ => !*values.first()?,
        };
        return Some((value, close + 1));
    }
    if at < end && input.tokens.kind[at] == T::Eq {
        let literal = input.tok(at + 1);
        let value = crate::builtin::unescape(&literal.text)?;
        return Some((
            cfg.iter()
                .any(|(key, candidate)| *key == name.text && *candidate == Some(value.as_str())),
            at + 2,
        ));
    }
    Some((cfg.iter().any(|(key, candidate)| *key == name.text && candidate.is_none()), at))
}

fn split_commas(input: &Input, end: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut at = 0;
    while at < end {
        let kind = input.tokens.kind[at];
        if kind.is_open() {
            at = input.close(at) + 1;
            continue;
        }
        if kind == T::Comma {
            out.push((start, at));
            start = at + 1;
        }
        at += 1;
    }
    if start < end {
        out.push((start, end));
    }
    out
}

fn input_text(input: &Input, start: usize, end: usize) -> String {
    let mut tokens = Vec::new();
    for at in start..end {
        let mut token = input.tok(at);
        if at + 1 == end {
            token.joint = false;
            token.adjacent = false;
        }
        tokens.push(token);
    }
    let mut out = String::new();
    render(&tokens, &mut out);
    out
}

struct BuiltinContext<'a> {
    line: usize,
    column: usize,
    edition: Edition,
    module_path: String,
    options: &'a Options<'a>,
}

fn builtin(name: &str, input: &Input, context: &BuiltinContext, scratch: &mut Ast) -> Option<String> {
    let end = input.tokens.kind.len() - 1;
    match name {
        "format_args" | "format_args_nl" | "const_format_args" => {
            let parts = split_commas(input, end);
            let (first_start, first_end) = *parts.first()?;
            if first_end != first_start + 1 || !matches!(input.tokens.kind[first_start], T::Str | T::RawStr) {
                return None;
            }
            let template = crate::builtin::unescape(&input.tok(first_start).text)?;
            let pieces = crate::builtin::parse_template(&template)?;
            let mut positional = Vec::new();
            let mut named = Vec::new();
            let mut named_values = Vec::new();
            for &(start, stop) in &parts[1..] {
                if stop > start + 1
                    && input.tokens.kind[start].is_ident_like()
                    && input.tokens.kind[start + 1] == T::Eq
                    && !(stop > start + 2 && input.tokens.kind[start + 2] == T::Eq)
                {
                    named.push(input.tok(start).text);
                    named_values.push(input_text(input, start + 2, stop));
                } else {
                    if !named.is_empty() {
                        return None;
                    }
                    positional.push(input_text(input, start, stop));
                }
            }
            let call = crate::builtin::normalize_format(&pieces, positional.len(), &named, name == "format_args_nl")?;
            let mut out = format!("format_args!({}", crate::builtin::string_literal(&call.template));
            for argument in positional.iter().chain(&named_values).chain(&call.arguments) {
                out.push_str(", ");
                out.push_str(argument);
            }
            out.push(')');
            Some(out)
        }
        "stringify" => {
            let kinds: Vec<T> = input.tokens.kind[..end].to_vec();
            let texts: Vec<&str> = (0..end)
                .map(|at| &input.source[input.tokens.start[at] as usize..input.tokens.end[at] as usize])
                .collect();
            let adjacent: Vec<bool> = (0..end)
                .map(|at| at + 1 < end && input.tokens.end[at] == input.tokens.start[at + 1])
                .collect();
            Some(crate::builtin::string_literal(&crate::builtin::print_tokens(
                &kinds, &texts, &adjacent,
            )))
        }
        "concat" => {
            let mut out = String::new();
            for (start, stop) in split_commas(input, end) {
                let negative = input.tokens.kind[start] == T::Minus;
                let at = if negative { start + 1 } else { start };
                if stop != at + 1 {
                    return None;
                }
                let token = input.tok(at);
                out.push_str(&crate::builtin::concat_piece(token.kind, &token.text, negative)?);
            }
            Some(crate::builtin::string_literal(&out))
        }
        "option_env" | "env" => {
            let parts = split_commas(input, end);
            let (start, stop) = *parts.first()?;
            if stop != start + 1 {
                return None;
            }
            let key = crate::builtin::unescape(&input.tok(start).text)?;
            let value = context
                .options
                .env?
                .iter()
                .find(|(candidate, _)| *candidate == key)
                .map(|(_, value)| *value);
            match (name, value) {
                ("option_env", Some(value)) => Some(format!("::core::option::Option::Some({})", crate::builtin::string_literal(value))),
                ("option_env", None) => Some("::core::option::Option::None::<&'static str>".to_string()),
                (_, Some(value)) => Some(crate::builtin::string_literal(value)),
                _ => None,
            }
        }
        "line" => Some(format!("{}u32", context.line)),
        "column" => Some(format!("{}u32", context.column)),
        "file" => Some(crate::builtin::string_literal(context.options.file_name)),
        "module_path" => Some(crate::builtin::string_literal(&context.module_path)),
        "cfg" => {
            let (value, next) = cfg_true(input, 0, end, context.options.cfg)?;
            (next == end || (next + 1 == end && input.tokens.kind[next] == T::Comma)).then(|| value.to_string())
        }
        "assert" => {
            let condition_end = crate::parse::fragment_end(
                &input.tokens,
                &input.source,
                input.edition,
                0,
                crate::parse::Fragment::Expr,
                scratch,
            )?;
            let condition = input_text(input, 0, condition_end);
            let rest = if condition_end < end && input.tokens.kind[condition_end] == T::Comma {
                condition_end + 1
            } else {
                condition_end
            };
            if rest >= end {
                let mut file = crate::File::default();
                let wrapped = format!("fn f() {{ {condition}; }}");
                lex_with(&wrapped, input.edition, true, &mut file.tokens);
                parse(&file.tokens, &wrapped, input.edition, &mut file.ast);
                if file.ast.error.is_some() {
                    return None;
                }
                let mut stack = vec![file.ast.root()];
                let mut target = None;
                while let Some(node) = stack.pop() {
                    if file.ast.kind[node as usize] == N::StmtSemi || file.ast.kind[node as usize] == N::StmtExpr {
                        let mut kids = Vec::new();
                        file.ast.children(node, &mut kids);
                        target = kids.first().copied();
                        break;
                    }
                    let mut kids = Vec::new();
                    file.ast.children(node, &mut kids);
                    stack.extend(kids);
                }
                let source = format!("fn f() {{ {condition}; }}");
                let mut printer = crate::builtin::Printer {
                    ast: &file.ast,
                    tokens: &file.tokens,
                    source: &source,
                    children: Vec::new(),
                };
                let printed = printer.expr(target?)?;
                if printed.len() > ASSERT_MESSAGE_BYTES_MAX {
                    return None;
                }
                let message = crate::builtin::string_literal(&format!("assertion failed: {printed}"));
                return Some(format!("if !({condition}) {{ ::core::panicking::panic({message}) }}"));
            }
            let panic = if context.edition >= Edition::E2021 {
                "panic_2021"
            } else {
                "panic_2015"
            };
            Some(format!(
                "if !({condition}) {{ ::core::panic::{panic}!({}) }}",
                input_text(input, rest, end)
            ))
        }
        "std_panic" | "core_panic" => {
            let krate = if name == "std_panic" { "std" } else { "core" };
            let panic = if context.edition >= Edition::E2021 {
                "panic_2021"
            } else {
                "panic_2015"
            };
            Some(format!("::{krate}::panic::{panic}!({})", input_text(input, 0, end)))
        }
        "unreachable" => {
            let macro_name = if context.edition >= Edition::E2021 {
                "unreachable_2021"
            } else {
                "unreachable_2015"
            };
            Some(format!("::core::panic::{macro_name}!({})", input_text(input, 0, end)))
        }
        _ => None,
    }
}

pub const ASSERT_MESSAGE_BYTES_MAX: usize = 60;

pub const STANDARD_CRATES: [&str; 3] = ["core", "alloc", "std"];

pub fn module_of(relative: &str) -> String {
    let trimmed = relative.trim_end_matches(".rs");
    let trimmed = trimmed.strip_suffix("/mod").unwrap_or(trimmed);
    if trimmed == "lib" {
        String::new()
    } else {
        trimmed.replace('/', "::")
    }
}

pub const HOST_CFG: [(&str, Option<&str>); 21] = [
    ("debug_assertions", None),
    ("unix", None),
    ("target_os", Some("linux")),
    ("target_family", Some("unix")),
    ("target_arch", Some("x86_64")),
    ("target_pointer_width", Some("64")),
    ("target_endian", Some("little")),
    ("target_env", Some("gnu")),
    ("target_vendor", Some("unknown")),
    ("panic", Some("unwind")),
    ("target_has_atomic", Some("8")),
    ("target_has_atomic", Some("16")),
    ("target_has_atomic", Some("32")),
    ("target_has_atomic", Some("64")),
    ("target_has_atomic", Some("ptr")),
    ("target_feature", Some("fxsr")),
    ("target_feature", Some("sse")),
    ("target_feature", Some("sse2")),
    ("overflow_checks", None),
    ("ub_checks", None),
    ("fmt_debug", Some("full")),
];

pub fn expand(source: &str, edition: Edition) -> Result<Expansion, ExpandError> {
    let options = Options {
        edition,
        file_name: "",
        crate_name: "",
        cfg: &[],
        env: None,
        library: None,
    };
    expand_with(source, &options)
}

pub fn expand_with(source: &str, options: &Options) -> Result<Expansion, ExpandError> {
    let edition = options.edition;
    let original = crate::spans::Positions::new(source);
    let mut text = source.to_string();
    let mut pieces = vec![Piece {
        start: 0,
        end: source.len().max(1),
        origin: 0,
        expanded: false,
        edition,
        terminal: false,
    }];
    let mut tokens = Tokens::default();
    let mut ast = Ast::default();
    let mut scratch = Ast::default();
    let mut parent = Vec::new();
    let mut expanded = 0usize;
    let mut unsupported: Vec<String> = Vec::new();
    for pass in 0..PASSES_MAX {
        lex_with(&text, edition, true, &mut tokens);
        parse(&tokens, &text, edition, &mut ast);
        if let Some(error) = ast.error {
            let offset = tokens.start.get(error.token as usize).copied().unwrap_or(text.len() as u32);
            let near_start = text.floor_char_boundary((offset as usize).saturating_sub(120));
            let near_end = text.ceil_char_boundary((offset as usize + 60).min(text.len()));
            return Err(ExpandError::Parse {
                pass,
                offset,
                what: error.what,
                near: text[near_start..near_end].to_string(),
            });
        }
        parents(&ast, &mut parent);
        if let Some(stripped) = strip_cfg(&text, &tokens, &ast, &parent, options).filter(|_| !options.cfg.is_empty()) {
            let mut next_pieces = Vec::new();
            let mut cursor = 0;
            let mut built = String::with_capacity(text.len());
            for (start, stop, replacement) in &stripped {
                copy_pieces(&pieces, cursor, *start, built.len(), &mut next_pieces);
                built.push_str(&text[cursor..*start]);
                if !replacement.is_empty() {
                    let (root, piece_edition) = origin_of(&pieces, *start);
                    next_pieces.push(Piece {
                        start: built.len(),
                        end: built.len() + replacement.len(),
                        origin: root,
                        expanded: true,
                        edition: piece_edition,
                        terminal: false,
                    });
                    built.push_str(replacement);
                }
                cursor = *stop;
            }
            copy_pieces(&pieces, cursor, text.len(), built.len(), &mut next_pieces);
            built.push_str(&text[cursor..]);
            next_pieces.retain(|piece| piece.end > piece.start);
            if next_pieces.is_empty() {
                next_pieces.push(Piece {
                    start: 0,
                    end: 1,
                    origin: 0,
                    expanded: false,
                    edition,
                    terminal: false,
                });
            }
            text = built;
            pieces = next_pieces;
            continue;
        }
        let stream = Stream {
            source: &text,
            tokens: &tokens,
        };
        let mut macros: Vec<Macro> = Vec::new();
        let mut invocations: Vec<Invocation> = Vec::new();
        for node in 0..ast.kind.len() as u32 {
            let kind = ast.kind[node as usize];
            let (lo, hi) = (ast.lo[node as usize], ast.hi[node as usize]);
            match kind {
                N::ItemMacroRules => {
                    let mut at = crate::spans::skip_outer_attrs(&tokens, lo, hi) as usize;
                    while tokens.kind[at] != T::Bang {
                        at += 1;
                    }
                    let name = stream.tok(at + 1).text;
                    let open = at + 2;
                    let close = stream.close(open);
                    let Some(rules) = parse_rules(&stream, open, close) else { continue };
                    let mut container = parent[node as usize];
                    while container != u32::MAX && !matches!(ast.kind[container as usize], N::Block | N::ItemMod | N::File | N::ItemFn) {
                        container = parent[container as usize];
                    }
                    let mut scope_end = if container == u32::MAX {
                        tokens.kind.len() as u32
                    } else {
                        ast.hi[container as usize]
                    };
                    if container != u32::MAX && ast.kind[container as usize] == N::ItemMod {
                        let attrs = &text[tokens.start[ast.lo[container as usize] as usize] as usize
                            ..tokens.start
                                [crate::spans::skip_outer_attrs(&tokens, ast.lo[container as usize], ast.hi[container as usize]) as usize]
                                as usize];
                        if attrs.contains("macro_use") {
                            let mut outer = parent[container as usize];
                            while outer != u32::MAX && !matches!(ast.kind[outer as usize], N::Block | N::ItemMod | N::File | N::ItemFn) {
                                outer = parent[outer as usize];
                            }
                            scope_end = if outer == u32::MAX {
                                tokens.kind.len() as u32
                            } else {
                                ast.hi[outer as usize]
                            };
                        }
                    }
                    macros.push(Macro {
                        name,
                        rules,
                        defined: hi,
                        scope_end,
                    });
                }
                N::ItemMacCall | N::StmtMac | N::ExprMac | N::PatMac | N::TyMac => {
                    let path_lo = crate::spans::skip_outer_attrs(&tokens, lo, hi);
                    let mut bang = path_lo;
                    while tokens.kind[bang as usize] != T::Bang {
                        bang += 1;
                    }
                    let mut segments = Vec::new();
                    let mut at = path_lo;
                    while at < bang {
                        if tokens.kind[at as usize].is_ident_like() {
                            segments.push(stream.tok(at as usize).text);
                        }
                        at += 1;
                    }
                    if segments.is_empty() || (!single_ident_path(&tokens, path_lo, bang) && options.library.is_none()) {
                        continue;
                    }
                    let open = bang + 1;
                    let close = stream.close(open as usize) as u32;
                    let replace_hi = if matches!(kind, N::ItemMacCall | N::StmtMac) {
                        hi
                    } else {
                        close + 1
                    };
                    invocations.push(Invocation {
                        node,
                        name: segments.join("::"),
                        path_lo: if kind == N::ItemMacCall { lo } else { path_lo },
                        open,
                        close,
                        replace_hi,
                        statement: kind == N::StmtMac,
                        expression: kind == N::ExprMac,
                    });
                }
                _ => {}
            }
        }
        let mut chosen: Vec<(usize, usize, String, Edition, usize, bool)> = Vec::new();
        invocations.sort_by_key(|invocation| (invocation.path_lo, std::cmp::Reverse(invocation.replace_hi)));
        let mut covered_until = 0u32;
        for invocation in &invocations {
            if invocation.path_lo < covered_until {
                continue;
            }
            let segments: Vec<&str> = invocation.name.split("::").collect();
            let name = *segments.last().unwrap_or(&"");
            let local = if segments.len() == 1 || matches!(segments[0], "crate" | "self" | "super") {
                macros
                    .iter()
                    .filter(|definition| {
                        definition.name == name
                            && (segments.len() > 1
                                || (definition.defined <= invocation.path_lo && invocation.path_lo < definition.scope_end))
                    })
                    .max_by_key(|definition| definition.defined)
            } else {
                None
            };
            let library = if local.is_some() {
                None
            } else if segments.len() == 1 {
                options.library.and_then(|library| library.find(None, "", name))
            } else if LIBRARY_CRATES.contains(&segments[0]) {
                options
                    .library
                    .and_then(|library| library.find(Some(segments[0]), &segments[1..segments.len() - 1].join("::"), name))
            } else {
                None
            };
            let (definition, crate_path, definition_edition) = match (local, library) {
                (Some(local), _) => (Definition::Rules(local.rules.clone()), "crate".to_string(), edition),
                (None, Some(found)) => (found.definition.clone(), format!("::{}", found.krate), Edition::E2024),
                (None, None) => continue,
            };
            let start = tokens.start[invocation.path_lo as usize] as usize;
            let here = piece_at(&pieces, start);
            if here.terminal && here.start == start {
                continue;
            }
            let mut arguments = Vec::new();
            for at in invocation.open as usize + 1..invocation.close as usize {
                let token = stream.tok(at);
                if token.kind.is_doc() {
                    desugar_doc(&token, &mut arguments);
                } else {
                    arguments.push(token);
                }
            }
            if let Some(last) = arguments.last_mut() {
                last.joint = false;
                last.adjacent = false;
            }
            let mut rendered_arguments = String::new();
            render(&arguments, &mut rendered_arguments);
            let mut input = Input {
                source: rendered_arguments,
                tokens: Tokens::default(),
                edition,
            };
            lex_with(&input.source, edition, true, &mut input.tokens);
            let end = input.tokens.kind.len() - 1;
            let (root, here_edition) = origin_of(&pieces, start);
            let mut terminal = false;
            let mut rendered = String::new();
            match &definition {
                Definition::Rules(rules) => {
                    let mut output = Vec::new();
                    let mut matched = false;
                    for rule in rules {
                        let mut bindings = BTreeMap::new();
                        if match_seq(&rule.matcher, &input, 0, end, &mut bindings, &mut scratch) == Some(end) {
                            transcribe(
                                name,
                                &rule.transcriber,
                                &input,
                                &bindings,
                                &mut Vec::new(),
                                &crate_path,
                                &mut output,
                            )?;
                            matched = true;
                            break;
                        }
                    }
                    if !matched {
                        return Err(ExpandError::NoRule {
                            name: invocation.name.clone(),
                            offset: tokens.start[invocation.path_lo as usize],
                        });
                    }
                    let wrap = invocation.expression && output.len() > 1;
                    if wrap {
                        rendered.push(INVISIBLE_OPEN);
                    }
                    render(&output, &mut rendered);
                    if wrap {
                        rendered.push(INVISIBLE_CLOSE);
                    }
                }
                Definition::Builtin(builtin_name) => {
                    let (line, column) = original.line_col(source, root.min(source.len()) as u32);
                    let mut module_path = vec![options.crate_name.to_string()];
                    let mut up = parent[invocation.node as usize];
                    let mut modules = Vec::new();
                    while up != u32::MAX {
                        if ast.kind[up as usize] == N::ItemMod {
                            let body = crate::spans::skip_outer_attrs(&tokens, ast.lo[up as usize], ast.hi[up as usize]);
                            let mut name_at = body;
                            while tokens.kind[name_at as usize] != T::KwMod {
                                name_at += 1;
                            }
                            modules.push(stream.tok(name_at as usize + 1).text);
                        }
                        up = parent[up as usize];
                    }
                    modules.reverse();
                    module_path.extend(modules);
                    let context = BuiltinContext {
                        line: line as usize,
                        column: column as usize,
                        edition: here_edition,
                        module_path: module_path.join("::"),
                        options,
                    };
                    match builtin(builtin_name, &input, &context, &mut scratch) {
                        Some(text) => {
                            terminal = text.starts_with("format_args!");
                            rendered = match text.strip_prefix("format_args!") {
                                Some(rest) => format!("{FORMAT_ARGS_CALL}{rest}"),
                                None => text,
                            };
                        }
                        None => {
                            unsupported.push(format!("{builtin_name}! at byte {start}"));
                            let stop = tokens.end[invocation.replace_hi as usize - 1] as usize;
                            chosen.push((start, stop, text[start..stop].to_string(), here_edition, root, true));
                            covered_until = invocation.replace_hi;
                            continue;
                        }
                    }
                    if invocation.expression && !terminal && !rendered.starts_with(['(', '"', '{']) && rendered.contains(' ') {
                        rendered = format!("{INVISIBLE_OPEN}{rendered}{INVISIBLE_CLOSE}");
                    }
                }
            }
            let had_semi = invocation.statement && tokens.kind[invocation.replace_hi as usize - 1] == T::Semi;
            if had_semi && needs_semicolon(&rendered, edition) {
                rendered.push(';');
            }
            let stop = tokens.end[invocation.replace_hi as usize - 1] as usize;
            let next_edition = if matches!(definition, Definition::Builtin(_)) {
                here_edition
            } else {
                definition_edition
            };
            chosen.push((start, stop, rendered, next_edition, root, terminal));
            covered_until = invocation.replace_hi;
        }
        if chosen.is_empty() {
            return Ok(Expansion {
                source: finalize(&text, edition),
                expanded,
                passes: pass,
                unsupported,
            });
        }
        expanded += chosen.len();
        let mut next = String::with_capacity(text.len());
        let mut next_pieces: Vec<Piece> = Vec::new();
        let mut at = 0;
        let push_verbatim = |from: usize, to: usize, next: &mut String, next_pieces: &mut Vec<Piece>| {
            let mut cursor = from;
            while cursor < to {
                let piece = piece_at(&pieces, cursor);
                let stop = piece.end.min(to);
                let origin = if piece.expanded {
                    piece.origin
                } else {
                    piece.origin + (cursor - piece.start)
                };
                next_pieces.push(Piece {
                    start: next.len(),
                    end: next.len() + (stop - cursor),
                    origin,
                    expanded: piece.expanded,
                    edition: piece.edition,
                    terminal: piece.terminal && cursor == piece.start,
                });
                next.push_str(&text[cursor..stop]);
                cursor = stop;
            }
        };
        for (start, stop, rendered, piece_edition, root, terminal) in &chosen {
            push_verbatim(at, *start, &mut next, &mut next_pieces);
            next_pieces.push(Piece {
                start: next.len(),
                end: next.len() + rendered.len(),
                origin: *root,
                expanded: true,
                edition: *piece_edition,
                terminal: *terminal,
            });
            next.push_str(rendered);
            at = *stop;
        }
        push_verbatim(at, text.len(), &mut next, &mut next_pieces);
        next_pieces.retain(|piece| piece.end > piece.start);
        if next_pieces.is_empty() {
            next_pieces.push(Piece {
                start: 0,
                end: 1,
                origin: 0,
                expanded: false,
                edition,
                terminal: false,
            });
        }
        if next.len() > EXPANSION_BYTES_MAX {
            return Err(ExpandError::TooLarge);
        }
        text = next;
        pieces = next_pieces;
    }
    Ok(Expansion {
        source: finalize(&text, edition),
        expanded,
        passes: PASSES_MAX,
        unsupported,
    })
}

fn copy_pieces(pieces: &[Piece], from: usize, to: usize, base: usize, out: &mut Vec<Piece>) {
    let mut cursor = from;
    while cursor < to {
        let piece = piece_at(pieces, cursor);
        let stop = piece.end.min(to);
        let origin = if piece.expanded {
            piece.origin
        } else {
            piece.origin + (cursor - piece.start)
        };
        out.push(Piece {
            start: base + (cursor - from),
            end: base + (stop - from),
            origin,
            expanded: piece.expanded,
            edition: piece.edition,
            terminal: piece.terminal && cursor == piece.start,
        });
        cursor = stop;
    }
}

fn strip_cfg(text: &str, tokens: &Tokens, ast: &Ast, parent: &[u32], options: &Options) -> Option<Vec<(usize, usize, String)>> {
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let stream = Stream { source: text, tokens };
    for node in 0..ast.kind.len() {
        if ast.kind[node] != N::Attr {
            continue;
        }
        let (lo, hi) = (ast.lo[node] as usize, ast.hi[node] as usize);
        if hi < lo + 4 || tokens.kind[lo + 1] != T::OpenBracket {
            continue;
        }
        let name = stream.tok(lo + 2).text;
        if (name != "cfg" && name != "cfg_attr") || tokens.kind[lo + 3] != T::OpenParen {
            continue;
        }
        let open = lo + 3;
        let close = stream.close(open);
        let mut input = Input {
            source: String::new(),
            tokens: Tokens::default(),
            edition: options.edition,
        };
        let mut arguments = Vec::new();
        for at in open + 1..close {
            arguments.push(stream.tok(at));
        }
        if let Some(last) = arguments.last_mut() {
            last.joint = false;
            last.adjacent = false;
        }
        render(&arguments, &mut input.source);
        lex_with(&input.source, options.edition, true, &mut input.tokens);
        let end = input.tokens.kind.len() - 1;
        let (value, next) = cfg_true(&input, 0, end, options.cfg)?;
        let attribute_start = tokens.start[lo] as usize;
        let attribute_stop = tokens.end[hi - 1] as usize;
        if name == "cfg_attr" {
            if next >= end || input.tokens.kind[next] != T::Comma {
                return None;
            }
            let replacement = if value {
                split_commas(&input, end)
                    .iter()
                    .skip(1)
                    .map(|&(start, stop)| format!("#[{}]", input_text(&input, start, stop)))
                    .collect::<Vec<_>>()
                    .join(" ")
            } else {
                String::new()
            };
            edits.push((attribute_start, attribute_stop, replacement));
            continue;
        }
        if next != end {
            return None;
        }
        if value {
            edits.push((attribute_start, attribute_stop, String::new()));
            continue;
        }
        let owner = parent[node];
        if owner == u32::MAX {
            continue;
        }
        let owner_hi = ast.hi[owner as usize] as usize;
        let mut stop = tokens.end[owner_hi - 1] as usize;
        if owner_hi < tokens.kind.len() - 1
            && tokens.kind[owner_hi] == T::Comma
            && !matches!(
                ast.kind[owner as usize],
                N::StmtLet | N::StmtSemi | N::StmtExpr | N::StmtItem | N::StmtMac
            )
            && ast.kind[owner as usize].category() != crate::ast::Category::Item
        {
            stop = tokens.end[owner_hi] as usize;
        }
        edits.push((tokens.start[ast.lo[owner as usize] as usize] as usize, stop, String::new()));
    }
    if edits.is_empty() {
        return None;
    }
    edits.sort_by_key(|edit| (edit.0, std::cmp::Reverse(edit.1)));
    let mut merged: Vec<(usize, usize, String)> = Vec::new();
    for edit in edits {
        if merged.last().is_some_and(|last| edit.0 < last.1) {
            continue;
        }
        merged.push(edit);
    }
    Some(merged)
}

fn needs_semicolon(rendered: &str, edition: Edition) -> bool {
    let wrapped = format!("fn f() {{ {rendered} }}");
    let mut file = crate::File::default();
    lex_with(&wrapped, edition, true, &mut file.tokens);
    parse(&file.tokens, &wrapped, edition, &mut file.ast);
    if file.ast.error.is_some() || file.ast.kind.is_empty() {
        return !rendered.ends_with(';');
    }
    let ast = &file.ast;
    let mut children = Vec::new();
    let mut node = ast.root();
    for kind in [N::ItemFn, N::Block] {
        ast.children(node, &mut children);
        match children.iter().copied().find(|&child| ast.kind[child as usize] == kind) {
            Some(child) => node = child,
            None => return !rendered.ends_with(';'),
        }
    }
    ast.children(node, &mut children);
    match children.last().map(|&last| ast.kind[last as usize]) {
        Some(N::StmtExpr) => true,
        Some(N::StmtMac) => !rendered.ends_with(';'),
        _ => false,
    }
}

fn finalize(text: &str, edition: Edition) -> String {
    let mut tokens = Tokens::default();
    lex_with(text, edition, true, &mut tokens);
    let mut out = String::with_capacity(text.len());
    let mut at = 0;
    for index in 0..tokens.kind.len() - 1 {
        let (start, end) = (tokens.start[index] as usize, tokens.end[index] as usize);
        let token = &text[start..end];
        let replacement = if token == FORMAT_ARGS_CALL {
            "format_args!"
        } else if token == INVISIBLE_OPEN_TEXT {
            "("
        } else if token == INVISIBLE_CLOSE_TEXT {
            ")"
        } else {
            continue;
        };
        out.push_str(&text[at..start]);
        out.push_str(replacement);
        at = end;
    }
    out.push_str(&text[at..]);
    out
}

pub fn comparable_tokens(source: &str, edition: Edition) -> Vec<(T, String)> {
    let mut tokens = Tokens::default();
    lex(source, edition, &mut tokens);
    let count = tokens.kind.len() - 1;
    let text = |at: usize| &source[tokens.start[at] as usize..tokens.end[at] as usize];
    let close = |open: usize| {
        let mut depth = 0i32;
        let mut at = open;
        while at < count {
            if tokens.kind[at].is_open() {
                depth += 1;
            } else if tokens.kind[at].is_close() {
                depth -= 1;
                if depth == 0 {
                    return at;
                }
            }
            at += 1;
        }
        count
    };
    let mut out: Vec<(T, String)> = Vec::new();
    let mut at = 0;
    while at < count {
        let kind = tokens.kind[at];
        if kind == T::Pound
            && at + 2 < count
            && tokens.kind[at + 1] == T::OpenBracket
            && matches!(text(at + 2), "derive" | "automatically_derived")
        {
            let attribute_end = close(at + 1);
            if text(at + 2) == "automatically_derived" {
                let mut body = attribute_end + 1;
                while body < count && tokens.kind[body] != T::OpenBrace {
                    body += 1;
                }
                at = close(body) + 1;
            } else {
                at = attribute_end + 1;
            }
            continue;
        }
        at += 1;
        if (kind.is_close() || kind == T::OpenBrace) && out.last().is_some_and(|(last, _)| *last == T::Comma) {
            out.pop();
        }
        if matches!(kind, T::OpenParen | T::CloseParen) {
            continue;
        }
        if kind == T::Comma && out.last().is_some_and(|(last, _)| *last == T::CloseBrace) {
            continue;
        }
        out.push((kind, text(at - 1).to_string()));
    }
    out
}

pub fn strip_expanded_header(text: &str) -> String {
    text.lines()
        .filter(|line| {
            !matches!(
                line.trim(),
                "#![feature(prelude_import)]" | "#[prelude_import]" | "#[macro_use]" | "extern crate std;"
            ) && !line.trim().starts_with("use std::prelude::rust_")
        })
        .collect::<Vec<_>>()
        .join("\n")
}
