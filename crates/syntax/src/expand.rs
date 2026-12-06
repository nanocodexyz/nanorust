use crate::ast::{Ast, N};
use crate::lex::{Tokens, lex};
use crate::parse::{Fragment, fragment_end, parse};
use crate::token::{Edition, T};
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeMap;

pub const PASSES_MAX: usize = 128;
pub const EXPANSION_BYTES_MAX: usize = 64 << 20;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExpandError {
    Parse { pass: usize, offset: u32, what: &'static str },
    NoRule { name: String, offset: u32 },
    Transcribe { name: String, what: &'static str },
    TooLarge,
}

#[derive(Clone, Debug)]
struct Tok {
    kind: T,
    text: String,
    joint: bool,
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
        Tok {
            kind,
            text: self.source[self.tokens.start[at] as usize..self.tokens.end[at] as usize].to_string(),
            joint,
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
        if at < close && kinds[at] == T::Semi {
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
    });
}

fn transcribe(
    name: &str,
    transcribers: &[Transcriber],
    input: &Input,
    bindings: &BTreeMap<String, Binding>,
    indices: &mut Vec<usize>,
    out: &mut Vec<Tok>,
) -> Result<(), ExpandError> {
    for transcriber in transcribers {
        match transcriber {
            Transcriber::Token(token) => out.push(token.clone()),
            Transcriber::Crate => emit(out, T::KwCrate, "crate", false),
            Transcriber::Group(open, inner) => {
                emit(out, *open, text_of(*open), false);
                transcribe(name, inner, input, bindings, indices, out)?;
                emit(out, close_of(*open), text_of(close_of(*open)), false);
            }
            Transcriber::Var(var) => match lookup(bindings, var, indices) {
                Some(Binding::One(start, end, fragment)) => {
                    let (start, end) = (*start as usize, *end as usize);
                    let wrap = *fragment == Fragment::Expr
                        && end - start > 1
                        && !(input.tokens.kind[start].is_open() && input.close(start) + 1 == end);
                    if wrap {
                        emit(out, T::OpenParen, "(", false);
                    }
                    for at in start..end {
                        let mut token = input.tok(at);
                        if at + 1 == end {
                            token.joint = false;
                        }
                        out.push(token);
                    }
                    if wrap {
                        emit(out, T::CloseParen, ")", false);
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
                    transcribe(name, inner, input, bindings, indices, out)?;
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
        if at > 0 && !tokens[at - 1].joint {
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
}

pub fn expand(source: &str, edition: Edition) -> Result<Expansion, ExpandError> {
    let mut text = source.to_string();
    let mut tokens = Tokens::default();
    let mut ast = Ast::default();
    let mut scratch = Ast::default();
    let mut parent = Vec::new();
    let mut expanded = 0usize;
    for pass in 0..PASSES_MAX {
        lex(&text, edition, &mut tokens);
        parse(&tokens, &text, edition, &mut ast);
        if let Some(error) = ast.error {
            let offset = tokens.start.get(error.token as usize).copied().unwrap_or(text.len() as u32);
            return Err(ExpandError::Parse {
                pass,
                offset,
                what: error.what,
            });
        }
        parents(&ast, &mut parent);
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
                    if !single_ident_path(&tokens, path_lo, bang) {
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
                        name: stream.tok(path_lo as usize).text,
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
        let mut chosen: Vec<(usize, usize, String)> = Vec::new();
        invocations.sort_by_key(|invocation| (invocation.path_lo, std::cmp::Reverse(invocation.replace_hi)));
        let mut covered_until = 0u32;
        for invocation in &invocations {
            if invocation.path_lo < covered_until {
                continue;
            }
            let found = macros
                .iter()
                .filter(|definition| {
                    definition.name == invocation.name
                        && definition.defined <= invocation.path_lo
                        && invocation.path_lo < definition.scope_end
                })
                .max_by_key(|definition| definition.defined);
            let Some(definition) = found else { continue };
            let _ = invocation.node;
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
            }
            let mut rendered_arguments = String::new();
            render(&arguments, &mut rendered_arguments);
            let mut input = Input {
                source: rendered_arguments,
                tokens: Tokens::default(),
                edition,
            };
            lex(&input.source, edition, &mut input.tokens);
            let end = input.tokens.kind.len() - 1;
            let mut output = Vec::new();
            let mut matched = false;
            for rule in &definition.rules {
                let mut bindings = BTreeMap::new();
                if match_seq(&rule.matcher, &input, 0, end, &mut bindings, &mut scratch) == Some(end) {
                    transcribe(&definition.name, &rule.transcriber, &input, &bindings, &mut Vec::new(), &mut output)?;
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
            let mut rendered = String::new();
            let wrap = invocation.expression && output.len() > 1;
            if wrap {
                rendered.push('(');
            }
            render(&output, &mut rendered);
            if wrap {
                rendered.push(')');
            }
            let had_semi = invocation.statement && tokens.kind[invocation.replace_hi as usize - 1] == T::Semi;
            if had_semi && !(rendered.ends_with(';') || rendered.ends_with('}')) {
                rendered.push(';');
            }
            let start = tokens.start[invocation.path_lo as usize] as usize;
            let stop = tokens.end[invocation.replace_hi as usize - 1] as usize;
            chosen.push((start, stop, rendered));
            covered_until = invocation.replace_hi;
        }
        if chosen.is_empty() {
            return Ok(Expansion {
                source: text,
                expanded,
                passes: pass,
            });
        }
        expanded += chosen.len();
        let mut next = String::with_capacity(text.len());
        let mut at = 0;
        for (start, stop, rendered) in &chosen {
            next.push_str(&text[at..*start]);
            next.push_str(rendered);
            at = *stop;
        }
        next.push_str(&text[at..]);
        if next.len() > EXPANSION_BYTES_MAX {
            return Err(ExpandError::TooLarge);
        }
        text = next;
    }
    Ok(Expansion {
        source: text,
        expanded,
        passes: PASSES_MAX,
    })
}

pub fn comparable_tokens(source: &str, edition: Edition) -> Vec<(T, String)> {
    let mut tokens = Tokens::default();
    lex(source, edition, &mut tokens);
    let mut out: Vec<(T, String)> = Vec::new();
    for at in 0..tokens.kind.len() - 1 {
        let kind = tokens.kind[at];
        if matches!(kind, T::OpenParen | T::CloseParen) {
            continue;
        }
        if kind.is_close() && out.last().is_some_and(|(last, _)| *last == T::Comma) {
            out.pop();
        }
        out.push((kind, source[tokens.start[at] as usize..tokens.end[at] as usize].to_string()));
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
