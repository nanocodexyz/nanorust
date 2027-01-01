use crate::ast::{Ast, N};
use crate::lex::{Tokens, lex, lex_with};
use crate::parse::{Fragment, fragment_end, glued_len, parse};
use crate::token::{Edition, T};
use nanorust_index::DenseBitSet;
use nanorust_sim_core::{Canary, armed};
use std::collections::{BTreeMap, BTreeSet};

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
    origin: u32,
    ctxt: u32,
}

#[derive(Clone, Debug)]
enum Matcher {
    Token(Tok),
    Group(T, Vec<Matcher>),
    Var(String, Fragment),
    Repeat(Vec<Matcher>, Vec<Tok>, u8),
}

#[derive(Clone, Debug)]
enum Transcriber {
    Token(Tok),
    Group(T, Vec<Transcriber>),
    Var(String),
    Repeat(Vec<Transcriber>, Vec<Tok>),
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
    origins: &'a [(u32, u32)],
}

fn is_compound_punct(tokens: &Tokens, at: usize) -> bool {
    let next = at + 1;
    if next >= tokens.kind.len() || tokens.end[at] != tokens.start[next] {
        return false;
    }
    let a = tokens.kind[at];
    let b = tokens.kind[next];
    if matches!(
        (a, b),
        (T::Colon, T::Colon)
            | (T::Minus, T::Gt)
            | (T::Eq, T::Gt)
            | (T::Eq, T::Eq)
            | (T::Bang, T::Eq)
            | (T::Lt, T::Eq)
            | (T::Gt, T::Eq)
            | (T::And, T::And)
            | (T::Or, T::Or)
            | (T::Plus, T::Eq)
            | (T::Minus, T::Eq)
            | (T::Star, T::Eq)
            | (T::Slash, T::Eq)
            | (T::Percent, T::Eq)
            | (T::Caret, T::Eq)
            | (T::And, T::Eq)
            | (T::Or, T::Eq)
            | (T::Lt, T::Lt)
            | (T::Gt, T::Gt)
            | (T::Dot, T::Dot)
            | (T::Lt, T::Minus)
    ) {
        return true;
    }
    a == T::Dot && b == T::Eq && at > 0 && tokens.kind[at - 1] == T::Dot && tokens.end[at - 1] == tokens.start[at]
}

impl Stream<'_> {
    fn tok(&self, at: usize) -> Tok {
        let kind = self.tokens.kind[at];
        let next = at + 1;
        let joint = is_compound_punct(self.tokens, at);
        let adjacent = next < self.tokens.kind.len()
            && self.tokens.kind[next] != T::Dollar
            && self.tokens.kind[next] != T::Eof
            && self.tokens.end[at] == self.tokens.start[next];
        let (origin, ctxt) = self.origins.get(at).copied().unwrap_or((MACRO_ORIGIN, 0));
        Tok {
            kind,
            text: self.source[self.tokens.start[at] as usize..self.tokens.end[at] as usize].to_string(),
            joint,
            adjacent,
            origin,
            ctxt,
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

fn repetition_suffix(stream: &Stream, start: usize, end: usize) -> Option<(Vec<Tok>, usize)> {
    let operator = |at: usize| at < end && matches!(stream.tokens.kind[at], T::Star | T::Plus | T::Question);
    if operator(start) {
        return Some((Vec::new(), start));
    }
    if start >= end {
        return None;
    }
    let at = start + glued_len(stream.tokens, start);
    if !operator(at) {
        return None;
    }
    let mut separator: Vec<_> = (start..at).map(|i| stream.tok(i)).collect();
    let last = separator.last_mut()?;
    last.joint = false;
    last.adjacent = false;
    Some((separator, at))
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
                let (separator, after) = repetition_suffix(stream, close + 1, end)?;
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
                let (separator, after) = repetition_suffix(stream, close + 1, end)?;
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
    origins: Vec<(u32, u32)>,
}

impl Input {
    fn stream(&self) -> Stream<'_> {
        Stream {
            source: &self.source,
            tokens: &self.tokens,
            origins: &self.origins,
        }
    }

    fn tok(&self, at: usize) -> Tok {
        self.stream().tok(at)
    }

    fn close(&self, open: usize) -> usize {
        self.stream().close(open)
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
        origin: MACRO_ORIGIN,
        ctxt: 0,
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
                if at >= end && *fragment != Fragment::Vis {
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
                    if !iterations.is_empty() && !separator.is_empty() {
                        if attempt + separator.len() > end
                            || glued_len(&input.tokens, attempt) != separator.len()
                            || separator.iter().enumerate().any(|(i, token)| !same(token, &input.tok(attempt + i)))
                        {
                            break;
                        }
                        attempt += separator.len();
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

fn qualify_inner_macros(body: &mut Vec<Transcriber>) {
    let tokens = std::mem::take(body);
    for (i, item) in tokens.iter().enumerate() {
        if matches!(item, Transcriber::Token(t) if t.kind.is_ident_like())
            && matches!(tokens.get(i + 1), Some(Transcriber::Token(t)) if t.kind == T::Bang)
            && matches!(tokens.get(i + 2), Some(Transcriber::Group(..)))
            && !(i >= 2
                && matches!(&tokens[i - 1], Transcriber::Token(t) if t.kind == T::Colon)
                && matches!(&tokens[i - 2], Transcriber::Token(t) if t.kind == T::Colon))
        {
            body.push(Transcriber::Crate);
            let mut path = Vec::new();
            emit(&mut path, T::Colon, ":", true);
            emit(&mut path, T::Colon, ":", false);
            body.extend(path.into_iter().map(Transcriber::Token));
        }
        let mut item = item.clone();
        if let Transcriber::Group(_, inner) | Transcriber::Repeat(inner, _) = &mut item {
            qualify_inner_macros(inner);
        }
        body.push(item);
    }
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
        origin: MACRO_ORIGIN,
        ctxt: 0,
    });
}

fn is_block_expr(tokens: &Tokens, start: usize, end: usize) -> bool {
    if start >= end || tokens.kind[end - 1] != T::CloseBrace {
        return false;
    }
    let first = tokens.kind[start];
    if !matches!(first, T::OpenBrace | T::KwIf | T::KwMatch | T::KwLoop | T::KwWhile | T::KwFor) {
        return false;
    }
    let mut at = start;
    let mut seen_brace = false;
    while at < end {
        let k = tokens.kind[at];
        if k.is_open() {
            let mut depth = 0u32;
            while at < end {
                if tokens.kind[at].is_open() {
                    depth += 1;
                } else if tokens.kind[at].is_close() {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                at += 1;
            }
            if at >= end {
                return false;
            }
            if k == T::OpenBrace {
                seen_brace = true;
                if at + 1 == end {
                    return true;
                }
                if first != T::KwIf || tokens.kind[at + 1] != T::KwElse {
                    return false;
                }
            }
        } else if seen_brace && first == T::KwIf && k == T::KwElse {
            seen_brace = false;
        }
        at += 1;
    }
    false
}

fn stmt_needs_semi(tokens: &Tokens, start: usize, end: usize) -> bool {
    if start >= end || tokens.kind[end - 1] == T::Semi {
        return false;
    }
    let mut head = start;
    while head < end {
        if tokens.kind[head].is_doc() {
            head += 1;
        } else if tokens.kind[head] == T::Pound && head + 1 < end && tokens.kind[head + 1] == T::OpenBracket {
            let mut depth = 0u32;
            head += 1;
            while head < end {
                if tokens.kind[head].is_open() {
                    depth += 1;
                } else if tokens.kind[head].is_close() {
                    depth -= 1;
                    if depth == 0 {
                        head += 1;
                        break;
                    }
                }
                head += 1;
            }
        } else {
            break;
        }
    }
    if head >= end {
        return false;
    }
    if tokens.kind[head] == T::KwSuper && head + 1 < end && tokens.kind[head + 1] == T::KwLet {
        return true;
    }
    if tokens.kind[head] == T::KwLet {
        return true;
    }
    tokens.kind[end - 1] != T::CloseBrace && tokens.kind.get(end) == Some(&T::Semi)
}

fn transcribe(
    name: &str,
    transcribers: &[Transcriber],
    input: &Input,
    bindings: &BTreeMap<String, Binding>,
    indices: &mut Vec<usize>,
    crate_path: Option<&str>,
    out: &mut Vec<Tok>,
) -> Result<(), ExpandError> {
    for (pos, transcriber) in transcribers.iter().enumerate() {
        match transcriber {
            Transcriber::Token(token) => {
                let mut token = token.clone();
                if token.origin != MACRO_ORIGIN {
                    token.ctxt = BODY_CONTEXT;
                }
                out.push(token);
            }
            Transcriber::Crate => {
                let Some(crate_path) = crate_path else {
                    emit(out, T::Dollar, "$", false);
                    emit(out, T::KwCrate, "crate", false);
                    continue;
                };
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
                let nested_definition = matches!(&transcribers[..pos],
                    [.., Transcriber::Token(keyword), Transcriber::Token(bang), _]
                        if keyword.text == "macro_rules" && bang.kind == T::Bang);
                let crate_path = if nested_definition && crate_path == Some("crate") {
                    None
                } else {
                    crate_path
                };
                transcribe(name, inner, input, bindings, indices, crate_path, out)?;
                emit(out, close_of(*open), text_of(close_of(*open)), false);
            }
            Transcriber::Var(var) => match lookup(bindings, var, indices) {
                Some(Binding::One(start, end, fragment)) => {
                    let (start, end) = (*start as usize, *end as usize);
                    let next_is_lt = matches!(transcribers.get(pos + 1), Some(Transcriber::Token(t)) if t.kind == T::Lt);
                    let already_grouped = input.tokens.kind[start].is_open() && input.close(start) + 1 == end;
                    let wrap =
                        (*fragment == Fragment::Expr && end - start > 1 && !already_grouped && !is_block_expr(&input.tokens, start, end))
                            || (*fragment == Fragment::Ty && next_is_lt && !already_grouped);
                    if wrap {
                        emit(out, T::OpenParen, INVISIBLE_OPEN_TEXT, false);
                    }
                    for at in start..end {
                        let mut token = input.tok(at);
                        if at + 1 == end {
                            token.joint = false;
                            token.adjacent = false;
                        }
                        if armed(Canary::SyntaxOriginShiftsFragments) && token.origin != MACRO_ORIGIN {
                            token.origin += 1;
                        }
                        out.push(token);
                    }
                    if wrap {
                        emit(out, T::CloseParen, INVISIBLE_CLOSE_TEXT, false);
                    }
                    if *fragment == Fragment::Stmt
                        && stmt_needs_semi(&input.tokens, start, end)
                        && !matches!(transcribers.get(pos + 1), Some(Transcriber::Token(t)) if t.kind == T::Semi)
                    {
                        emit(out, T::Semi, ";", false);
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
                    if index > 0 {
                        out.extend_from_slice(separator);
                    }
                    indices.push(index);
                    transcribe(name, inner, input, bindings, indices, crate_path, out)?;
                    indices.pop();
                    if index + 1 == count && !separator.is_empty() && armed(Canary::SyntaxMacroSeparatorAfterLast) {
                        out.extend_from_slice(separator);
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
    asm_input: bool,
    leading_colon: bool,
}

fn eager_input_macros(stream: &Stream, node: u32, mut at: usize, end: usize, out: &mut Vec<Invocation>) {
    let kinds = &stream.tokens.kind;
    while at + 2 < end {
        if !kinds[at].is_ident_like() || kinds[at + 1] != T::Bang || !kinds[at + 2].is_open() {
            at += 1;
            continue;
        }
        let open = at + 2;
        let close = stream.close(open);
        let name = stream.tok(at).text;
        if name == "concat" && kinds[open + 1..close].contains(&T::Bang) {
            at = open + 1;
            continue;
        }
        out.push(Invocation {
            node,
            name,
            path_lo: at as u32,
            open: open as u32,
            close: close as u32,
            replace_hi: (close + 1) as u32,
            statement: false,
            expression: false,
            asm_input: true,
            leading_colon: false,
        });
        at = close + 1;
    }
}

fn single_ident_path(tokens: &Tokens, lo: u32, bang: u32) -> bool {
    bang == lo + 1 && tokens.kind[lo as usize].is_ident_like()
}

pub struct Expansion {
    pub source: String,
    pub expanded: usize,
    pub passes: usize,
    pub unsupported: Vec<String>,
    pub origins: Vec<u32>,
    pub contexts: Vec<u32>,
    pub context_info: Vec<Context>,
    pub origins_exact: bool,
}

#[derive(Clone, Debug)]
enum Definition {
    Rules(Vec<Rule>),
    Builtin(String),
}

fn is_hex_decoder(definition: &Definition) -> bool {
    let Definition::Rules(rules) = definition else { return false };
    let [rule] = rules.as_slice() else { return false };
    let [Matcher::Repeat(fields, separator, b'*')] = rule.matcher.as_slice() else {
        return false;
    };
    if !separator.is_empty() || !matches!(fields.as_slice(), [Matcher::Var(_, Fragment::Literal)]) {
        return false;
    }
    let [Transcriber::Token(keyword), Transcriber::Group(T::OpenBrace, body)] = rule.transcriber.as_slice() else {
        return false;
    };
    keyword.kind == T::KwConst
        && body
            .iter()
            .any(|item| matches!(item, Transcriber::Token(tok) if tok.text == "decode"))
}

#[derive(Clone, Debug)]
struct LibraryMacro {
    id: usize,
    krate: String,
    module: String,
    name: String,
    definition: Definition,
    edition: Edition,
    exported: bool,
}

#[derive(Clone, Debug)]
struct MacroImport {
    alias: String,
    target: Vec<String>,
    public: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Library {
    macros: Vec<LibraryMacro>,
    by_name: BTreeMap<String, Vec<usize>>,
    macro_prelude: BTreeMap<String, usize>,
    reexports: BTreeMap<String, BTreeMap<String, usize>>,
    crate_reexports: BTreeMap<(String, String), Vec<MacroImport>>,
    crate_reexport_names: BTreeSet<String>,
    modules: BTreeMap<String, String>,
    module_visibility: BTreeMap<String, bool>,
    imports: BTreeMap<String, Vec<MacroImport>>,
    aliases: BTreeSet<String>,
    crates: BTreeSet<String>,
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

fn in_module(from: &str, module: &str) -> bool {
    module.is_empty() || from == module || from.strip_prefix(module).is_some_and(|tail| tail.starts_with("::"))
}

fn use_keyword_offset(kinds: &[T]) -> Option<usize> {
    match kinds {
        [T::KwUse, ..] => Some(0),
        [T::KwPub, T::KwUse, ..] => Some(1),
        [T::KwPub, T::OpenParen, ..] => {
            let mut depth = 0u32;
            for (idx, &k) in kinds.iter().enumerate().skip(1) {
                if k.is_open() {
                    depth += 1;
                } else if k.is_close() {
                    depth -= 1;
                    if depth == 0 {
                        return (kinds.get(idx + 1) == Some(&T::KwUse)).then_some(idx + 1);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

impl Library {
    pub fn add_source(&mut self, krate: &str, module: &str, source: &str) -> usize {
        self.add_source_edition(krate, module, source, Edition::E2024)
    }

    pub fn add_source_edition(&mut self, krate: &str, module: &str, source: &str, edition: Edition) -> usize {
        self.add_source_inner(krate, module, source, edition, None)
    }

    pub fn add_crate_source_edition(&mut self, krate: &str, module: &str, source: &str, edition: Edition) -> usize {
        self.add_source_inner(krate, module, source, edition, Some(&HOST_CFG))
    }

    pub fn add_local_source(&mut self, module: &str, source: &str, edition: Edition, cfg: &[(&str, Option<&str>)]) -> usize {
        let configured;
        let source = if source.contains("cfg_attr")
            || (source.contains("macro_export") && source.contains("cfg"))
            || (source.contains("cfg_if") && source.contains("macro_rules"))
        {
            let options = Options {
                edition,
                file_name: "",
                crate_name: "",
                cfg,
                env: None,
                library: None,
                read: None,
            };
            configured = expand_cfg_attrs(source, &options);
            configured.as_str()
        } else {
            source
        };
        self.add_source_inner("crate", module, source, edition, Some(cfg))
    }

    pub fn add_local_file(&mut self, file: &str, module: &str, source: &str, edition: Edition, cfg: &[(&str, Option<&str>)]) {
        self.modules.insert(file.to_owned(), module.to_owned());
        self.add_local_source(module, source, edition, cfg);
    }

    pub fn retain_textual_macros(&mut self) {
        self.reexports.clear();
    }

    pub fn use_exported_macros(&mut self, krate: &str, names: Option<&BTreeSet<String>>) {
        for (index, item) in self.macros.iter().enumerate() {
            if item.exported && item.krate == krate && names.is_none_or(|selected| selected.contains(&item.name)) {
                self.macro_prelude.insert(item.name.clone(), index);
            }
        }
        let edges = self
            .crate_reexports
            .get(&(krate.to_string(), String::new()))
            .cloned()
            .unwrap_or_default();
        for edge in edges {
            if edge.alias == "*" {
                if let Some((target_krate, target_mod)) = Self::resolve_reexport_prefix(krate, "", &edge.target) {
                    let matching: Vec<(String, usize)> = self
                        .macros
                        .iter()
                        .enumerate()
                        .filter(|(_, item)| {
                            item.exported
                                && item.krate == target_krate
                                && (target_mod.is_empty() || item.module == target_mod)
                                && names.is_none_or(|selected| selected.contains(&item.name))
                        })
                        .map(|(index, item)| (item.name.clone(), index))
                        .collect();
                    for (name, index) in matching {
                        self.macro_prelude.entry(name).or_insert(index);
                    }
                }
            } else if names.is_none_or(|selected| selected.contains(&edge.alias))
                && let Some(found) = self.find(Some(krate), "", &edge.alias)
            {
                let id = found.id;
                self.macro_prelude.entry(edge.alias).or_insert(id);
            }
        }
    }

    pub fn any_invoked_in(&self, text: &str) -> bool {
        if self.macros.is_empty() && self.crate_reexports.is_empty() {
            return false;
        }
        let bytes = text.as_bytes();
        let mut offset = 0;
        while let Some(rel) = bytes[offset..].iter().position(|&b| b == b'!') {
            let bang = offset + rel;
            let mut end = bang;
            while end > 0 && bytes[end - 1].is_ascii_whitespace() {
                end -= 1;
            }
            let mut start = end;
            while start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_') {
                start -= 1;
            }
            if start < end {
                if self.by_name.contains_key(&text[start..end])
                    || self.reexports.contains_key(&text[start..end])
                    || self.crate_reexport_names.contains(&text[start..end])
                    || self.aliases.contains(&text[start..end])
                {
                    return true;
                }
                if start >= 2 && bytes[start - 1] == b'#' && bytes[start - 2] == b'r' && self.by_name.contains_key(&text[start - 2..end]) {
                    return true;
                }
            }
            offset = bang + 1;
        }
        text.contains("use")
            && text.contains("as")
            && (self.reexports.keys().any(|name| text.contains(name)) || self.crate_reexport_names.iter().any(|name| text.contains(name)))
    }

    fn add_source_inner(
        &mut self,
        krate: &str,
        module: &str,
        source: &str,
        edition: Edition,
        cfg: Option<&[(&str, Option<&str>)]>,
    ) -> usize {
        let index_imports = krate == "crate" && !self.modules.is_empty() && (source.contains("use") || source.contains("mod"));
        let index_reexports = krate != "crate" && source.contains("use");
        if !source.contains("macro") && !index_imports && !index_reexports {
            return 0;
        }
        let mut tokens = Tokens::default();
        lex(source, edition, &mut tokens);
        if !tokens.errors.is_empty() {
            return 0;
        }
        let stream = Stream {
            source,
            tokens: &tokens,
            origins: &[],
        };
        let count = tokens.kind.len() - 1;
        let mut depth = 0i32;
        let mut stack: Vec<usize> = Vec::new();
        let mut local_rules = BTreeMap::new();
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
                && at + 3 < count
                && tokens.kind[at + 1] == T::Bang
                && tokens.kind[at + 2].is_ident_like()
                && tokens.kind[at + 3].is_open()
                && &source[tokens.start[at] as usize..tokens.end[at] as usize] == "macro_rules";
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
            let mut disabled = false;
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
                if let Some(cfg) = cfg
                    && back + 4 < first
                    && stream.tok(back + 1).text == "cfg"
                    && tokens.kind[back + 2] == T::OpenParen
                    && cfg_true(&stream, back + 3, first - 2, cfg).is_some_and(|(active, end)| !active && end == first - 2)
                {
                    disabled = true;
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
            if disabled || (rules_form && !exported && cfg.is_none()) {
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
                        Some(mut rules) => {
                            if exported && krate != "crate" && attributes.contains("local_inner_macros") {
                                for rule in &mut rules {
                                    qualify_inner_macros(&mut rule.transcriber);
                                }
                            }
                            Definition::Rules(rules)
                        }
                        None => continue,
                    }
                }
            };
            let module = if exported { String::new() } else { module.to_string() };
            let idx = self.macros.len();
            if !self.crates.contains(krate) {
                self.crates.insert(krate.to_string());
            }
            if rules_form && !exported && krate == "crate" {
                local_rules.insert(name_at, idx);
            }
            if !rules_form || exported || krate != "crate" || stack.is_empty() {
                self.by_name.entry(name.clone()).or_default().push(idx);
            }
            self.macros.push(LibraryMacro {
                id: idx,
                krate: krate.to_string(),
                module,
                name,
                definition,
                edition,
                exported,
            });
            added += 1;
        }
        if (!local_rules.is_empty() || index_imports)
            && let Some(cfg) = cfg
        {
            self.index_local_rules(&stream, module, edition, cfg, &local_rules);
        }
        if index_reexports {
            self.index_crate_reexports(krate, module, &stream, edition, cfg);
        }
        added
    }

    fn index_crate_reexports(
        &mut self,
        krate: &str,
        module: &str,
        stream: &Stream,
        edition: Edition,
        cfg: Option<&[(&str, Option<&str>)]>,
    ) {
        let tokens = stream.tokens;
        let mut ast = Ast::default();
        parse(tokens, stream.source, edition, &mut ast);
        if ast.error.is_some() {
            return;
        }
        let stripped = if let Some(cfg) = cfg {
            let options = Options {
                edition,
                file_name: "",
                crate_name: "",
                cfg,
                env: None,
                library: None,
                read: None,
            };
            strip_cfg(stream.source, tokens, &ast, &mut Vec::new(), &mut false, &options).unwrap_or_default()
        } else {
            Vec::new()
        };
        let mut pending = vec![(ast.root(), module.to_string())];
        let mut children = Vec::new();
        while let Some((scope, path)) = pending.pop() {
            ast.children(scope, &mut children);
            for &node in &children {
                let i = node as usize;
                if !matches!(ast.kind[i], N::ItemMod | N::ItemUse) {
                    continue;
                }
                let lo = ast.lo[i];
                let hi = ast.hi[i];
                let start = tokens.start[lo as usize] as usize;
                if stripped
                    .iter()
                    .any(|&(from, to, _)| from <= start && tokens.end[hi as usize - 1] as usize <= to)
                {
                    continue;
                }
                let at = crate::spans::skip_outer_attrs(tokens, lo, hi) as usize;
                let end = hi as usize - 1;
                match ast.kind[i] {
                    N::ItemMod => {
                        let Some(kw) = (at..end).find(|&j| tokens.kind[j] == T::KwMod) else {
                            continue;
                        };
                        if kw == at || tokens.kind[end] != T::CloseBrace {
                            continue;
                        }
                        let name = stream.tok(kw + 1).text;
                        let child = if path.is_empty() { name } else { format!("{path}::{name}") };
                        pending.push((node, child));
                    }
                    N::ItemUse => {
                        if !matches!(&tokens.kind[at..end], [T::KwPub, T::KwUse, ..]) {
                            continue;
                        }
                        let mut imports = Vec::new();
                        use_imports(stream, at + 2, end, &mut Vec::new(), &mut imports);
                        for (alias, target) in imports {
                            if alias == "_" || target.is_empty() {
                                continue;
                            }
                            if !self.crates.contains(krate) {
                                self.crates.insert(krate.to_string());
                            }
                            if alias != "*" {
                                self.crate_reexport_names.insert(alias.clone());
                                if target.last() != Some(&alias) {
                                    self.aliases.insert(alias.clone());
                                }
                            }
                            self.crate_reexports
                                .entry((krate.to_string(), path.clone()))
                                .or_default()
                                .push(MacroImport {
                                    alias,
                                    target,
                                    public: true,
                                });
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn resolve_reexport_prefix(krate: &str, module: &str, target: &[String]) -> Option<(String, String)> {
        let (head, tail) = target.split_first()?;
        match head.as_str() {
            "crate" => Some((krate.to_string(), tail.join("::"))),
            "self" => {
                let mut path = module.to_string();
                for seg in tail {
                    if !path.is_empty() {
                        path.push_str("::");
                    }
                    path.push_str(seg);
                }
                Some((krate.to_string(), path))
            }
            "super" => {
                let mut parent = module;
                let mut segs = target;
                while let Some((h, rest)) = segs.split_first() {
                    if h != "super" {
                        break;
                    }
                    if parent.is_empty() {
                        return None;
                    }
                    parent = parent.rsplit_once("::").map_or("", |(prefix, _)| prefix);
                    segs = rest;
                }
                let mut path = parent.to_string();
                for seg in segs {
                    if !path.is_empty() {
                        path.push_str("::");
                    }
                    path.push_str(seg);
                }
                Some((krate.to_string(), path))
            }
            other => Some((other.to_string(), tail.join("::"))),
        }
    }

    fn index_local_rules(
        &mut self,
        stream: &Stream,
        module: &str,
        edition: Edition,
        cfg: &[(&str, Option<&str>)],
        rules: &BTreeMap<usize, usize>,
    ) {
        let tokens = stream.tokens;
        let mut ast = Ast::default();
        parse(tokens, stream.source, edition, &mut ast);
        if ast.error.is_some() {
            return;
        }
        let options = Options {
            edition,
            file_name: "",
            crate_name: "",
            cfg,
            env: None,
            library: None,
            read: None,
        };
        let stripped = strip_cfg(stream.source, tokens, &ast, &mut Vec::new(), &mut false, &options).unwrap_or_default();
        let mut pending = vec![(ast.root(), module.to_string(), true)];
        let mut children = Vec::new();
        while let Some((scope, path, textual)) = pending.pop() {
            ast.children(scope, &mut children);
            let mut visible = BTreeMap::new();
            for &node in &children {
                let i = node as usize;
                if !matches!(ast.kind[i], N::ItemMod | N::ItemMacroRules | N::ItemUse) {
                    continue;
                }
                let lo = ast.lo[i];
                let hi = ast.hi[i];
                let start = tokens.start[lo as usize] as usize;
                if stripped
                    .iter()
                    .any(|&(from, to, _)| from <= start && tokens.end[hi as usize - 1] as usize <= to)
                {
                    continue;
                }
                let at = crate::spans::skip_outer_attrs(tokens, lo, hi) as usize;
                let end = hi as usize - 1;
                match ast.kind[i] {
                    N::ItemMod => {
                        let Some(kw) = (at..end).find(|&j| tokens.kind[j] == T::KwMod) else {
                            continue;
                        };
                        let name = stream.tok(kw + 1).text;
                        let child = if path.is_empty() { name } else { format!("{path}::{name}") };
                        self.module_visibility.insert(child.clone(), kw != at);
                        if tokens.kind[end] != T::CloseBrace {
                            continue;
                        }
                        let attrs = &stream.source[start..tokens.start[at] as usize];
                        pending.push((node, child, textual && attrs.contains("macro_use")));
                    }
                    N::ItemMacroRules => {
                        let Some(&idx) = rules.get(&(at + 2)) else { continue };
                        let name = &self.macros[idx].name;
                        visible.insert(name.as_str(), idx);
                        if textual && scope != ast.root() {
                            self.by_name.entry(name.clone()).or_default().push(idx);
                        }
                    }
                    N::ItemUse => {
                        let Some(offset) = use_keyword_offset(&tokens.kind[at..end]) else {
                            continue;
                        };
                        let use_at = at + offset;
                        let mut imports = Vec::new();
                        use_imports(stream, use_at + 1, end, &mut Vec::new(), &mut imports);
                        for (alias, target) in imports {
                            if alias == "_" {
                                continue;
                            }
                            let public = use_at != at;
                            if let [name] = target.as_slice()
                                && let Some(&idx) = visible.get(name.as_str())
                                && public
                            {
                                self.reexports.entry(alias).or_default().insert(path.clone(), idx);
                            } else if !self.modules.is_empty() && (target.len() > 1 || alias == "*") {
                                if alias != "*" && target.last() != Some(&alias) {
                                    self.aliases.insert(alias.clone());
                                }
                                self.imports
                                    .entry(path.clone())
                                    .or_default()
                                    .push(MacroImport { alias, target, public });
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn local_path(&self, from: &str, target: &[String]) -> Option<String> {
        let (root, mut rest) = target.split_first()?;
        let mut path = match root.as_str() {
            "crate" => String::new(),
            "self" => from.to_owned(),
            "super" => {
                let mut parent = from;
                let mut segments = target;
                while let Some((head, tail)) = segments.split_first() {
                    if head != "super" {
                        break;
                    }
                    if parent.is_empty() {
                        return None;
                    }
                    parent = parent.rsplit_once("::").map_or("", |(prefix, _)| prefix);
                    segments = tail;
                }
                rest = segments;
                parent.to_owned()
            }
            other if self.has_crate(other) => return None,
            other => other.to_string(),
        };
        for segment in rest {
            if !path.is_empty() {
                path.push_str("::");
            }
            path.push_str(segment);
        }
        Some(path)
    }

    fn module_visible(&self, from: &str, mut module: &str) -> bool {
        while !module.is_empty() {
            let Some(&public) = self.module_visibility.get(module) else {
                return false;
            };
            let Some((parent, _)) = module.rsplit_once("::") else { break };
            if !public && !in_module(from, parent) {
                return false;
            }
            module = parent;
        }
        true
    }

    fn local_macro(&self, from: &str, module: &str, name: &str) -> Option<&LibraryMacro> {
        let mut pending = vec![(from.to_owned(), module.to_owned(), name.to_owned())];
        let mut seen = BTreeSet::new();
        let mut found = None;
        while let Some((from, module, name)) = pending.pop() {
            if !seen.insert((from.clone(), module.clone(), name.clone())) || !self.module_visible(&from, &module) {
                continue;
            }
            if let Some(&idx) = self.reexports.get(&name).and_then(|modules| modules.get(&module)) {
                if found.is_some_and(|prior| prior != idx) {
                    return None;
                }
                found = Some(idx);
                continue;
            }
            if module.is_empty()
                && let Some(&idx) = self
                    .by_name
                    .get(&name)
                    .and_then(|ids| ids.iter().find(|&&i| self.macros[i].krate == "crate" && self.macros[i].exported))
            {
                if found.is_some_and(|prior| prior != idx) {
                    return None;
                }
                found = Some(idx);
                continue;
            }
            let Some(edges) = self.imports.get(&module) else { continue };
            let inside = in_module(&from, &module);
            let explicit = edges.iter().any(|edge| edge.alias == name);
            for edge in edges {
                if !edge.public && !inside {
                    continue;
                }
                let (item, prefix) = if edge.alias == name {
                    let Some(pair) = edge.target.split_last() else { continue };
                    pair
                } else if !explicit && edge.alias == "*" {
                    (&name, edge.target.as_slice())
                } else {
                    continue;
                };
                if let Some(next) = self.local_path(&module, prefix) {
                    pending.push((module.clone(), next, item.clone()));
                } else if let Some((krate, modules)) = prefix.split_first()
                    && self.has_crate(krate)
                    && let Some(candidate) = self.find(Some(krate), &modules.join("::"), item)
                {
                    if found.is_some_and(|prior| prior != candidate.id) {
                        return None;
                    }
                    found = Some(candidate.id);
                }
            }
        }
        found.map(|idx| &self.macros[idx])
    }

    fn scoped_macro(
        &self,
        imports: &[(String, Vec<String>)],
        scopes: &[u32],
        enclosing: &[u32],
        segments: &[&str],
        from: &str,
        root_file: bool,
    ) -> Option<&LibraryMacro> {
        let (&name, prefix) = segments.split_last()?;
        let lookup = |path: &[String], name: &str| {
            if let Some((krate, modules)) = path.split_first()
                && krate != "crate"
                && self.has_crate(krate)
            {
                self.find(Some(krate), &modules.join("::"), name)
            } else {
                let module = self.local_path(from, path)?;
                self.local_macro(from, &module, name)
            }
        };
        if let Some((head, tail)) = prefix.split_first() {
            let mut path = vec![head.to_string()];
            if !matches!(*head, "self" | "super" | "crate") {
                if !self.has_crate(head) {
                    path.insert(0, "self".to_string());
                }
                for &scope in enclosing {
                    if let Some((_, target)) = imports
                        .iter()
                        .zip(scopes)
                        .find_map(|(entry, &s)| (s == scope && entry.0 == *head).then_some(entry))
                    {
                        path.clone_from(target);
                        break;
                    }
                }
            }
            path.extend(tail.iter().map(|s| s.to_string()));
            return lookup(&path, name);
        }
        let mut imported = false;
        for &scope in enclosing {
            let mut result = None;
            for glob in [false, true] {
                if glob && armed(Canary::SyntaxMacroGlobImportIgnored) {
                    continue;
                }
                let expected = if glob { "*" } else { name };
                for ((alias, target), &owner) in imports.iter().zip(scopes) {
                    if owner != scope || alias != expected {
                        continue;
                    }
                    imported = true;
                    let candidate = if glob {
                        lookup(target, name)
                    } else {
                        target.split_last().and_then(|(item, path)| lookup(path, item))
                    };
                    if let Some(candidate) = candidate {
                        if result.is_some_and(|prior: &LibraryMacro| prior.id != candidate.id) {
                            return None;
                        }
                        result = Some(candidate);
                    }
                }
                if result.is_some() {
                    return result;
                }
            }
        }
        self.find(None, "", name)
            .filter(|m| !root_file || m.krate != "crate" || m.exported)
            .filter(|_| !imported || !armed(Canary::SyntaxMacroImportBlocksPrelude))
    }

    fn find(&self, krate: Option<&str>, module: &str, name: &str) -> Option<&LibraryMacro> {
        let mut seen = BTreeSet::new();
        self.find_with_seen(krate, module, name, &mut seen)
    }

    fn find_with_seen(
        &self,
        krate: Option<&str>,
        module: &str,
        name: &str,
        seen: &mut BTreeSet<(String, String, String)>,
    ) -> Option<&LibraryMacro> {
        if krate == Some("crate")
            && let Some(&idx) = self.reexports.get(name).and_then(|modules| modules.get(module))
        {
            return Some(&self.macros[idx]);
        }
        if let Some(indices) = self.by_name.get(name) {
            let exact = |krate: &str, module: &str| {
                indices
                    .iter()
                    .map(|&idx| &self.macros[idx])
                    .find(|candidate| candidate.krate == krate && candidate.module == module)
            };
            let direct = match krate {
                None => exact("crate", "")
                    .or_else(|| self.macro_prelude.get(name).map(|&index| &self.macros[index]))
                    .or_else(|| LIBRARY_CRATES.iter().find_map(|krate| exact(krate, ""))),
                Some(krate) => exact(krate, module)
                    .or_else(|| {
                        if module.is_empty() {
                            None
                        } else {
                            let suffix = format!("::{module}");
                            indices
                                .iter()
                                .map(|&idx| &self.macros[idx])
                                .find(|candidate| candidate.krate == krate && candidate.module.ends_with(&suffix))
                        }
                    })
                    .or_else(|| exact(krate, ""))
                    .or_else(|| {
                        indices
                            .iter()
                            .map(|&idx| &self.macros[idx])
                            .find(|candidate| candidate.krate == krate)
                    })
                    .or_else(|| {
                        if LIBRARY_CRATES.contains(&krate) {
                            indices
                                .iter()
                                .map(|&idx| &self.macros[idx])
                                .find(|candidate| LIBRARY_CRATES.contains(&candidate.krate.as_str()))
                        } else {
                            None
                        }
                    }),
            };
            if direct.is_some() {
                return direct;
            }
        }
        let k = krate?;
        if k == "crate" {
            return None;
        }
        if !seen.insert((k.to_string(), module.to_string(), name.to_string())) {
            return None;
        }
        let edges = self.crate_reexports.get(&(k.to_string(), module.to_string()))?;
        for edge in edges {
            if edge.alias == name
                && let Some((item, prefix)) = edge.target.split_last()
                && !prefix.is_empty()
                && let Some((target_krate, target_mod)) = Self::resolve_reexport_prefix(k, module, prefix)
                && let Some(found) = self.find_with_seen(Some(&target_krate), &target_mod, item, seen)
            {
                return Some(found);
            }
        }
        for edge in edges {
            if edge.alias == "*"
                && let Some((target_krate, target_mod)) = Self::resolve_reexport_prefix(k, module, &edge.target)
                && let Some(found) = self.find_with_seen(Some(&target_krate), &target_mod, name, seen)
            {
                return Some(found);
            }
        }
        None
    }

    pub fn len(&self) -> usize {
        self.macros.len()
    }

    pub fn has_crate(&self, krate: &str) -> bool {
        self.crates.contains(krate)
    }

    pub fn is_empty(&self) -> bool {
        self.macros.is_empty() && self.crate_reexports.is_empty()
    }
}

pub type ReadFile<'a> = &'a (dyn Fn(&str) -> Option<Vec<u8>> + Sync);

#[derive(Clone, Copy)]
pub struct Options<'a> {
    pub edition: Edition,
    pub file_name: &'a str,
    pub crate_name: &'a str,
    pub cfg: &'a [(&'a str, Option<&'a str>)],
    pub env: Option<&'a [(&'a str, &'a str)]>,
    pub library: Option<&'a Library>,
    pub read: Option<ReadFile<'a>>,
}

pub const KEPT_BUILTINS: [&str; 5] = ["asm", "global_asm", "naked_asm", "llvm_asm", "concat_idents"];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Context {
    pub parent: u32,
    pub call_site: u32,
    pub name: String,
    pub edition: Edition,
    pub builtin: bool,
}

pub const MACRO_ORIGIN: u32 = u32::MAX;
const BODY_CONTEXT: u32 = u32::MAX;

type Replacement = (usize, usize, String, Vec<(u32, u32)>);

fn cfg_true(input: &Stream<'_>, mut at: usize, end: usize, cfg: &[(&str, Option<&str>)]) -> Option<(bool, usize)> {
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

fn input_toks(input: &Input, start: usize, end: usize) -> Vec<Tok> {
    let mut tokens = Vec::with_capacity(end - start);
    for at in start..end {
        let mut token = input.tok(at);
        if at + 1 == end {
            token.joint = false;
            token.adjacent = false;
        }
        tokens.push(token);
    }
    tokens
}

fn input_text(input: &Input, start: usize, end: usize) -> String {
    let mut out = String::new();
    render(&input_toks(input, start, end), &mut out);
    out
}

fn text_toks(text: &str, edition: Edition) -> Vec<Tok> {
    let mut tokens = Tokens::default();
    lex_with(text, edition, true, &mut tokens);
    let stream = Stream {
        source: text,
        tokens: &tokens,
        origins: &[],
    };
    let count = tokens.kind.len() - 1;
    let mut out: Vec<Tok> = (0..count).map(|at| stream.tok(at)).collect();
    if let Some(last) = out.last_mut() {
        last.joint = false;
        last.adjacent = false;
    }
    out
}

struct BuiltinContext<'a> {
    line: usize,
    column: usize,
    edition: Edition,
    module_path: String,
    options: &'a Options<'a>,
}

fn builtin(name: &str, input: &Input, context: &BuiltinContext, scratch: &mut Ast) -> Option<Vec<Tok>> {
    let end = input.tokens.kind.len() - 1;
    let edition = context.edition;
    let text = |text: &str| Some(text_toks(text, edition));
    match name {
        "format_args" | "format_args_nl" | "const_format_args" => {
            let parts = split_commas(input, end);
            let (first_start, first_end) = *parts.first()?;
            let template_token = input.tok(first_start);
            let template = if first_end == first_start + 1 && matches!(input.tokens.kind[first_start], T::Str | T::RawStr) {
                crate::builtin::unescape(&template_token.text)?
            } else {
                eager_literal(input, first_start, first_end, context, scratch)?
            };
            let pieces = crate::builtin::parse_template(&template)?;
            let mut positional: Vec<(usize, usize)> = Vec::new();
            let mut named = Vec::new();
            let mut named_values: Vec<(usize, usize)> = Vec::new();
            for &(start, stop) in &parts[1..] {
                if stop > start + 1
                    && input.tokens.kind[start].is_ident_like()
                    && input.tokens.kind[start + 1] == T::Eq
                    && !(stop > start + 2 && input.tokens.kind[start + 2] == T::Eq)
                {
                    named.push(input.tok(start).text);
                    named_values.push((start + 2, stop));
                } else {
                    if !named.is_empty() {
                        return None;
                    }
                    positional.push((start, stop));
                }
            }
            let call = crate::builtin::normalize_format(&pieces, positional.len(), &named, name == "format_args_nl")?;
            let mut out = text_toks(&format!("{FORMAT_ARGS_CALL}("), edition);
            out.push(Tok {
                kind: T::Str,
                text: crate::builtin::string_literal(&call.template),
                joint: false,
                adjacent: false,
                origin: template_token.origin,
                ctxt: template_token.ctxt,
            });
            for &(start, stop) in positional.iter().chain(&named_values) {
                out.extend(text_toks(",", edition));
                out.extend(input_toks(input, start, stop));
            }
            for captured in &call.arguments {
                out.extend(text_toks(",", edition));
                let written = template_token
                    .text
                    .match_indices(&format!("{{{captured}"))
                    .find(|(at, _)| matches!(template_token.text.as_bytes().get(at + 1 + captured.len()), Some(b'}' | b':')));
                let origin = match written {
                    Some((at, _)) if template_token.origin != MACRO_ORIGIN => template_token.origin + at as u32 + 1,
                    _ => template_token.origin,
                };
                out.push(Tok {
                    kind: T::Ident,
                    text: captured.clone(),
                    joint: false,
                    adjacent: false,
                    origin,
                    ctxt: template_token.ctxt,
                });
            }
            out.extend(text_toks(")", edition));
            Some(out)
        }
        "stringify" => {
            let kinds: Vec<T> = input.tokens.kind[..end].to_vec();
            let texts: Vec<&str> = (0..end)
                .map(|at| &input.source[input.tokens.start[at] as usize..input.tokens.end[at] as usize])
                .collect();
            let mut adjacent = DenseBitSet::new_empty(end);
            for at in 0..end {
                if at + 1 < end && input.tokens.end[at] == input.tokens.start[at + 1] {
                    adjacent.insert(at);
                }
            }
            text(&crate::builtin::string_literal(&crate::builtin::print_tokens(
                &kinds, &texts, &adjacent,
            )))
        }
        "concat" => {
            let mut out = String::new();
            for (mut start, mut stop) in split_commas(input, end) {
                while start + 2 < stop
                    && input.tokens.kind[start] == T::OpenParen
                    && input.tok(start).text == INVISIBLE_OPEN_TEXT
                    && input.close(start) + 1 == stop
                {
                    start += 1;
                    stop -= 1;
                }
                let negative = input.tokens.kind[start] == T::Minus;
                let at = if negative { start + 1 } else { start };
                if stop != at + 1 {
                    out.push_str(&eager_literal(input, start, stop, context, scratch)?);
                    continue;
                }
                let token = input.tok(at);
                out.push_str(&crate::builtin::concat_piece(token.kind, &token.text, negative)?);
            }
            text(&crate::builtin::string_literal(&out))
        }
        "option_env" | "env" => {
            let parts = split_commas(input, end);
            let (start, stop) = *parts.first()?;
            let key = if stop == start + 1 {
                crate::builtin::unescape(&input.tok(start).text)?
            } else {
                eager_literal(input, start, stop, context, scratch)?
            };
            let value = context
                .options
                .env?
                .iter()
                .find(|(candidate, _)| *candidate == key)
                .map(|(_, value)| *value);
            match (name, value) {
                ("option_env", Some(value)) => text(&format!("::core::option::Option::Some({})", crate::builtin::string_literal(value))),
                ("option_env", None) => text("::core::option::Option::None::<&'static str>"),
                (_, Some(value)) => text(&crate::builtin::string_literal(value)),
                _ => None,
            }
        }
        "offset_of" => {
            let mut out = text_toks("const { k#offset_of(", edition);
            out.extend(input_toks(input, 0, end));
            out.extend(text_toks(") }", edition));
            Some(out)
        }
        "include" | "include_str" | "include_bytes" => {
            let parts = split_commas(input, end);
            let (start, stop) = *parts.first()?;
            let relative = if stop == start + 1 {
                crate::builtin::unescape(&input.tok(start).text)?
            } else {
                eager_literal(input, start, stop, context, scratch)?
            };
            let bytes = (context.options.read?)(&relative)?;
            if name == "include" {
                let included = std::str::from_utf8(&bytes).ok()?;
                Some(text_toks(included, edition))
            } else if name == "include_str" {
                text(&crate::builtin::string_literal(std::str::from_utf8(&bytes).ok()?))
            } else {
                let mut literal = String::from("b\"");
                for byte in bytes {
                    literal.extend(std::ascii::escape_default(byte).map(char::from));
                }
                literal.push('"');
                text(&literal)
            }
        }
        "line" => text(&format!("{}u32", context.line)),
        "column" => text(&format!("{}u32", context.column)),
        "file" => text(&crate::builtin::string_literal(context.options.file_name)),
        "module_path" => text(&crate::builtin::string_literal(&context.module_path)),
        "cfg" => {
            let (value, next) = cfg_true(&input.stream(), 0, end, context.options.cfg)?;
            if next == end || (next + 1 == end && input.tokens.kind[next] == T::Comma) {
                text(&value.to_string())
            } else {
                None
            }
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
            let mut out = text_toks("if !(", edition);
            out.extend(input_toks(input, 0, condition_end));
            if rest >= end {
                let mut file = crate::File::default();
                let wrapped = format!("fn f() {{ ({condition}); }}");
                lex_with(&wrapped, input.edition, true, &mut file.tokens);
                parse(&file.tokens, &wrapped, input.edition, &mut file.ast);
                if file.ast.error.is_some() {
                    return None;
                }
                let mut stack = vec![file.ast.root()];
                let mut target = None;
                while let Some(node) = stack.pop() {
                    let mut kids = Vec::new();
                    file.ast.children(node, &mut kids);
                    if file.ast.kind[node as usize] == N::ExprParen {
                        target = kids.first().copied();
                        break;
                    }
                    stack.extend(kids);
                }
                let mut printer = crate::builtin::Printer {
                    ast: &file.ast,
                    tokens: &file.tokens,
                    source: &wrapped,
                    children: Vec::new(),
                    pp: crate::pp::Pp::new(),
                };
                printer.expr(target?)?;
                let printed = printer.pp.eof();
                let message = crate::builtin::string_literal_escaped(&format!("assertion failed: {printed}"));
                out.extend(text_toks(&format!(") {{ ::core::panicking::panic({message}) }}"), edition));
                return Some(out);
            }
            let panic = if context.edition >= Edition::E2021 {
                "panic_2021"
            } else {
                "panic_2015"
            };
            out.extend(text_toks(&format!(") {{ ::core::panic::{panic}!("), edition));
            out.extend(input_toks(input, rest, end));
            out.extend(text_toks(") }", edition));
            Some(out)
        }
        "std_panic" | "core_panic" => {
            let krate = if name == "std_panic" { "std" } else { "core" };
            let panic = if context.edition >= Edition::E2021 {
                "panic_2021"
            } else {
                "panic_2015"
            };
            let mut out = text_toks(&format!("::{krate}::panic::{panic}!("), edition);
            out.extend(input_toks(input, 0, end));
            out.extend(text_toks(")", edition));
            Some(out)
        }
        "unreachable" => {
            let macro_name = if context.edition >= Edition::E2021 {
                "unreachable_2021"
            } else {
                "unreachable_2015"
            };
            let mut out = text_toks(&format!("::core::panic::{macro_name}!("), edition);
            out.extend(input_toks(input, 0, end));
            out.extend(text_toks(")", edition));
            Some(out)
        }
        _ => None,
    }
}

fn eager_literal(input: &Input, start: usize, end: usize, context: &BuiltinContext, scratch: &mut Ast) -> Option<String> {
    let mut at = start;
    while at < end
        && (input.tokens.kind[at] == T::Colon || input.tokens.kind[at].is_ident_like())
        && !(at + 1 < end && input.tokens.kind[at + 1] == T::Bang)
    {
        at += 1;
    }
    if at + 2 >= end || input.tokens.kind[at + 1] != T::Bang || !input.tokens.kind[at + 2].is_open() || input.close(at + 2) + 1 != end {
        return None;
    }
    let name = input.tok(at).text;
    if !matches!(
        name.as_str(),
        "concat" | "stringify" | "line" | "column" | "file" | "module_path" | "env"
    ) {
        return None;
    }
    let open = at + 2;
    let close = input.close(open);
    let mut inner = Input {
        source: String::new(),
        tokens: Tokens::default(),
        edition: input.edition,
        origins: Vec::new(),
    };
    inner.source = input_text(input, open + 1, close);
    lex_with(&inner.source, input.edition, true, &mut inner.tokens);
    inner.origins = vec![(MACRO_ORIGIN, 0); inner.tokens.kind.len() - 1];
    let output = builtin(&name, &inner, context, scratch)?;
    if output.len() != 1 || output[0].kind != T::Str {
        return None;
    }
    crate::builtin::unescape(&output[0].text)
}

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

const HOST_CFG_SLICE: &[(&str, Option<&str>)] = &[
    ("debug_assertions", None),
    #[cfg(unix)]
    ("unix", None),
    #[cfg(windows)]
    ("windows", None),
    #[cfg(target_os = "linux")]
    ("target_os", Some("linux")),
    #[cfg(target_os = "macos")]
    ("target_os", Some("macos")),
    #[cfg(target_os = "windows")]
    ("target_os", Some("windows")),
    #[cfg(unix)]
    ("target_family", Some("unix")),
    #[cfg(windows)]
    ("target_family", Some("windows")),
    #[cfg(target_arch = "x86_64")]
    ("target_arch", Some("x86_64")),
    #[cfg(target_arch = "aarch64")]
    ("target_arch", Some("aarch64")),
    #[cfg(target_pointer_width = "64")]
    ("target_pointer_width", Some("64")),
    #[cfg(target_pointer_width = "32")]
    ("target_pointer_width", Some("32")),
    #[cfg(target_endian = "little")]
    ("target_endian", Some("little")),
    #[cfg(target_endian = "big")]
    ("target_endian", Some("big")),
    #[cfg(target_env = "gnu")]
    ("target_env", Some("gnu")),
    #[cfg(target_env = "musl")]
    ("target_env", Some("musl")),
    #[cfg(target_env = "msvc")]
    ("target_env", Some("msvc")),
    #[cfg(target_env = "")]
    ("target_env", Some("")),
    #[cfg(target_vendor = "apple")]
    ("target_vendor", Some("apple")),
    #[cfg(not(target_vendor = "apple"))]
    ("target_vendor", Some("unknown")),
    ("panic", Some("unwind")),
    ("target_has_atomic", Some("8")),
    ("target_has_atomic", Some("16")),
    ("target_has_atomic", Some("32")),
    ("target_has_atomic", Some("64")),
    #[cfg(target_arch = "aarch64")]
    ("target_has_atomic", Some("128")),
    ("target_has_atomic", Some("ptr")),
    #[cfg(target_arch = "x86_64")]
    ("target_feature", Some("fxsr")),
    #[cfg(target_arch = "x86_64")]
    ("target_feature", Some("sse")),
    #[cfg(target_arch = "x86_64")]
    ("target_feature", Some("sse2")),
    #[cfg(target_arch = "aarch64")]
    ("target_feature", Some("neon")),
    ("overflow_checks", None),
    ("ub_checks", None),
    ("fmt_debug", Some("full")),
];

pub const HOST_CFG: [(&str, Option<&str>); HOST_CFG_SLICE.len()] = {
    let mut out = [("", None); HOST_CFG_SLICE.len()];
    let mut i = 0;
    while i < HOST_CFG_SLICE.len() {
        out[i] = HOST_CFG_SLICE[i];
        i += 1;
    }
    out
};

pub fn expand(source: &str, edition: Edition) -> Result<Expansion, ExpandError> {
    let options = Options {
        edition,
        file_name: "",
        crate_name: "",
        cfg: &[],
        env: None,
        library: None,
        read: None,
    };
    expand_with(source, &options)
}

enum DefRef<'a> {
    Rules(&'a [Rule]),
    Builtin(&'a str),
}

pub fn expand_with(source: &str, options: &Options) -> Result<Expansion, ExpandError> {
    let edition = options.edition;
    let mut original: Option<crate::spans::Positions> = None;
    let mut text = source.to_string();
    let mut tokens = Tokens::default();
    lex_with(&text, edition, true, &mut tokens);
    let mut origins: Vec<(u32, u32)> = (0..tokens.kind.len() - 1).map(|at| (tokens.start[at], 0)).collect();
    let mut contexts: Vec<Context> = vec![Context {
        parent: 0,
        call_site: 0,
        name: String::new(),
        edition,
        builtin: false,
    }];
    let mut origins_exact = true;
    let mut ast = Ast::default();
    let mut scratch = Ast::default();
    let mut parent = Vec::new();
    let mut expanded = 0usize;
    let mut unsupported: Vec<String> = Vec::new();
    let mut frozen: BTreeSet<(u32, u32, String)> = BTreeSet::new();
    for pass in 0..PASSES_MAX {
        if pass > 0 {
            lex_with(&text, edition, true, &mut tokens);
        }
        let count = tokens.kind.len() - 1;
        if origins.len() != count {
            origins_exact = false;
            origins.resize(count, (0, 0));
        }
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
        let mut parents_built = false;
        let mut chosen: Vec<Replacement> = Vec::new();
        let stripped = if !options.cfg.is_empty() {
            strip_cfg(&text, &tokens, &ast, &mut parent, &mut parents_built, options)
        } else {
            None
        };
        if let Some(stripped) = stripped {
            for (start, stop, replacement) in stripped {
                let first = tokens.start.partition_point(|&token_start| (token_start as usize) < start);
                let origin = origins.get(first).copied().unwrap_or((0, 0));
                let toks = text_toks(&replacement, edition);
                chosen.push((start, stop, replacement, vec![origin; toks.len()]));
            }
        } else {
            let stream = Stream {
                source: &text,
                tokens: &tokens,
                origins: &origins,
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
                        if !parents_built {
                            parents(&ast, &mut parent);
                            parents_built = true;
                        }
                        let scope_end = macro_scope_end(&ast, &tokens, &text, &parent, node);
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
                        let asm = segments.last().is_some_and(|s| matches!(s.as_str(), "asm" | "naked_asm"))
                            && (segments.len() == 1
                                || segments.len() == 3 && matches!(segments[0].as_str(), "core" | "std") && segments[1] == "arch");
                        let concat = segments.last().is_some_and(|s| s == "concat")
                            && (segments.len() == 1 || segments.len() == 2 && matches!(segments[0].as_str(), "core" | "std"));
                        if asm || concat {
                            let open = bang as usize + 1;
                            eager_input_macros(&stream, node, open + 1, stream.close(open), &mut invocations);
                        }
                        let leading_colon =
                            tokens.kind[path_lo as usize] == T::Colon && tokens.kind.get(path_lo as usize + 1) == Some(&T::Colon);
                        if segments.is_empty()
                            || (!single_ident_path(&tokens, path_lo, bang)
                                && options.library.is_none()
                                && !matches!(segments[0].as_str(), "crate" | "self" | "super"))
                        {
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
                            asm_input: false,
                            leading_colon,
                        });
                    }
                    _ => {}
                }
            }
            let mut imports: Vec<(String, Vec<String>)> = Vec::new();
            let mut import_scopes: Vec<u32> = Vec::new();
            let mut import_positions = Vec::new();
            if !invocations.is_empty() {
                if !parents_built {
                    parents(&ast, &mut parent);
                }
                for node in 0..ast.kind.len() {
                    if ast.kind[node] == N::ItemUse {
                        let mut scope = parent[node];
                        while scope != u32::MAX && !matches!(ast.kind[scope as usize], N::Block | N::ItemMod | N::File) {
                            scope = parent[scope as usize];
                        }
                        let lo = crate::spans::skip_outer_attrs(&tokens, ast.lo[node], ast.hi[node]) as usize;
                        let mut at = lo;
                        while tokens.kind[at] != T::KwUse {
                            at += 1;
                        }
                        use_imports(&stream, at + 1, ast.hi[node] as usize - 1, &mut Vec::new(), &mut imports);
                        import_scopes.resize(imports.len(), scope);
                        import_positions.resize(imports.len(), lo as u32);
                    }
                }
                invocations.sort_by_key(|invocation| (invocation.path_lo, std::cmp::Reverse(invocation.replace_hi)));
            }
            let mut covered_until = 0u32;
            let mut pending_tails = Vec::new();
            for invocation in &invocations {
                if invocation.path_lo < covered_until {
                    continue;
                }
                let (root, here_context) = origins[invocation.path_lo as usize];
                let segments: Vec<&str> = invocation.name.split("::").collect();
                let name = *segments.last().unwrap_or(&"");
                let file_module = options.library.and_then(|lib| lib.modules.get(options.file_name));
                let local = if segments.len() == 1 || file_module.is_none() && matches!(segments[0], "crate" | "self" | "super") {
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
                let mut enclosing = Vec::new();
                let mut module = String::new();
                if local.is_none() && !invocation.leading_colon {
                    let mut up = parent[invocation.node as usize];
                    while up != u32::MAX {
                        match ast.kind[up as usize] {
                            N::Block => enclosing.push(up),
                            N::ItemMod | N::File => {
                                enclosing.push(up);
                                break;
                            }
                            _ => {}
                        }
                        up = parent[up as usize];
                    }
                    if up == u32::MAX {
                        enclosing.push(u32::MAX);
                    }
                    if let Some(base) = file_module {
                        module.push_str(base);
                        let mut nested = Vec::new();
                        while up != u32::MAX {
                            let i = up as usize;
                            if ast.kind[i] == N::ItemMod {
                                let at = crate::spans::skip_outer_attrs(&tokens, ast.lo[i], ast.hi[i]) as usize;
                                if let Some(kw) = (at..ast.hi[i] as usize).find(|&j| tokens.kind[j] == T::KwMod) {
                                    nested.push(stream.tok(kw + 1).text);
                                }
                            }
                            up = parent[i];
                        }
                        for item in nested.iter().rev() {
                            if !module.is_empty() {
                                module.push_str("::");
                            }
                            module.push_str(item);
                        }
                    }
                }
                let local = local.or_else(|| {
                    if segments.len() != 1 || invocation.leading_colon {
                        return None;
                    }
                    for &scope in &enclosing {
                        let end = if scope == u32::MAX {
                            tokens.kind.len() as u32
                        } else {
                            ast.hi[scope as usize]
                        };
                        for (index, (alias, path)) in imports.iter().enumerate() {
                            if alias != name || import_scopes[index] != scope || path.len() != 1 {
                                continue;
                            }
                            if let Some(definition) = macros.iter().rev().find(|definition| {
                                definition.scope_end == end && definition.name == path[0] && definition.defined <= import_positions[index]
                            }) {
                                return Some(definition);
                            }
                        }
                    }
                    None
                });
                let library = if local.is_some() {
                    None
                } else if invocation.leading_colon
                    && segments.len() >= 2
                    && options.library.is_some_and(|library| library.has_crate(segments[0]))
                {
                    options
                        .library
                        .and_then(|library| library.find(Some(segments[0]), &segments[1..segments.len() - 1].join("::"), name))
                } else if let Some(base) = file_module {
                    options
                        .library
                        .and_then(|lib| lib.scoped_macro(&imports, &import_scopes, &enclosing, &segments, &module, base.is_empty()))
                } else if segments.len() == 1
                    && let Some((krate, module, imported_name)) = imported_macro(&imports, &import_scopes, &enclosing, name)
                {
                    options.library.and_then(|library| {
                        library.find(Some(&krate), &module, &imported_name).or_else(|| {
                            library
                                .find(None, "", name)
                                .filter(|_| !armed(Canary::SyntaxMacroImportBlocksPrelude))
                        })
                    })
                } else if segments.len() == 1 {
                    options.library.and_then(|library| library.find(None, "", name))
                } else if matches!(segments[0], "super" | "self") {
                    let mut start = 1;
                    while start + 1 < segments.len() && matches!(segments[start], "super" | "self") {
                        start += 1;
                    }
                    let rel_mod = segments[start..segments.len() - 1].join("::");
                    options.library.and_then(|library| library.find(Some("crate"), &rel_mod, name))
                } else if options.library.is_some_and(|library| library.has_crate(segments[0])) {
                    options
                        .library
                        .and_then(|library| library.find(Some(segments[0]), &segments[1..segments.len() - 1].join("::"), name))
                } else if let Some((krate, base_mod, mod_name)) = imported_macro(&imports, &import_scopes, &enclosing, segments[0]) {
                    let mut full_mod = base_mod;
                    if !mod_name.is_empty() {
                        if !full_mod.is_empty() {
                            full_mod.push_str("::");
                        }
                        full_mod.push_str(&mod_name);
                    }
                    for seg in &segments[1..segments.len() - 1] {
                        if !full_mod.is_empty() {
                            full_mod.push_str("::");
                        }
                        full_mod.push_str(seg);
                    }
                    options.library.and_then(|library| library.find(Some(&krate), &full_mod, name))
                } else {
                    None
                };
                let (definition, crate_path, definition_edition) = match (local, library) {
                    (Some(local), _) => (DefRef::Rules(&local.rules), "crate".to_string(), edition),
                    (None, Some(found))
                        if name == "hex"
                            && found.name == name
                            && found.krate != "crate"
                            && is_hex_decoder(&found.definition)
                            && tokens.kind[invocation.open as usize + 1..invocation.close as usize]
                                .iter()
                                .all(|kind| matches!(kind, T::Str | T::RawStr)) =>
                    {
                        continue;
                    }
                    (None, Some(found))
                        if name == "bitflags"
                            && found.name == name
                            && found.krate != "crate"
                            && tokens.kind[invocation.open as usize + 1..invocation.close as usize].contains(&T::KwStruct) =>
                    {
                        continue;
                    }
                    (None, Some(found)) if found.krate == "core" && found.name == "offset_of" => {
                        (DefRef::Builtin("offset_of"), "::core".to_string(), found.edition)
                    }
                    (None, Some(found)) => {
                        let cpath = if found.krate == "crate" {
                            "crate".to_string()
                        } else {
                            format!("::{}", found.krate)
                        };
                        let def = match &found.definition {
                            Definition::Rules(rules) => DefRef::Rules(rules),
                            Definition::Builtin(name) => DefRef::Builtin(name.as_str()),
                        };
                        (def, cpath, found.edition)
                    }
                    (None, None) if invocation.asm_input && matches!(name, "concat" | "stringify") => {
                        (DefRef::Builtin(name), "::core".to_string(), edition)
                    }
                    (None, None) => continue,
                };
                let start = tokens.start[invocation.path_lo as usize] as usize;
                if frozen.contains(&(root, here_context, invocation.name.clone())) {
                    covered_until = invocation.replace_hi;
                    continue;
                }
                let mut arguments = Vec::new();
                for at in invocation.open as usize + 1..invocation.close as usize {
                    let token = stream.tok(at);
                    if token.kind.is_doc() {
                        let before = arguments.len();
                        desugar_doc(&token, &mut arguments);
                        for desugared in &mut arguments[before..] {
                            desugared.origin = token.origin;
                            desugared.ctxt = token.ctxt;
                        }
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
                    edition: definition_edition,
                    origins: Vec::new(),
                };
                lex_with(&input.source, edition, true, &mut input.tokens);
                let end = input.tokens.kind.len() - 1;
                input.origins = if end == arguments.len() {
                    arguments.iter().map(|token| (token.origin, token.ctxt)).collect()
                } else {
                    vec![(root, here_context); end]
                };
                let here_edition = contexts[here_context as usize].edition;
                let mut output: Vec<Tok> = Vec::new();
                let is_builtin = matches!(definition, DefRef::Builtin(_));
                match definition {
                    DefRef::Rules(rules) => {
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
                                    Some(&crate_path),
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
                    }
                    DefRef::Builtin(builtin_name) if KEPT_BUILTINS.contains(&builtin_name) => {
                        frozen.insert((root, here_context, invocation.name.clone()));
                        covered_until = invocation.replace_hi;
                        continue;
                    }
                    DefRef::Builtin(builtin_name) => {
                        let positions = original.get_or_insert_with(|| crate::spans::Positions::new(source));
                        let (line, column) = positions.line_col(source, (root as usize).min(source.len()) as u32);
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
                            Some(toks) => output = toks,
                            None => {
                                let near = source
                                    .get(root as usize..)
                                    .map(|rest| rest.chars().take(80).collect::<String>())
                                    .unwrap_or_default();
                                unsupported.push(format!("{builtin_name}! @{root}:{here_context} {near}"));
                                frozen.insert((root, here_context, invocation.name.clone()));
                                covered_until = invocation.replace_hi;
                                continue;
                            }
                        }
                    }
                }
                let expression = invocation.expression && ast.kind.get(parent[invocation.node as usize] as usize) != Some(&N::StmtExpr);
                if expression && output.len() > 1 && output.last().is_some_and(|token| token.kind == T::Semi) {
                    output.pop();
                }
                let terminal = output.first().is_some_and(|token| token.text == FORMAT_ARGS_CALL);
                let wrap = expression
                    && output.len() > 1
                    && !terminal
                    && !(is_builtin && matches!(output.first().map(|token| token.kind), Some(T::Str | T::OpenParen | T::OpenBrace)));
                if wrap {
                    output.insert(
                        0,
                        Tok {
                            kind: T::OpenParen,
                            text: INVISIBLE_OPEN_TEXT.to_string(),
                            joint: false,
                            adjacent: false,
                            origin: MACRO_ORIGIN,
                            ctxt: 0,
                        },
                    );
                    output.push(Tok {
                        kind: T::CloseParen,
                        text: INVISIBLE_CLOSE_TEXT.to_string(),
                        joint: false,
                        adjacent: false,
                        origin: MACRO_ORIGIN,
                        ctxt: 0,
                    });
                }
                let mut rendered = String::new();
                render(&output, &mut rendered);
                let after = invocation.replace_hi as usize;
                let forwarded_statement = invocation.statement
                    && tokens.kind[invocation.open as usize] == T::OpenBrace
                    && after < count
                    && tokens.kind[after] != T::CloseBrace
                    && output.iter().position(|token| token.kind == T::Bang).is_some_and(|bang| {
                        output[..bang]
                            .iter()
                            .all(|token| token.kind.is_ident_like() || token.kind == T::Colon)
                            && output
                                .get(bang + 1)
                                .is_some_and(|token| matches!(token.kind, T::OpenParen | T::OpenBracket))
                    });
                let had_semi = invocation.statement && tokens.kind[after - 1] == T::Semi;
                if invocation.statement
                    && !had_semi
                    && after < count
                    && tokens.kind[after] != T::CloseBrace
                    && output.last().is_some_and(|token| !matches!(token.kind, T::Semi | T::CloseBrace))
                {
                    pending_tails.push((chosen.len(), tokens.start[after] as usize));
                }
                if (had_semi || forwarded_statement) && needs_semicolon(&rendered, edition) {
                    rendered.push_str(" ;");
                    output.push(Tok {
                        kind: T::Semi,
                        text: ";".to_string(),
                        joint: false,
                        adjacent: false,
                        origin: MACRO_ORIGIN,
                        ctxt: 0,
                    });
                }
                let context_id = contexts.len() as u32;
                contexts.push(Context {
                    parent: here_context,
                    call_site: root,
                    name: invocation.name.clone(),
                    edition: if is_builtin { here_edition } else { definition_edition },
                    builtin: is_builtin,
                });
                let toks_origins: Vec<(u32, u32)> = output
                    .iter()
                    .map(|token| {
                        if token.origin == MACRO_ORIGIN {
                            (root, context_id)
                        } else if token.ctxt == BODY_CONTEXT {
                            (token.origin, context_id)
                        } else {
                            (token.origin, token.ctxt)
                        }
                    })
                    .collect();
                let stop = tokens.end[invocation.replace_hi as usize - 1] as usize;
                chosen.push((start, stop, rendered, toks_origins));
                covered_until = invocation.replace_hi;
            }
            if !pending_tails.is_empty() {
                let deferred: BTreeSet<usize> = pending_tails
                    .into_iter()
                    .filter(|&(index, after)| chosen.get(index + 1).is_some_and(|next| next.0 == after))
                    .map(|(index, _)| chosen[index].0)
                    .collect();
                chosen.retain(|edit| !deferred.contains(&edit.0));
            }
        }
        if chosen.is_empty() {
            let (final_text, final_origins) = finalize_with_tokens(text, &tokens, origins);
            return Ok(Expansion {
                source: final_text,
                expanded,
                passes: pass,
                unsupported,
                origins: final_origins.iter().map(|origin| origin.0).collect(),
                contexts: final_origins.iter().map(|origin| origin.1).collect(),
                context_info: contexts,
                origins_exact,
            });
        }
        expanded += chosen.len();
        let mut next = String::with_capacity(text.len());
        let mut next_origins: Vec<(u32, u32)> = Vec::with_capacity(origins.len());
        let mut at = 0;
        let mut token = 0;
        for (start, stop, rendered, toks_origins) in &chosen {
            while token < count && (tokens.start[token] as usize) < *start {
                next_origins.push(origins[token]);
                token += 1;
            }
            while token < count && (tokens.start[token] as usize) < *stop {
                token += 1;
            }
            next.push_str(&text[at..*start]);
            next.push(' ');
            next.push_str(rendered);
            next.push(' ');
            next_origins.extend_from_slice(toks_origins);
            at = *stop;
        }
        while token < count {
            next_origins.push(origins[token]);
            token += 1;
        }
        next.push_str(&text[at..]);
        if next.len() > EXPANSION_BYTES_MAX {
            return Err(ExpandError::TooLarge);
        }
        text = next;
        origins = next_origins;
    }
    lex_with(&text, edition, true, &mut tokens);
    let (final_text, final_origins) = finalize_with_tokens(text, &tokens, origins);
    Ok(Expansion {
        source: final_text,
        expanded,
        passes: PASSES_MAX,
        unsupported,
        origins: final_origins.iter().map(|origin| origin.0).collect(),
        contexts: final_origins.iter().map(|origin| origin.1).collect(),
        context_info: contexts,
        origins_exact,
    })
}

pub fn cfg_if_body(
    source: &str,
    tokens: &Tokens,
    mut at: usize,
    end: usize,
    wrap: bool,
    eval: impl Fn(usize, usize) -> bool,
) -> Option<String> {
    let kinds = &tokens.kind;
    let close = |open: usize| {
        let mut depth = 0usize;
        (open..end).find(|&i| {
            if kinds[i].is_open() {
                depth += 1;
            } else if kinds[i].is_close() {
                depth = depth.saturating_sub(1);
            }
            depth == 0
        })
    };
    while at < end {
        let take = if kinds[at] == T::KwIf {
            if at + 5 >= end
                || kinds[at + 1..at + 3] != [T::Pound, T::OpenBracket]
                || &source[tokens.start[at + 3] as usize..tokens.end[at + 3] as usize] != "cfg"
                || kinds[at + 4] != T::OpenParen
            {
                return None;
            }
            let pred_end = close(at + 4)?;
            let matched = eval(at + 5, pred_end);
            at = close(at + 2)? + 1;
            matched
        } else {
            true
        };
        if at >= end || kinds[at] != T::OpenBrace {
            return None;
        }
        let last = close(at)?;
        if take {
            let lo = if wrap { tokens.start[at] } else { tokens.end[at] };
            let hi = if wrap { tokens.end[last] } else { tokens.start[last] };
            return Some(source[lo as usize..hi as usize].to_owned());
        }
        at = last + 1;
        if at < end {
            if kinds[at] != T::KwElse {
                return None;
            }
            at += 1;
        }
    }
    Some(if wrap { "{}".to_owned() } else { String::new() })
}

fn macro_branch_edits(text: &str, tokens: &Tokens, ast: &Ast, options: &Options) -> Vec<(usize, usize, String)> {
    let mut edits = Vec::new();
    let stream = Stream {
        source: text,
        tokens,
        origins: &[],
    };
    for (node, &kind) in ast.kind.iter().enumerate() {
        if kind != N::ItemMacCall {
            continue;
        }
        let lo = crate::spans::skip_outer_attrs(tokens, ast.lo[node], ast.hi[node]) as usize;
        let hi = ast.hi[node] as usize;
        let Some(bang) = (lo + 1..hi).find(|&i| tokens.kind[i] == T::Bang) else {
            continue;
        };
        if stream.tok(bang - 1).text != "cfg_if" || bang + 1 >= hi || !tokens.kind[bang + 1].is_open() {
            continue;
        }
        let start = tokens.start[lo] as usize;
        let end = tokens.end[hi - 1] as usize;
        if text[start..end].contains("macro_rules")
            && let Some(body) = cfg_if_body(text, tokens, bang + 2, stream.close(bang + 1), false, |from, to| {
                from < to && cfg_true(&stream, from, to, options.cfg).is_some_and(|(active, _)| active)
            })
        {
            edits.push((start, end, body));
        }
    }
    edits
}

fn expand_cfg_attrs(source: &str, options: &Options) -> String {
    let mut text = source.to_owned();
    let mut tokens = Tokens::default();
    let mut ast = Ast::default();
    for _ in 0..PASSES_MAX {
        lex_with(&text, options.edition, true, &mut tokens);
        parse(&tokens, &text, options.edition, &mut ast);
        if ast.error.is_some() {
            break;
        }
        let edits = strip_cfg(&text, &tokens, &ast, &mut Vec::new(), &mut false, options)
            .unwrap_or_else(|| macro_branch_edits(&text, &tokens, &ast, options));
        if edits.is_empty() {
            break;
        }
        for (start, end, replacement) in edits.into_iter().rev() {
            text.replace_range(start..end, &replacement);
        }
    }
    text
}

fn strip_cfg(
    text: &str,
    tokens: &Tokens,
    ast: &Ast,
    parent: &mut Vec<u32>,
    parents_built: &mut bool,
    options: &Options,
) -> Option<Vec<(usize, usize, String)>> {
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let stream = Stream {
        source: text,
        tokens,
        origins: &[],
    };
    for node in 0..ast.kind.len() {
        if ast.kind[node] != N::Attr {
            continue;
        }
        let (lo, hi) = (ast.lo[node] as usize, ast.hi[node] as usize);
        if hi < lo + 4 || tokens.kind[lo + 1] != T::OpenBracket {
            continue;
        }
        let name = &text[tokens.start[lo + 2] as usize..tokens.end[lo + 2] as usize];
        if (name != "cfg" && name != "cfg_attr") || tokens.kind[lo + 3] != T::OpenParen {
            continue;
        }
        let open = lo + 3;
        let close = stream.close(open);
        let mut input = Input {
            source: String::new(),
            tokens: Tokens::default(),
            edition: options.edition,
            origins: Vec::new(),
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
        let (value, next) = cfg_true(&input.stream(), 0, end, options.cfg)?;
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
        if !*parents_built {
            parents(ast, parent);
            *parents_built = true;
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

fn use_imports(stream: &Stream, mut at: usize, end: usize, prefix: &mut Vec<String>, out: &mut Vec<(String, Vec<String>)>) {
    let base = prefix.len();
    let kinds = &stream.tokens.kind;
    while at < end {
        match kinds[at] {
            T::Colon => at += 1,
            T::OpenBrace => {
                let close = stream.close(at);
                let mut start = at + 1;
                let mut cursor = at + 1;
                while cursor <= close {
                    if cursor == close || (kinds[cursor] == T::Comma) {
                        if cursor > start {
                            use_imports(stream, start, cursor, prefix, out);
                        }
                        start = cursor + 1;
                    } else if kinds[cursor].is_open() {
                        cursor = stream.close(cursor);
                    }
                    cursor += 1;
                }
                at = close + 1;
            }
            T::Star => {
                out.push(("*".to_string(), prefix.clone()));
                at += 1;
            }
            T::KwAs => {
                if let Some(path) = (prefix.len() > base).then(|| prefix.clone()) {
                    out.push((stream.tok(at + 1).text, path));
                }
                prefix.truncate(base);
                return;
            }
            T::KwSelfValue if !prefix.is_empty() && (at + 1 == end || kinds[at + 1] == T::KwAs) => {
                let alias = if at + 1 == end {
                    prefix.last().unwrap().clone()
                } else {
                    stream.tok(at + 2).text
                };
                out.push((alias, prefix.clone()));
                break;
            }
            kind if kind.is_ident_like() => {
                prefix.push(stream.tok(at).text);
                at += 1;
                if at >= end || kinds[at] != T::Colon {
                    let path = prefix.clone();
                    if at < end && kinds[at] == T::KwAs {
                        continue;
                    }
                    out.push((path.last().cloned().unwrap_or_default(), path));
                }
            }
            _ => at += 1,
        }
    }
    prefix.truncate(base);
}

fn imported_macro(imports: &[(String, Vec<String>)], scopes: &[u32], enclosing: &[u32], name: &str) -> Option<(String, String, String)> {
    let visible = |at: usize| enclosing.contains(&scopes[at]);
    for (at, (local, path)) in imports.iter().enumerate() {
        if local == name && path.len() >= 2 && visible(at) {
            if matches!(path[0].as_str(), "super" | "self") {
                let mut start = 1;
                while start + 1 < path.len() && matches!(path[start].as_str(), "super" | "self") {
                    start += 1;
                }
                return Some((
                    "crate".to_string(),
                    path[start..path.len() - 1].join("::"),
                    path[path.len() - 1].clone(),
                ));
            }
            let krate = if path[0].is_empty() {
                path.get(1)?.clone()
            } else {
                path[0].clone()
            };
            return Some((krate, path[1..path.len() - 1].join("::"), path[path.len() - 1].clone()));
        }
    }
    for (at, (local, path)) in imports.iter().enumerate() {
        if local == "*" && !path.is_empty() && visible(at) && !armed(Canary::SyntaxMacroGlobImportIgnored) {
            if matches!(path[0].as_str(), "super" | "self") {
                let mut start = 1;
                while start < path.len() && matches!(path[start].as_str(), "super" | "self") {
                    start += 1;
                }
                return Some(("crate".to_string(), path[start..].join("::"), name.to_string()));
            }
            return Some((path[0].clone(), path[1..].join("::"), name.to_string()));
        }
    }
    None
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

fn macro_scope_end(ast: &Ast, tokens: &Tokens, text: &str, parent: &[u32], node: u32) -> u32 {
    let enclosing = |mut at: u32| {
        while at != u32::MAX && !matches!(ast.kind[at as usize], N::Block | N::ItemMod | N::File | N::ItemFn) {
            at = parent[at as usize];
        }
        at
    };
    let end_of = |container: u32| {
        if container == u32::MAX {
            tokens.kind.len() as u32
        } else {
            ast.hi[container as usize]
        }
    };
    let mut container = enclosing(parent[node as usize]);
    while container != u32::MAX && ast.kind[container as usize] == N::ItemMod {
        let attrs_end = crate::spans::skip_outer_attrs(tokens, ast.lo[container as usize], ast.hi[container as usize]);
        let attrs = &text[tokens.start[ast.lo[container as usize] as usize] as usize..tokens.start[attrs_end as usize] as usize];
        if !attrs.contains("macro_use") {
            break;
        }
        container = enclosing(parent[container as usize]);
    }
    end_of(container)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroSpan {
    pub name: String,
    pub lo: u32,
    pub hi: u32,
    pub scope_end: u32,
}

pub fn macro_definitions(text: &str, options: &Options) -> Option<Vec<MacroSpan>> {
    let mut tokens = Tokens::default();
    lex_with(text, options.edition, true, &mut tokens);
    let mut ast = Ast::default();
    parse(&tokens, text, options.edition, &mut ast);
    if ast.error.is_some() {
        return None;
    }
    let mut parent = Vec::new();
    parents(&ast, &mut parent);
    let mut parents_built = true;
    let stripped: Vec<(u32, u32)> = if options.cfg.is_empty() {
        Vec::new()
    } else {
        strip_cfg(text, &tokens, &ast, &mut parent, &mut parents_built, options)
            .unwrap_or_default()
            .into_iter()
            .filter(|(_, _, replacement)| replacement.is_empty())
            .map(|(start, stop, _)| (start as u32, stop as u32))
            .collect()
    };
    let count = tokens.kind.len() as u32 - 1;
    let mut out = Vec::new();
    for node in 0..ast.kind.len() as u32 {
        if ast.kind[node as usize] != N::ItemMacroRules {
            continue;
        }
        let lo_tok = ast.lo[node as usize];
        let hi_tok = ast.hi[node as usize];
        let lo_byte = tokens.start[lo_tok as usize];
        let hi_byte = tokens.end[hi_tok as usize - 1];
        if stripped.iter().any(|&(start, stop)| lo_byte >= start && hi_byte <= stop) {
            continue;
        }
        let mut at = crate::spans::skip_outer_attrs(&tokens, lo_tok, hi_tok) as usize;
        while at < hi_tok as usize && tokens.kind[at] != T::Bang {
            at += 1;
        }
        let name = if at + 1 < hi_tok as usize {
            text[tokens.start[at + 1] as usize..tokens.end[at + 1] as usize].to_string()
        } else {
            String::new()
        };
        let scope_end = macro_scope_end(&ast, &tokens, text, &parent, node);
        out.push(MacroSpan {
            name,
            lo: tokens.start[lo_tok as usize],
            hi: tokens.end[hi_tok as usize - 1],
            scope_end: if scope_end >= count {
                text.len() as u32
            } else {
                tokens.start[scope_end as usize]
            },
        });
    }
    out.sort_by_key(|span| span.lo);
    Some(out)
}

fn finalize_with_tokens(text: String, tokens: &Tokens, mut origins: Vec<(u32, u32)>) -> (String, Vec<(u32, u32)>) {
    let count = tokens.kind.len() - 1;
    if !text.contains(INVISIBLE_OPEN_TEXT) && !text.contains(INVISIBLE_CLOSE_TEXT) && !text.contains(FORMAT_ARGS_CALL) {
        if origins.len() != count {
            origins.resize(count, (0, 0));
        }
        return (text, origins);
    }
    let mut out = String::with_capacity(text.len());
    let mut out_origins = Vec::with_capacity(origins.len());
    let mut at = 0;
    for index in 0..count {
        let (start, end) = (tokens.start[index] as usize, tokens.end[index] as usize);
        let origin = origins.get(index).copied().unwrap_or((0, 0));
        out_origins.push(origin);
        let token = &text[start..end];
        let replacement = if token == FORMAT_ARGS_CALL {
            out_origins.push(origin);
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
    (out, out_origins)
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
