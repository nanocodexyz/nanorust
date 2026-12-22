use crate::entity::{Block, BlockCall, DataId, FuncId, Inst, JumpTable, SigId, StackSlot, Value};
use crate::function::{BlockCallData, Body, JumpTableData, StackSlotData, ValueData, ValueDef};
use crate::inst::{AtomicOrdering, BinaryOp, Callee, CastOp, FloatCC, InstData, IntCC, MemFlags, OverflowOp, RmwOp, UnaryOp, ValueList};
use crate::kernel::Kernel;
use crate::module::{AbiParam, CallConv, Data, DataInit, Function, Linkage, Module, ParamKind, Reloc, Signature, SymbolRef, Visibility};
use crate::types::Type;
use crate::vector::{ArmOp, Lanes, VectorOp, VectorReduceOp, VectorShiftOp, X86Op};
use nanorust_index::DenseBitSet;
use std::fmt;

pub const PARSE_TOKENS_MAX: usize = 1 << 28;
pub const PARSE_ENTITY_INDEX_MAX: u32 = 1 << 26;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ParseReason {
    UnexpectedChar { found: char },
    UnterminatedString,
    BadEscape,
    BadNumber { text: String },
    Expected { expected: &'static str, found: String },
    UnknownOpcode { name: String },
    UnknownType { name: String },
    EntityOutOfOrder { name: String },
    EntityTooLarge { name: String },
    Redefined { name: String },
    Undefined { name: String },
    ResultCount { expected: usize, found: usize },
    TooManyTokens,
    InvalidUtf8,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ParseError {
    pub line: u32,
    pub reason: ParseReason,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {:?}", self.line, self.reason)
    }
}

impl std::error::Error for ParseError {}

#[derive(Clone, PartialEq, Debug)]
enum Token {
    Ident(String),
    Int(i128),
    Uint(u128),
    Str(Vec<u8>),
    Punct(char),
    Arrow,
    Ellipsis,
}

impl fmt::Display for Token {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Token::Ident(text) => write!(f, "{text}"),
            Token::Int(value) => write!(f, "{value}"),
            Token::Uint(value) => write!(f, "{value}"),
            Token::Str(_) => write!(f, "string"),
            Token::Punct(c) => write!(f, "{c}"),
            Token::Arrow => write!(f, "->"),
            Token::Ellipsis => write!(f, "..."),
        }
    }
}

fn tokenize(text: &str) -> Result<Vec<(Token, u32)>, ParseError> {
    let bytes = text.as_bytes();
    let mut tokens: Vec<(Token, u32)> = Vec::new();
    let mut line: u32 = 1;
    let mut at = 0usize;
    while at < bytes.len() {
        if tokens.len() > PARSE_TOKENS_MAX {
            return Err(ParseError {
                line,
                reason: ParseReason::TooManyTokens,
            });
        }
        let byte = bytes[at];
        if byte == b'\n' {
            line += 1;
            at += 1;
            continue;
        }
        if byte.is_ascii_whitespace() {
            at += 1;
            continue;
        }
        if byte == b';' {
            while at < bytes.len() && bytes[at] != b'\n' {
                at += 1;
            }
            continue;
        }
        if byte.is_ascii_alphabetic() || byte == b'_' {
            let start = at;
            while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_' || bytes[at] == b'.') {
                at += 1;
            }
            tokens.push((Token::Ident(text[start..at].to_string()), line));
            continue;
        }
        if byte == b'-' && at + 1 < bytes.len() && bytes[at + 1] == b'>' {
            tokens.push((Token::Arrow, line));
            at += 2;
            continue;
        }
        if byte.is_ascii_digit() || (byte == b'-' && at + 1 < bytes.len() && bytes[at + 1].is_ascii_digit()) {
            let start = at;
            at += 1;
            while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                at += 1;
            }
            let word = &text[start..at];
            let bad = || ParseError {
                line,
                reason: ParseReason::BadNumber { text: word.to_string() },
            };
            let token = if let Some(hex) = word.strip_prefix("0x") {
                Token::Uint(u128::from_str_radix(hex, 16).map_err(|_| bad())?)
            } else if word.starts_with('-') {
                Token::Int(word.parse::<i128>().map_err(|_| bad())?)
            } else {
                Token::Uint(word.parse::<u128>().map_err(|_| bad())?)
            };
            tokens.push((token, line));
            continue;
        }
        if byte == b'"' {
            at += 1;
            let mut value: Vec<u8> = Vec::new();
            loop {
                let Some(&next) = bytes.get(at) else {
                    return Err(ParseError {
                        line,
                        reason: ParseReason::UnterminatedString,
                    });
                };
                at += 1;
                match next {
                    b'"' => break,
                    b'\n' => {
                        return Err(ParseError {
                            line,
                            reason: ParseReason::UnterminatedString,
                        });
                    }
                    b'\\' => {
                        let Some(&escape) = bytes.get(at) else {
                            return Err(ParseError {
                                line,
                                reason: ParseReason::BadEscape,
                            });
                        };
                        at += 1;
                        match escape {
                            b'"' => value.push(b'"'),
                            b'\\' => value.push(b'\\'),
                            b'x' => {
                                let digits = text.get(at..at + 2).ok_or(ParseError {
                                    line,
                                    reason: ParseReason::BadEscape,
                                })?;
                                let decoded = u8::from_str_radix(digits, 16).map_err(|_| ParseError {
                                    line,
                                    reason: ParseReason::BadEscape,
                                })?;
                                value.push(decoded);
                                at += 2;
                            }
                            _ => {
                                return Err(ParseError {
                                    line,
                                    reason: ParseReason::BadEscape,
                                });
                            }
                        }
                    }
                    other => value.push(other),
                }
            }
            tokens.push((Token::Str(value), line));
            continue;
        }
        if byte == b'.' && bytes.get(at + 1) == Some(&b'.') && bytes.get(at + 2) == Some(&b'.') {
            tokens.push((Token::Ellipsis, line));
            at += 3;
            continue;
        }
        if b"(){}[],:=+".contains(&byte) {
            tokens.push((Token::Punct(byte as char), line));
            at += 1;
            continue;
        }
        let found = text[at..].chars().next().unwrap_or('?');
        return Err(ParseError {
            line,
            reason: ParseReason::UnexpectedChar { found },
        });
    }
    Ok(tokens)
}

struct Parser<'a> {
    tokens: &'a [(Token, u32)],
    at: usize,
}

pub fn parse_module(text: &str) -> Result<Module, ParseError> {
    parse_module_threads(text, 1)
}

pub const PARALLEL_BODIES_MIN: usize = 256;

pub fn parse_module_threads(text: &str, threads: usize) -> Result<Module, ParseError> {
    assert!(threads >= 1);
    let tokens = tokenize(text)?;
    let mut parser = Parser { tokens: &tokens, at: 0 };
    let mut module = Module::new();
    let mut bodies: Vec<(FuncId, usize)> = Vec::new();
    while !parser.done() {
        let keyword = parser.ident()?;
        match keyword.as_str() {
            "sig" => {
                return parser.error(ParseReason::Expected {
                    expected: "sigN",
                    found: keyword,
                });
            }
            "data" => {
                let data = parser.parse_data(module.datas.len())?;
                module.datas.push(data);
            }
            "func" => {
                let (function, body_start) = parser.parse_func_header(module.funcs.len())?;
                if let Some(start) = body_start {
                    bodies.push((module.funcs.next_index(), start));
                }
                module.funcs.push(function);
            }
            other if other.starts_with("sig") => {
                parser.expect_index(other, "sig", module.sigs.len())?;
                parser.punct('=')?;
                let sig = parser.parse_sig()?;
                module.sigs.push(sig);
            }
            _ => {
                return parser.error(ParseReason::Expected {
                    expected: "sig, data or func",
                    found: keyword,
                });
            }
        }
    }
    if threads == 1 || bodies.len() < PARALLEL_BODIES_MIN {
        for (func, start) in bodies {
            parser.at = start;
            let body = parser.parse_body(&module)?;
            module.funcs[func].body = Some(body);
        }
        return Ok(module);
    }
    let chunk = bodies.len().div_ceil(threads * 4);
    let mut results: Vec<Vec<Result<(FuncId, Body), ParseError>>> = Vec::new();
    {
        let shared: &Module = &module;
        let tokens: &[(Token, u32)] = &tokens;
        let next = std::sync::atomic::AtomicUsize::new(0);
        let chunks: Vec<&[(FuncId, usize)]> = bodies.chunks(chunk).collect();
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads.min(chunks.len()))
                .map(|_| {
                    scope.spawn(|| {
                        let mut done = Vec::new();
                        loop {
                            let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(items) = chunks.get(index) else {
                                break;
                            };
                            for (func, start) in items.iter() {
                                let mut parser = Parser { tokens, at: *start };
                                done.push(parser.parse_body(shared).map(|body| (*func, body)));
                            }
                        }
                        done
                    })
                })
                .collect();
            for worker in workers {
                results.push(worker.join().expect("body parser panicked"));
            }
        });
    }
    let mut first_error: Option<(usize, ParseError)> = None;
    for (index, result) in results.into_iter().flatten().enumerate() {
        match result {
            Ok((func, body)) => module.funcs[func].body = Some(body),
            Err(error) => {
                let _ = index;
                let position = error.line as usize;
                if first_error.as_ref().is_none_or(|(at, _)| position < *at) {
                    first_error = Some((position, error));
                }
            }
        }
    }
    if let Some((_, error)) = first_error {
        return Err(error);
    }
    Ok(module)
}

fn split_index(text: &str, prefix: &str) -> Option<u32> {
    let digits = text.strip_prefix(prefix)?;
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) || (digits.len() > 1 && digits.starts_with('0')) {
        return None;
    }
    let index = digits.parse::<u32>().ok()?;
    if index > PARSE_ENTITY_INDEX_MAX { None } else { Some(index) }
}

struct BodyState {
    body: Body,
    defined_values: DenseBitSet<Value>,
    used_values: Vec<(Value, u32)>,
    defined_blocks: DenseBitSet<Block>,
    used_blocks: Vec<(Block, u32)>,
}

impl BodyState {
    fn value_slot(&mut self, value: Value) {
        while self.body.values.len() <= value.index() {
            self.body.values.push(ValueData {
                ty: Type::I8,
                def: ValueDef::Unused,
            });
        }
        self.defined_values.resize(self.body.values.len());
    }

    fn block_slot(&mut self, block: Block) {
        while self.body.blocks.len() <= block.index() {
            self.body.blocks.push(Default::default());
        }
        self.defined_blocks.resize(self.body.blocks.len());
    }
}

impl Parser<'_> {
    fn done(&self) -> bool {
        self.at >= self.tokens.len()
    }

    fn line(&self) -> u32 {
        self.tokens.get(self.at).or(self.tokens.last()).map(|token| token.1).unwrap_or(1)
    }

    fn error<T>(&self, reason: ParseReason) -> Result<T, ParseError> {
        Err(ParseError { line: self.line(), reason })
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.at).map(|token| &token.0)
    }

    fn peek_at(&self, offset: usize) -> Option<&Token> {
        self.tokens.get(self.at + offset).map(|token| &token.0)
    }

    fn next(&mut self, expected: &'static str) -> Result<Token, ParseError> {
        let Some((token, _)) = self.tokens.get(self.at) else {
            return self.error(ParseReason::Expected {
                expected,
                found: "end of input".to_string(),
            });
        };
        self.at += 1;
        Ok(token.clone())
    }

    fn unexpected<T>(&mut self, expected: &'static str, found: Token) -> Result<T, ParseError> {
        self.at = self.at.saturating_sub(1);
        self.error(ParseReason::Expected {
            expected,
            found: found.to_string(),
        })
    }

    fn ident(&mut self) -> Result<String, ParseError> {
        match self.next("identifier")? {
            Token::Ident(text) => Ok(text),
            other => self.unexpected("identifier", other),
        }
    }

    fn keyword(&mut self, word: &'static str) -> Result<(), ParseError> {
        match self.next(word)? {
            Token::Ident(text) if text == word => Ok(()),
            other => self.unexpected(word, other),
        }
    }

    fn is_punct(&self, c: char) -> bool {
        self.peek() == Some(&Token::Punct(c))
    }

    fn is_keyword(&self, word: &str) -> bool {
        matches!(self.peek(), Some(Token::Ident(text)) if text == word)
    }

    fn punct(&mut self, c: char) -> Result<(), ParseError> {
        let expected: &'static str = match c {
            '(' => "(",
            ')' => ")",
            '{' => "{",
            '}' => "}",
            '[' => "[",
            ']' => "]",
            ',' => ",",
            ':' => ":",
            '=' => "=",
            _ => "+",
        };
        match self.next(expected)? {
            Token::Punct(found) if found == c => Ok(()),
            other => self.unexpected(expected, other),
        }
    }

    fn uint(&mut self) -> Result<u128, ParseError> {
        match self.next("unsigned integer")? {
            Token::Uint(value) => Ok(value),
            other => self.unexpected("unsigned integer", other),
        }
    }

    fn u32(&mut self) -> Result<u32, ParseError> {
        let value = self.uint()?;
        u32::try_from(value).or_else(|_| self.error(ParseReason::BadNumber { text: value.to_string() }))
    }

    fn int(&mut self) -> Result<i128, ParseError> {
        match self.next("integer")? {
            Token::Int(value) => Ok(value),
            Token::Uint(value) => Ok(value as i128),
            other => self.unexpected("integer", other),
        }
    }

    fn i32(&mut self) -> Result<i32, ParseError> {
        let value = self.int()?;
        i32::try_from(value).or_else(|_| self.error(ParseReason::BadNumber { text: value.to_string() }))
    }

    fn string(&mut self) -> Result<String, ParseError> {
        match self.next("string")? {
            Token::Str(bytes) => String::from_utf8(bytes).or_else(|_| self.error(ParseReason::InvalidUtf8)),
            other => self.unexpected("string", other),
        }
    }

    fn expect_index(&self, text: &str, prefix: &'static str, expected: usize) -> Result<(), ParseError> {
        match split_index(text, prefix) {
            Some(index) if index as usize == expected => Ok(()),
            _ => self.error(ParseReason::EntityOutOfOrder { name: text.to_string() }),
        }
    }

    fn entity(&mut self, prefix: &'static str) -> Result<u32, ParseError> {
        let text = self.ident()?;
        split_index(&text, prefix).map_or_else(
            || {
                self.error(ParseReason::Expected {
                    expected: prefix,
                    found: text,
                })
            },
            Ok,
        )
    }

    fn parse_type_name(&self, text: &str) -> Result<Type, ParseError> {
        Type::from_name(text).map_or_else(|| self.error(ParseReason::UnknownType { name: text.to_string() }), Ok)
    }

    fn parse_type(&mut self) -> Result<Type, ParseError> {
        let text = self.ident()?;
        self.parse_type_name(&text)
    }

    fn named<T>(&mut self, expected: &'static str, lookup: fn(&str) -> Option<T>) -> Result<T, ParseError> {
        let text = self.ident()?;
        match lookup(&text) {
            Some(value) => Ok(value),
            None => self.error(ParseReason::Expected { expected, found: text }),
        }
    }

    fn parse_param(&mut self) -> Result<AbiParam, ParseError> {
        let ty = self.parse_type()?;
        let kind = if self.is_keyword("zext") {
            self.at += 1;
            ParamKind::Zext
        } else if self.is_keyword("sext") {
            self.at += 1;
            ParamKind::Sext
        } else if self.is_keyword("sret") {
            self.at += 1;
            ParamKind::Sret
        } else if self.is_keyword("noalias") {
            self.at += 1;
            let bytes = if self.is_punct('(') {
                self.punct('(')?;
                let bytes = self.u32()?;
                self.punct(')')?;
                bytes
            } else {
                0
            };
            ParamKind::NoAlias { bytes }
        } else if self.is_keyword("vector") {
            self.at += 1;
            ParamKind::Vector
        } else if self.is_keyword("byval") {
            self.at += 1;
            self.punct('(')?;
            let size = self.u32()?;
            self.punct(',')?;
            let align = self.u32()?;
            self.punct(')')?;
            ParamKind::ByVal { size, align }
        } else {
            ParamKind::Plain
        };
        Ok(AbiParam { ty, kind })
    }

    fn parse_params(&mut self) -> Result<(Vec<AbiParam>, Option<u32>), ParseError> {
        self.punct('(')?;
        let mut params = Vec::new();
        let mut variadic = None;
        let mut first = true;
        while !self.is_punct(')') {
            if !first {
                self.punct(',')?;
            }
            first = false;
            if self.peek() == Some(&Token::Ellipsis) && variadic.is_none() {
                self.at += 1;
                variadic = Some(params.len() as u32);
                continue;
            }
            params.push(self.parse_param()?);
        }
        self.punct(')')?;
        Ok((params, variadic))
    }

    fn parse_sig(&mut self) -> Result<Signature, ParseError> {
        let call_conv = self.named("calling convention", CallConv::from_name)?;
        let (params, variadic) = self.parse_params()?;
        match self.next("->")? {
            Token::Arrow => {}
            other => return self.unexpected("->", other),
        }
        let (returns, _) = self.parse_params()?;
        Ok(Signature {
            call_conv,
            params,
            returns,
            variadic,
        })
    }

    fn parse_data(&mut self, index: usize) -> Result<Data, ParseError> {
        let id = self.ident()?;
        self.expect_index(&id, "d", index)?;
        let name = self.string()?;
        let linkage = self.named("linkage", Linkage::from_name)?;
        let visibility = self.named("visibility", Visibility::from_name)?;
        self.keyword("align")?;
        let align = self.u32()?;
        let mutable = match self.ident()?.as_str() {
            "mut" => true,
            "const" => false,
            other => {
                return self.error(ParseReason::Expected {
                    expected: "mut or const",
                    found: other.to_string(),
                });
            }
        };
        let tls = self.is_keyword("tls");
        if tls {
            self.at += 1;
        }
        let section = if self.is_keyword("section") {
            self.at += 1;
            Some(self.string()?)
        } else {
            None
        };
        let init = if self.is_keyword("zeros") {
            self.at += 1;
            let size = self.uint()?;
            Some(DataInit::Zeros(
                u64::try_from(size).or_else(|_| self.error(ParseReason::BadNumber { text: size.to_string() }))?,
            ))
        } else if self.is_keyword("bytes") {
            self.at += 1;
            let hex = match self.next("hex string")? {
                Token::Str(bytes) => bytes,
                other => return self.unexpected("hex string", other),
            };
            if hex.len() % 2 != 0 {
                return self.error(ParseReason::BadNumber {
                    text: String::from_utf8_lossy(&hex).to_string(),
                });
            }
            let mut bytes = Vec::with_capacity(hex.len() / 2);
            for pair in hex.chunks(2) {
                let text = std::str::from_utf8(pair).or_else(|_| self.error(ParseReason::InvalidUtf8))?;
                let byte = u8::from_str_radix(text, 16).or_else(|_| self.error(ParseReason::BadNumber { text: text.to_string() }))?;
                bytes.push(byte);
            }
            let mut relocs = Vec::new();
            if self.is_keyword("relocs") {
                self.at += 1;
                self.punct('[')?;
                while !self.is_punct(']') {
                    if !relocs.is_empty() {
                        self.punct(',')?;
                    }
                    let offset = self.u32()?;
                    self.punct(':')?;
                    let target_text = self.ident()?;
                    let target = if let Some(index) = split_index(&target_text, "f") {
                        SymbolRef::Func(FuncId(index))
                    } else if let Some(index) = split_index(&target_text, "d") {
                        SymbolRef::Data(DataId(index))
                    } else {
                        return self.error(ParseReason::Expected {
                            expected: "fN or dN",
                            found: target_text,
                        });
                    };
                    self.punct('+')?;
                    let addend = self.int()?;
                    let addend = i64::try_from(addend).or_else(|_| self.error(ParseReason::BadNumber { text: addend.to_string() }))?;
                    relocs.push(Reloc { offset, target, addend });
                }
                self.punct(']')?;
            }
            Some(DataInit::Bytes { bytes, relocs })
        } else if self.is_keyword("alias") {
            self.at += 1;
            let target_text = self.ident()?;
            let Some(index) = split_index(&target_text, "d") else {
                return self.error(ParseReason::Expected {
                    expected: "dN",
                    found: target_text,
                });
            };
            Some(DataInit::Alias(DataId(index)))
        } else {
            None
        };
        Ok(Data {
            name,
            linkage,
            visibility,
            align,
            mutable,
            tls,
            section,
            init,
        })
    }

    fn parse_func_header(&mut self, index: usize) -> Result<(Function, Option<usize>), ParseError> {
        let id = self.ident()?;
        self.expect_index(&id, "f", index)?;
        let name = self.string()?;
        let linkage = self.named("linkage", Linkage::from_name)?;
        let visibility = self.named("visibility", Visibility::from_name)?;
        let sig = self.parse_sig()?;
        let mut target_features = 0u64;
        if self.is_keyword("features") {
            self.at += 1;
            let bits = self.uint()?;
            target_features = u64::try_from(bits).or_else(|_| self.error(ParseReason::BadNumber { text: bits.to_string() }))?;
        }
        let mut inline = crate::module::InlineHint::None;
        if let Some(Token::Ident(text)) = self.peek()
            && let Some(hint) = crate::module::InlineHint::from_name(text)
        {
            inline = hint;
            self.at += 1;
        }
        let cold = self.is_keyword("cold");
        if cold {
            self.at += 1;
        }
        let mut body_start = None;
        if self.is_punct('{') {
            body_start = Some(self.at);
            let mut depth: u32 = 0;
            loop {
                match self.next("}")? {
                    Token::Punct('{') => depth += 1,
                    Token::Punct('}') => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok((
            Function {
                name,
                sig,
                linkage,
                visibility,
                target_features,
                inline,
                cold,
                body: None,
            },
            body_start,
        ))
    }

    fn value(&mut self, state: &mut BodyState) -> Result<Value, ParseError> {
        let index = self.entity("v")?;
        let value = Value(index);
        state.value_slot(value);
        let line = self.line();
        state.used_values.push((value, line));
        Ok(value)
    }

    fn block_ref(&mut self, state: &mut BodyState) -> Result<Block, ParseError> {
        let index = self.entity("block")?;
        let block = Block(index);
        state.block_slot(block);
        let line = self.line();
        state.used_blocks.push((block, line));
        Ok(block)
    }

    fn values_until(&mut self, state: &mut BodyState, end: char) -> Result<Vec<Value>, ParseError> {
        let mut values = Vec::new();
        while !self.is_punct(end) {
            if !values.is_empty() {
                self.punct(',')?;
            }
            values.push(self.value(state)?);
        }
        self.punct(end)?;
        Ok(values)
    }

    fn block_call(&mut self, state: &mut BodyState) -> Result<BlockCall, ParseError> {
        let block = self.block_ref(state)?;
        let mut args = Vec::new();
        if self.is_punct('(') {
            self.at += 1;
            args = self.values_until(state, ')')?;
        }
        let list = state.body.make_list(&args);
        let call = BlockCall::new(state.body.block_calls.len());
        state.body.block_calls.push(BlockCallData { block, args: list });
        Ok(call)
    }

    fn mem_flags(&mut self) -> Result<MemFlags, ParseError> {
        self.keyword("align")?;
        let align = self.u32()?;
        if !align.is_power_of_two() || align > crate::ALIGN_BYTES_MAX {
            return self.error(ParseReason::BadNumber { text: align.to_string() });
        }
        let volatile = self.is_keyword("volatile");
        if volatile {
            self.at += 1;
        }
        Ok(MemFlags {
            align_log2: align.trailing_zeros() as u8,
            volatile,
        })
    }

    fn address(&mut self, state: &mut BodyState) -> Result<(Value, i32), ParseError> {
        self.punct('[')?;
        let addr = self.value(state)?;
        self.punct('+')?;
        let offset = self.i32()?;
        self.punct(']')?;
        Ok((addr, offset))
    }

    fn callee(&mut self, state: &mut BodyState, module: &Module) -> Result<(Callee, ValueList, Vec<Type>), ParseError> {
        let text = self.ident()?;
        if let Some(index) = split_index(&text, "f") {
            let func = FuncId(index);
            let Some(function) = module.funcs.get(func) else {
                return self.error(ParseReason::Undefined { name: text });
            };
            let returns = function.sig.return_types();
            self.punct('(')?;
            let args = self.values_until(state, ')')?;
            let list = state.body.make_list(&args);
            return Ok((Callee::Direct(func), list, returns));
        }
        if let Some(index) = split_index(&text, "sig") {
            let sig = SigId(index);
            let Some(signature) = module.sigs.get(sig) else {
                return self.error(ParseReason::Undefined { name: text });
            };
            let returns = signature.return_types();
            let target = self.value(state)?;
            self.punct('(')?;
            let mut args = vec![target];
            args.extend(self.values_until(state, ')')?);
            let list = state.body.make_list(&args);
            return Ok((Callee::Indirect(sig), list, returns));
        }
        self.error(ParseReason::Expected {
            expected: "fN or sigN",
            found: text,
        })
    }

    fn two(&mut self, state: &mut BodyState) -> Result<[Value; 2], ParseError> {
        let a = self.value(state)?;
        self.punct(',')?;
        let b = self.value(state)?;
        Ok([a, b])
    }

    fn three(&mut self, state: &mut BodyState) -> Result<[Value; 3], ParseError> {
        let a = self.value(state)?;
        self.punct(',')?;
        let b = self.value(state)?;
        self.punct(',')?;
        let c = self.value(state)?;
        Ok([a, b, c])
    }

    fn parse_body(&mut self, module: &Module) -> Result<Body, ParseError> {
        self.punct('{')?;
        let mut state = BodyState {
            body: Body::default(),
            defined_values: DenseBitSet::new_empty(0),
            used_values: Vec::new(),
            defined_blocks: DenseBitSet::new_empty(0),
            used_blocks: Vec::new(),
        };
        while let Some(Token::Ident(text)) = self.peek() {
            if split_index(text, "ss").is_none() {
                break;
            }
            let text = text.clone();
            self.at += 1;
            self.expect_index(&text, "ss", state.body.slots.len())?;
            self.punct('=')?;
            self.keyword("slot")?;
            let size = self.u32()?;
            self.keyword("align")?;
            let align = self.u32()?;
            let slot = StackSlot::new(state.body.slots.len());
            assert!(slot.index() == state.body.slots.len(), "slot numbering");
            state.body.slots.push(StackSlotData { size, align });
        }
        let mut current: Option<Block> = None;
        loop {
            if self.is_punct('}') {
                self.at += 1;
                break;
            }
            let is_block_header = matches!(self.peek(), Some(Token::Ident(text)) if split_index(text, "block").is_some());
            if is_block_header {
                let index = self.entity("block")?;
                let block = Block(index);
                state.block_slot(block);
                if !state.defined_blocks.insert(block) {
                    return self.error(ParseReason::Redefined { name: block.to_string() });
                }
                state.body.layout.push(block);
                if self.is_punct('(') {
                    self.at += 1;
                    while !self.is_punct(')') {
                        if !state.body.blocks[block].params.is_empty() {
                            self.punct(',')?;
                        }
                        let index = self.entity("v")?;
                        self.punct(':')?;
                        let ty = self.parse_type()?;
                        let value = Value(index);
                        let position = state.body.blocks[block].params.len() as u32;
                        self.define_value(&mut state, value, ty, ValueDef::Param(block, position))?;
                        state.body.blocks[block].params.push(value);
                    }
                    self.punct(')')?;
                }
                if self.is_keyword("cold") {
                    self.at += 1;
                    state.body.blocks[block].cold = true;
                }
                if self.is_keyword("catch") {
                    self.at += 1;
                    state.body.blocks[block].catch = true;
                }
                self.punct(':')?;
                current = Some(block);
                continue;
            }
            let Some(block) = current else {
                return self.error(ParseReason::Expected {
                    expected: "block header",
                    found: self.peek().map(|token| token.to_string()).unwrap_or_default(),
                });
            };
            let inst = self.parse_inst(&mut state, module)?;
            state.body.blocks[block].insts.push(inst);
        }
        for (value, line) in &state.used_values {
            if !state.defined_values.contains(*value) {
                return Err(ParseError {
                    line: *line,
                    reason: ParseReason::Undefined { name: value.to_string() },
                });
            }
        }
        for (block, line) in &state.used_blocks {
            if !state.defined_blocks.contains(*block) {
                return Err(ParseError {
                    line: *line,
                    reason: ParseReason::Undefined { name: block.to_string() },
                });
            }
        }
        Ok(state.body)
    }

    fn define_value(&self, state: &mut BodyState, value: Value, ty: Type, def: ValueDef) -> Result<(), ParseError> {
        state.value_slot(value);
        if !state.defined_values.insert(value) {
            return self.error(ParseReason::Redefined { name: value.to_string() });
        }
        state.body.values[value] = ValueData { ty, def };
        Ok(())
    }

    fn parse_inst(&mut self, state: &mut BodyState, module: &Module) -> Result<Inst, ParseError> {
        let mut results: Vec<Value> = Vec::new();
        let starts_with_results = matches!(self.peek(), Some(Token::Ident(text)) if split_index(text, "v").is_some())
            && matches!(self.peek_at(1), Some(Token::Punct('=' | ',')));
        if starts_with_results {
            loop {
                results.push(Value(self.entity("v")?));
                if self.is_punct(',') {
                    self.at += 1;
                    continue;
                }
                self.punct('=')?;
                break;
            }
        }
        let opcode = self.ident()?;
        if let Some((data, result_types)) = self.parse_vector_inst(state, &opcode)? {
            return self.finish_inst(state, results, data, result_types);
        }
        let (name, suffix) = match opcode.split_once('.') {
            Some((name, suffix)) => (name.to_string(), Some(self.parse_type_name(suffix)?)),
            None => (opcode.clone(), None),
        };
        let typed = |parser: &Parser| -> Result<Type, ParseError> {
            suffix.map_or_else(
                || {
                    parser.error(ParseReason::Expected {
                        expected: "type suffix",
                        found: opcode.clone(),
                    })
                },
                Ok,
            )
        };
        let (data, result_types): (InstData, Vec<Type>) = match name.as_str() {
            "iconst" => {
                let ty = typed(self)?;
                let imm = self.int()?;
                if ty.is_float() {
                    return self.error(ParseReason::UnknownType { name: ty.to_string() });
                }
                (
                    InstData::Iconst {
                        ty,
                        imm: (imm as u128) & ty.mask(),
                    },
                    vec![ty],
                )
            }
            "fconst" => {
                let ty = typed(self)?;
                let bits = self.uint()?;
                let bits = u64::try_from(bits).or_else(|_| self.error(ParseReason::BadNumber { text: bits.to_string() }))?;
                (InstData::Fconst { ty, bits }, vec![ty])
            }
            "icmp" => {
                let cond = self.named("int condition", IntCC::from_name)?;
                (
                    InstData::Icmp {
                        cond,
                        args: self.two(state)?,
                    },
                    vec![Type::I8],
                )
            }
            "fcmp" => {
                let cond = self.named("float condition", FloatCC::from_name)?;
                (
                    InstData::Fcmp {
                        cond,
                        args: self.two(state)?,
                    },
                    vec![Type::I8],
                )
            }
            "select" => {
                let ty = typed(self)?;
                (InstData::Select { args: self.three(state)? }, vec![ty])
            }
            "load" => {
                let ty = typed(self)?;
                let (addr, offset) = self.address(state)?;
                let flags = self.mem_flags()?;
                (InstData::Load { ty, flags, offset, addr }, vec![ty])
            }
            "store" => {
                let value = self.value(state)?;
                self.punct(',')?;
                let (addr, offset) = self.address(state)?;
                let flags = self.mem_flags()?;
                (
                    InstData::Store {
                        flags,
                        offset,
                        args: [value, addr],
                    },
                    vec![],
                )
            }
            "stack_addr" => {
                let slot = StackSlot(self.entity("ss")?);
                self.punct('+')?;
                let offset = self.i32()?;
                (InstData::StackAddr { slot, offset }, vec![Type::Ptr])
            }
            "func_addr" => (
                InstData::FuncAddr {
                    func: FuncId(self.entity("f")?),
                },
                vec![Type::Ptr],
            ),
            "data_addr" => {
                let data = DataId(self.entity("d")?);
                self.punct('+')?;
                let offset = self.i32()?;
                (InstData::DataAddr { data, offset }, vec![Type::Ptr])
            }
            "tls_addr" => (
                InstData::TlsAddr {
                    data: DataId(self.entity("d")?),
                },
                vec![Type::Ptr],
            ),
            "call" => {
                let (callee, args, returns) = self.callee(state, module)?;
                (InstData::Call { callee, args }, returns)
            }
            "tail_call" => {
                let (callee, args, _) = self.callee(state, module)?;
                (InstData::TailCall { callee, args }, vec![])
            }
            "memcpy" => (InstData::Memcpy { args: self.three(state)? }, vec![]),
            "memmove" => (InstData::Memmove { args: self.three(state)? }, vec![]),
            "memset" => (InstData::Memset { args: self.three(state)? }, vec![]),
            "atomic_load" => {
                let ty = typed(self)?;
                let order = self.named("ordering", AtomicOrdering::from_name)?;
                (
                    InstData::AtomicLoad {
                        ty,
                        order,
                        addr: self.value(state)?,
                    },
                    vec![ty],
                )
            }
            "atomic_store" => {
                let order = self.named("ordering", AtomicOrdering::from_name)?;
                (
                    InstData::AtomicStore {
                        order,
                        args: self.two(state)?,
                    },
                    vec![],
                )
            }
            "atomic_rmw" => {
                let ty = typed(self)?;
                let op = self.named("rmw op", RmwOp::from_name)?;
                let order = self.named("ordering", AtomicOrdering::from_name)?;
                (
                    InstData::AtomicRmw {
                        ty,
                        op,
                        order,
                        args: self.two(state)?,
                    },
                    vec![ty],
                )
            }
            "atomic_cas" => {
                let ty = typed(self)?;
                let success = self.named("ordering", AtomicOrdering::from_name)?;
                let failure = self.named("ordering", AtomicOrdering::from_name)?;
                (
                    InstData::AtomicCas {
                        ty,
                        success,
                        failure,
                        args: self.three(state)?,
                    },
                    vec![ty, Type::I8],
                )
            }
            "fence" => (
                InstData::Fence {
                    order: self.named("ordering", AtomicOrdering::from_name)?,
                },
                vec![],
            ),
            "jump" => (
                InstData::Jump {
                    dest: self.block_call(state)?,
                },
                vec![],
            ),
            "brif" => {
                let cond = self.value(state)?;
                self.punct(',')?;
                let then_dest = self.block_call(state)?;
                self.punct(',')?;
                let else_dest = self.block_call(state)?;
                (
                    InstData::Brif {
                        cond,
                        then_dest,
                        else_dest,
                    },
                    vec![],
                )
            }
            "switch" => {
                let arg = self.value(state)?;
                self.punct(',')?;
                self.punct('[')?;
                let mut cases = Vec::new();
                while !self.is_punct(']') {
                    if !cases.is_empty() {
                        self.punct(',')?;
                    }
                    let case = self.uint()?;
                    self.punct(':')?;
                    cases.push((case, self.block_call(state)?));
                }
                self.punct(']')?;
                self.punct(',')?;
                let default = self.block_call(state)?;
                let table = JumpTable::new(state.body.jump_tables.len());
                state.body.jump_tables.push(JumpTableData { cases, default });
                (InstData::Switch { arg, table }, vec![])
            }
            "return" => {
                let mut values = Vec::new();
                while matches!(self.peek(), Some(Token::Ident(text)) if split_index(text, "v").is_some()) {
                    values.push(self.value(state)?);
                    if !self.is_punct(',') {
                        break;
                    }
                    self.at += 1;
                }
                let args = state.body.make_list(&values);
                (InstData::Return { args }, vec![])
            }
            "unreachable" => (InstData::Unreachable, vec![]),
            "trap" => (InstData::Trap, vec![]),
            "invoke" => {
                let (callee, args, returns) = self.callee(state, module)?;
                self.punct(',')?;
                let normal = self.block_call(state)?;
                self.punct(',')?;
                let cleanup = self.block_call(state)?;
                (
                    InstData::Invoke {
                        callee,
                        args,
                        normal,
                        cleanup,
                    },
                    returns,
                )
            }
            other => {
                if let Some(op) = UnaryOp::from_name(other) {
                    let ty = typed(self)?;
                    (
                        InstData::Unary {
                            op,
                            arg: self.value(state)?,
                        },
                        vec![ty],
                    )
                } else if let Some(op) = BinaryOp::from_name(other) {
                    let ty = typed(self)?;
                    (
                        InstData::Binary {
                            op,
                            args: self.two(state)?,
                        },
                        vec![ty],
                    )
                } else if let Some(op) = OverflowOp::from_name(other) {
                    let ty = typed(self)?;
                    (
                        InstData::Overflow {
                            op,
                            args: self.two(state)?,
                        },
                        vec![ty, Type::I8],
                    )
                } else if let Some(op) = CastOp::from_name(other) {
                    let to = typed(self)?;
                    (
                        InstData::Cast {
                            op,
                            to,
                            arg: self.value(state)?,
                        },
                        vec![to],
                    )
                } else {
                    return self.error(ParseReason::UnknownOpcode { name: other.to_string() });
                }
            }
        };
        self.finish_inst(state, results, data, result_types)
    }

    fn lane_index(&mut self) -> Result<u8, ParseError> {
        self.punct(',')?;
        let lane = self.uint()?;
        u8::try_from(lane).or_else(|_| self.error(ParseReason::BadNumber { text: lane.to_string() }))
    }

    fn parse_vector_inst(&mut self, state: &mut BodyState, opcode: &str) -> Result<Option<(InstData, Vec<Type>)>, ParseError> {
        let (name, suffix) = opcode.split_once('.').unwrap_or((opcode, ""));
        if name == "shuffle" {
            let args = self.two(state)?;
            self.punct(',')?;
            self.punct('[')?;
            let mut mask = [0u8; 16];
            for (index, byte) in mask.iter_mut().enumerate() {
                if index > 0 {
                    self.punct(',')?;
                }
                let value = self.uint()?;
                *byte = u8::try_from(value).or_else(|_| self.error(ParseReason::BadNumber { text: value.to_string() }))?;
            }
            self.punct(']')?;
            let mask = state.body.make_shuffle(mask);
            return Ok(Some((InstData::Shuffle { args, mask }, vec![Type::V128])));
        }
        if name == "arm" {
            let Some(op) = ArmOp::from_name(suffix) else {
                return self.error(ParseReason::UnknownOpcode { name: opcode.to_string() });
            };
            let mut values = Vec::with_capacity(op.arity());
            for index in 0..op.arity() {
                if index > 0 {
                    self.punct(',')?;
                }
                values.push(self.value(state)?);
            }
            let args = state.body.make_list(&values);
            return Ok(Some((InstData::Arm { op, args }, vec![op.result_type()])));
        }
        if name == "kernel" {
            let Some(kernel) = Kernel::from_name(suffix) else {
                return self.error(ParseReason::UnknownOpcode { name: opcode.to_string() });
            };
            let info = kernel.info();
            let mut values = Vec::with_capacity(info.operands.len());
            for index in 0..info.operands.len() {
                if index > 0 {
                    self.punct(',')?;
                }
                values.push(self.value(state)?);
            }
            let args = state.body.make_list(&values);
            return Ok(Some((InstData::Kernel { kernel, args }, info.results.to_vec())));
        }
        if name == "x86" {
            let Some(op) = X86Op::from_name(suffix) else {
                return self.error(ParseReason::UnknownOpcode { name: opcode.to_string() });
            };
            let mut values = Vec::with_capacity(op.arity());
            for index in 0..op.arity() {
                if index > 0 {
                    self.punct(',')?;
                }
                values.push(self.value(state)?);
            }
            let imm = if op.takes_imm() { self.lane_index()? } else { 0 };
            let args = state.body.make_list(&values);
            return Ok(Some((InstData::X86 { op, imm, args }, vec![op.result_type()])));
        }
        let lane_op = VectorOp::from_name(name).is_some()
            || VectorShiftOp::from_name(name).is_some()
            || VectorReduceOp::from_name(name).is_some()
            || matches!(name, "splat" | "extract_lane" | "insert_lane" | "movemask");
        if !lane_op {
            return Ok(None);
        }
        let Some(lanes) = Lanes::from_name(suffix) else {
            return self.error(ParseReason::UnknownType { name: suffix.to_string() });
        };
        let data = if let Some(op) = VectorOp::from_name(name) {
            (
                InstData::Vector {
                    op,
                    lanes,
                    args: self.two(state)?,
                },
                vec![Type::V128],
            )
        } else if let Some(op) = VectorShiftOp::from_name(name) {
            (
                InstData::VectorShift {
                    op,
                    lanes,
                    args: self.two(state)?,
                },
                vec![Type::V128],
            )
        } else if let Some(op) = VectorReduceOp::from_name(name) {
            (
                InstData::VectorReduce {
                    op,
                    lanes,
                    arg: self.value(state)?,
                },
                vec![lanes.lane()],
            )
        } else {
            match name {
                "splat" => (
                    InstData::Splat {
                        lanes,
                        arg: self.value(state)?,
                    },
                    vec![Type::V128],
                ),
                "movemask" => (
                    InstData::Movemask {
                        lanes,
                        arg: self.value(state)?,
                    },
                    vec![Type::I32],
                ),
                "extract_lane" => {
                    let arg = self.value(state)?;
                    let lane = self.lane_index()?;
                    (InstData::ExtractLane { lanes, lane, arg }, vec![lanes.lane()])
                }
                _ => {
                    let args = self.two(state)?;
                    let lane = self.lane_index()?;
                    (InstData::InsertLane { lanes, lane, args }, vec![Type::V128])
                }
            }
        };
        Ok(Some(data))
    }

    fn finish_inst(
        &mut self,
        state: &mut BodyState,
        results: Vec<Value>,
        data: InstData,
        result_types: Vec<Type>,
    ) -> Result<Inst, ParseError> {
        if results.len() != result_types.len() {
            return self.error(ParseReason::ResultCount {
                expected: result_types.len(),
                found: results.len(),
            });
        }
        let inst = Inst::new(state.body.insts.len());
        state.body.insts.push(data);
        for (index, (value, ty)) in results.iter().zip(&result_types).enumerate() {
            self.define_value(state, *value, *ty, ValueDef::Result(inst, index as u32))?;
        }
        let list = state.body.make_list(&results);
        state.body.results.push(list);
        Ok(inst)
    }
}
