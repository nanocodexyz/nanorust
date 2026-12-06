use crate::ast::{Ast, Category, N};
use crate::lex::Tokens;
use crate::token::T;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Span {
    pub category: u8,
    pub lo_line: u32,
    pub lo_col: u32,
    pub hi_line: u32,
    pub hi_col: u32,
}

type LineCols = (u32, u32, u32, u32);
type ItemFrame = (usize, usize, Option<LineCols>, Vec<(usize, usize)>);

pub const CATEGORY_ITEM: u8 = 0;
pub const CATEGORY_EXPR: u8 = 1;
pub const CATEGORY_PAT: u8 = 2;
pub const CATEGORY_TY: u8 = 3;
pub const CATEGORY_STMT: u8 = 4;

pub fn category_name(category: u8) -> &'static str {
    match category {
        CATEGORY_ITEM => "Item",
        CATEGORY_EXPR => "Expr",
        CATEGORY_PAT => "Pat",
        CATEGORY_TY => "Ty",
        _ => "Stmt",
    }
}

pub fn rustc_dump_spans(dump: &str, out: &mut Vec<Span>) {
    out.clear();
    let mut stack: Vec<(usize, u8, Option<LineCols>)> = Vec::new();
    for line in dump.lines() {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        if let Some(top) = stack.last_mut() {
            if indent == top.0 + 4
                && top.2.is_none()
                && let Some(rest) = trimmed.strip_prefix("span: ")
            {
                top.2 = parse_span(rest);
            }
            if indent == top.0 && trimmed.starts_with('}') {
                let (_, category, span) = stack.pop().expect("frame");
                if let Some((lo_line, lo_col, hi_line, hi_col)) = span {
                    out.push(Span {
                        category,
                        lo_line,
                        lo_col,
                        hi_line,
                        hi_col,
                    });
                }
                continue;
            }
        }
        let head = match trimmed.strip_suffix(" {") {
            Some(head) => head,
            None => continue,
        };
        let name = match head.rfind(": ") {
            Some(at) => &head[at + 2..],
            None => head,
        };
        let category = match name {
            "Item" => CATEGORY_ITEM,
            "Expr" => CATEGORY_EXPR,
            "Pat" => CATEGORY_PAT,
            "Ty" => CATEGORY_TY,
            "Stmt" => CATEGORY_STMT,
            _ => continue,
        };
        stack.push((indent, category, None));
    }
    out.sort();
}

fn parse_span(text: &str) -> Option<LineCols> {
    let text = text.trim_end_matches(',');
    let text = match text.rfind(" (#") {
        Some(at) => &text[..at],
        None => text,
    };
    let mut parts = text.rsplitn(4, ':');
    let hi_col: u32 = parts.next()?.trim().parse().ok()?;
    let hi_line: u32 = parts.next()?.trim().parse().ok()?;
    let lo_col: u32 = parts.next()?.trim().parse().ok()?;
    let rest = parts.next()?;
    let lo_line: u32 = rest.rsplit(':').next()?.trim().parse().ok()?;
    Some((lo_line, lo_col, hi_line, hi_col))
}

pub struct Positions {
    line_starts: Vec<u32>,
}

impl Positions {
    pub fn new(source: &str) -> Positions {
        let mut line_starts = Vec::new();
        crate::lex::line_starts(source, &mut line_starts);
        Positions { line_starts }
    }

    pub fn line_col(&self, source: &str, offset: u32) -> (u32, u32) {
        let line = self.line_starts.partition_point(|&start| start <= offset) - 1;
        let start = self.line_starts[line] as usize;
        let chars = source.as_bytes()[start..offset as usize]
            .iter()
            .filter(|&&b| (b & 0xc0) != 0x80)
            .count();
        (line as u32 + 1, chars as u32 + 1)
    }
}

fn leading_attrs_end(tokens: &Tokens, ast: &Ast, node: u32, children: &mut Vec<u32>) -> u32 {
    ast.children(node, children);
    skip_outer_attrs(tokens, ast.lo[node as usize], ast.hi[node as usize])
}

pub fn skip_outer_attrs(tokens: &Tokens, lo: u32, hi: u32) -> u32 {
    let mut at = lo as usize;
    while at < hi as usize {
        match tokens.kind[at] {
            T::DocOuterLine | T::DocOuterBlock => at += 1,
            T::Pound if tokens.kind[at + 1] == T::OpenBracket => {
                let mut depth = 0u32;
                at += 1;
                loop {
                    let kind = tokens.kind[at];
                    if kind.is_open() {
                        depth += 1;
                    } else if kind.is_close() {
                        depth -= 1;
                    }
                    at += 1;
                    if depth == 0 {
                        break;
                    }
                }
            }
            _ => break,
        }
    }
    at as u32
}

pub fn our_spans(source: &str, tokens: &Tokens, ast: &Ast, out: &mut Vec<Span>) {
    out.clear();
    let positions = Positions::new(source);
    let mut children = Vec::new();
    let push = |category: u8, lo_tok: u32, hi_tok: u32, out: &mut Vec<Span>| {
        let lo_byte = tokens.start[lo_tok as usize];
        let hi_byte = if hi_tok > lo_tok {
            tokens.end[hi_tok as usize - 1]
        } else {
            lo_byte
        };
        let (lo_line, lo_col) = positions.line_col(source, lo_byte);
        let (hi_line, hi_col) = positions.line_col(source, hi_byte);
        out.push(Span {
            category,
            lo_line,
            lo_col,
            hi_line,
            hi_col,
        });
    };
    for node in 0..ast.kind.len() as u32 {
        let kind = ast.kind[node as usize];
        let hi = ast.hi[node as usize];
        let category = match kind.category() {
            Category::Item => CATEGORY_ITEM,
            Category::Expr => CATEGORY_EXPR,
            Category::Pat => CATEGORY_PAT,
            Category::Ty => CATEGORY_TY,
            Category::Stmt => CATEGORY_STMT,
            Category::Other => {
                match kind {
                    N::SelfParam => {
                        let lo = leading_attrs_end(tokens, ast, node, &mut children);
                        let mut self_tok = lo;
                        while tokens.kind[self_tok as usize] != T::KwSelfValue {
                            self_tok += 1;
                        }
                        push(CATEGORY_PAT, lo, self_tok + 1, out);
                        let explicit = children.iter().any(|&child| ast.kind[child as usize].category() == Category::Ty);
                        if !explicit {
                            push(CATEGORY_TY, self_tok, self_tok + 1, out);
                            if tokens.kind[lo as usize] == T::And {
                                push(CATEGORY_TY, lo, self_tok + 1, out);
                            }
                        }
                    }
                    N::Param | N::Variadic | N::ParenArgs => {
                        ast.children(node, &mut children);
                        let missing =
                            kind == N::ParenArgs || children.iter().all(|&child| ast.kind[child as usize].category() != Category::Pat);
                        if missing {
                            for &child in children.iter() {
                                if ast.kind[child as usize].category() == Category::Ty {
                                    push(CATEGORY_PAT, ast.lo[child as usize], ast.hi[child as usize], out);
                                }
                            }
                        }
                    }
                    N::ClosureParam => {
                        ast.children(node, &mut children);
                        let has_ty = children.iter().any(|&child| ast.kind[child as usize].category() == Category::Ty);
                        if let Some(&pat) = children
                            .iter()
                            .find(|&&child| ast.kind[child as usize].category() == Category::Pat)
                            .filter(|_| !has_ty)
                        {
                            push(CATEGORY_TY, ast.lo[pat as usize], ast.hi[pat as usize], out);
                        }
                    }
                    _ => {}
                }
                continue;
            }
        };
        let lo = leading_attrs_end(tokens, ast, node, &mut children);
        push(category, lo, hi, out);
    }
    out.sort();
}

pub fn rustc_dump_items(dump: &str, out: &mut Vec<(Span, String)>) {
    out.clear();
    let mut frames: Vec<ItemFrame> = Vec::new();
    let mut offset = 0usize;
    for line in dump.split_inclusive('\n') {
        let start = offset;
        offset += line.len();
        let content = line.trim_end_matches('\n');
        let trimmed = content.trim_start();
        let indent = content.len() - trimmed.len();
        if let Some(top) = frames.last_mut() {
            if indent == top.0 + 4
                && top.2.is_none()
                && let Some(rest) = trimmed.strip_prefix("span: ")
            {
                top.2 = parse_span(rest);
            }
            if indent == top.0 && trimmed.starts_with('}') {
                let (_, begin, span, holes) = frames.pop().expect("frame");
                let mut text = String::new();
                let mut at = begin;
                for (hole_start, hole_end) in &holes {
                    text.push_str(&dump[at..*hole_start]);
                    at = *hole_end;
                }
                text.push_str(&dump[at..offset]);
                let text = normalize_attr_ids(&text);
                if let Some(parent) = frames.last_mut() {
                    parent.3.push((begin, offset));
                }
                if let Some((lo_line, lo_col, hi_line, hi_col)) = span {
                    out.push((
                        Span {
                            category: CATEGORY_ITEM,
                            lo_line,
                            lo_col,
                            hi_line,
                            hi_col,
                        },
                        text,
                    ));
                }
                continue;
            }
        }
        if let Some(head) = trimmed.strip_suffix(" {") {
            let name = match head.rfind(": ") {
                Some(at) => &head[at + 2..],
                None => head,
            };
            if name == "Item" {
                frames.push((indent, start, None, Vec::new()));
            }
        }
    }
    out.sort();
}

fn normalize_attr_ids(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find("AttrId(") {
        out.push_str(&rest[..at + 7]);
        rest = &rest[at + 7..];
        let digits = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
        rest = &rest[digits..];
    }
    out.push_str(rest);
    out
}

pub fn item_span(source: &str, positions: &Positions, tokens: &Tokens, ast: &Ast, node: u32) -> Span {
    let lo = skip_outer_attrs(tokens, ast.lo[node as usize], ast.hi[node as usize]);
    let hi = ast.hi[node as usize];
    let lo_byte = tokens.start[lo as usize];
    let hi_byte = tokens.end[hi as usize - 1];
    let (lo_line, lo_col) = positions.line_col(source, lo_byte);
    let (hi_line, hi_col) = positions.line_col(source, hi_byte);
    Span {
        category: CATEGORY_ITEM,
        lo_line,
        lo_col,
        hi_line,
        hi_col,
    }
}
