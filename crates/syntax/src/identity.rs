use crate::ast::{Ast, Category, N};
use crate::hash::Hasher;
use crate::lex::Tokens;
use crate::token::T;
use nanorust_sim_core::{Canary, armed};

pub const ROOT: u32 = u32::MAX;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub key: String,
    pub kind: N,
    pub parent: u32,
    pub node: u32,
    pub token_lo: u32,
    pub token_hi: u32,
    pub interface: u128,
    pub body: u128,
    pub layout: u128,
    pub anchor: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Change {
    Unchanged,
    Moved,
    Layout,
    Body,
    Interface,
    Added,
    Removed,
}

impl Change {
    pub fn name(self) -> &'static str {
        match self {
            Change::Unchanged => "unchanged",
            Change::Moved => "moved",
            Change::Layout => "layout",
            Change::Body => "body",
            Change::Interface => "interface",
            Change::Added => "added",
            Change::Removed => "removed",
        }
    }
}

struct Walk<'a> {
    source: &'a [u8],
    tokens: &'a Tokens,
    ast: &'a Ast,
    line_starts: Vec<u32>,
    children: Vec<u32>,
}

fn is_container(kind: N) -> bool {
    matches!(kind, N::ItemImpl | N::ItemTrait | N::ItemMod | N::ItemExternBlock)
}

impl<'a> Walk<'a> {
    fn text(&self, token: u32) -> &'a [u8] {
        &self.source[self.tokens.start[token as usize] as usize..self.tokens.end[token as usize] as usize]
    }

    fn token_hash(&self, hasher: &mut Hasher, token: u32) {
        let kind = self.tokens.kind[token as usize];
        let next = token as usize + 1;
        let joint = kind.is_punct()
            && next < self.tokens.kind.len()
            && self.tokens.kind[next].is_punct()
            && self.tokens.end[token as usize] == self.tokens.start[next];
        let mut word = kind as u64 | ((joint as u64) << 8);
        let carries_text =
            matches!(kind, T::Ident | T::RawIdent | T::Lifetime | T::RawLifetime | T::Unknown) || kind.is_literal() || kind.is_doc();
        if carries_text {
            let text = self.text(token);
            word |= (text.len() as u64) << 16;
            hasher.word(word);
            hasher.bytes(text);
        } else {
            hasher.word(word);
        }
    }

    fn line_of(&self, offset: u32) -> usize {
        self.line_starts.partition_point(|&start| start <= offset) - 1
    }

    fn hash_ranges(&self, lo: u32, hi: u32, holes: &[(u32, u32)], anchor_line: usize, content: &mut Hasher, layout: &mut Hasher) {
        let mut token = lo;
        let mut hole = 0;
        let mut line = anchor_line;
        let mut line_start = self.line_starts[line];
        let mut previous_start = line_start;
        let mut previous_col = 0u64;
        let ignore_columns = armed(Canary::SyntaxLayoutIgnoresColumns);
        while token < hi {
            if hole < holes.len() && token == holes[hole].0 {
                token = holes[hole].1;
                hole += 1;
                continue;
            }
            self.token_hash(content, token);
            let start = self.tokens.start[token as usize];
            while line + 1 < self.line_starts.len() && self.line_starts[line + 1] <= start {
                line += 1;
                line_start = self.line_starts[line];
                previous_start = line_start;
                previous_col = 0;
            }
            let chars = self.source[previous_start as usize..start as usize]
                .iter()
                .filter(|&&b| (b & 0xc0) != 0x80)
                .count() as u64;
            let col = previous_col + chars;
            previous_start = start;
            previous_col = col;
            layout.word(((line - anchor_line) as u64) << 32 | if ignore_columns { 0 } else { col });
            token += 1;
        }
    }

    fn name(&mut self, node: u32, ordinal: &mut Vec<(String, u32)>) -> String {
        let ast = self.ast;
        let kind = ast.kind[node as usize];
        let lo = self.first_non_attr_token(node);
        let hi = ast.hi[node as usize];
        let base = match kind {
            N::ItemImpl | N::ItemExternBlock | N::ItemUse | N::ItemMacCall | N::ItemExternCrate => {
                let mut text = String::new();
                let mut token = lo;
                while token < hi {
                    let t = self.tokens.kind[token as usize];
                    if (kind == N::ItemImpl || kind == N::ItemExternBlock) && t == T::OpenBrace {
                        break;
                    }
                    if kind == N::ItemMacCall && t.is_open() {
                        break;
                    }
                    if kind != N::ItemMacCall && t == T::Semi {
                        break;
                    }
                    let glued = token > lo
                        && self.tokens.kind[token as usize - 1].is_punct()
                        && t.is_punct()
                        && self.tokens.end[token as usize - 1] == self.tokens.start[token as usize];
                    if !text.is_empty() && !glued {
                        text.push(' ');
                    }
                    text.push_str(&String::from_utf8_lossy(self.text(token)));
                    token += 1;
                }
                text
            }
            _ => {
                let mut token = lo;
                let mut name = String::new();
                while token < hi {
                    let t = self.tokens.kind[token as usize];
                    let keyword = matches!(
                        t,
                        T::KwFn | T::KwStruct | T::KwEnum | T::KwTrait | T::KwType | T::KwConst | T::KwStatic | T::KwMod | T::KwMacro
                    ) || (t == T::Ident && matches!(self.text(token), b"union" | b"macro_rules"));
                    if keyword {
                        let mut at = token + 1;
                        while at < hi
                            && matches!(
                                self.tokens.kind[at as usize],
                                T::KwMut | T::Bang | T::KwFn | T::KwUnsafe | T::KwConst | T::KwAsync | T::KwExtern | T::Str
                            )
                        {
                            at += 1;
                        }
                        if at < hi {
                            let t = self.tokens.kind[at as usize];
                            if t == T::Ident || t == T::RawIdent || t == T::KwUnderscore {
                                name = format!(
                                    "{} {}",
                                    String::from_utf8_lossy(self.text(token)),
                                    String::from_utf8_lossy(self.text(at))
                                );
                                break;
                            }
                        }
                    }
                    token += 1;
                }
                if name.is_empty() { format!("{kind:?}") } else { name }
            }
        };
        let count = match ordinal.iter_mut().find(|(seen, _)| *seen == base) {
            Some(entry) => {
                entry.1 += 1;
                entry.1
            }
            None => {
                ordinal.push((base.clone(), 1));
                1
            }
        };
        if count == 1 { base } else { format!("{base} #{count}") }
    }

    fn first_non_attr_token(&mut self, node: u32) -> u32 {
        let ast = self.ast;
        ast.children(node, &mut self.children);
        let mut lo = ast.lo[node as usize];
        for &child in &self.children {
            match ast.kind[child as usize] {
                N::Attr | N::DocAttr => lo = ast.hi[child as usize],
                _ => break,
            }
        }
        lo
    }

    fn item(&mut self, node: u32, parent: u32, prefix: &str, ordinal: &mut Vec<(String, u32)>, out: &mut Vec<Item>) {
        let ast = self.ast;
        let kind = ast.kind[node as usize];
        let name = self.name(node, ordinal);
        let key = if prefix.is_empty() { name } else { format!("{prefix}::{name}") };
        ast.children(node, &mut self.children);
        let children = self.children.clone();
        let mut holes: Vec<(u32, u32)> = Vec::new();
        let mut nested: Vec<u32> = Vec::new();
        let mut body_range: Option<(u32, u32)> = None;
        if is_container(kind) {
            for &child in &children {
                if ast.kind[child as usize].is_item() {
                    holes.push((ast.lo[child as usize], ast.hi[child as usize]));
                    nested.push(child);
                }
            }
        } else if kind == N::ItemFn {
            if let Some(&last) = children.last().filter(|&&last| ast.kind[last as usize] == N::Block) {
                body_range = Some((ast.lo[last as usize], ast.hi[last as usize]));
            }
        } else if let Some(&last) = children
            .iter()
            .rev()
            .find(|&&child| ast.kind[child as usize].category() == Category::Expr)
            .filter(|_| kind == N::ItemConst || kind == N::ItemStatic)
        {
            body_range = Some((ast.lo[last as usize], ast.hi[last as usize]));
        }
        if let Some(range) = body_range {
            holes.push(range);
        }
        holes.sort();
        let lo = ast.lo[node as usize];
        let hi = ast.hi[node as usize];
        let anchor_line = self.line_of(self.tokens.start[lo as usize]);
        let mut interface = Hasher::new();
        let mut layout = Hasher::new();
        interface.word(kind as u64);
        self.hash_ranges(lo, hi, &holes, anchor_line, &mut interface, &mut layout);
        let mut body = Hasher::new();
        if let Some((body_lo, body_hi)) = body_range {
            self.hash_ranges(body_lo, body_hi, &[], anchor_line, &mut body, &mut layout);
        }
        let index = out.len() as u32;
        out.push(Item {
            key: key.clone(),
            kind,
            parent,
            node,
            token_lo: lo,
            token_hi: hi,
            interface: interface.finish(),
            body: body.finish(),
            layout: layout.finish(),
            anchor: anchor_line as u32 + 1,
        });
        let mut inner_ordinal = Vec::new();
        for child in nested {
            self.item(child, index, &key, &mut inner_ordinal, out);
        }
    }
}

pub fn items(source: &str, tokens: &Tokens, ast: &Ast, out: &mut Vec<Item>) {
    out.clear();
    assert!(ast.error.is_none());
    let mut walk = Walk {
        source: source.as_bytes(),
        tokens,
        ast,
        line_starts: Vec::new(),
        children: Vec::new(),
    };
    crate::lex::line_starts(source, &mut walk.line_starts);
    let root = ast.root();
    ast.children(root, &mut walk.children);
    let top = walk.children.clone();
    let mut holes = Vec::new();
    let mut nested = Vec::new();
    for &child in &top {
        if ast.kind[child as usize].is_item() {
            holes.push((ast.lo[child as usize], ast.hi[child as usize]));
            nested.push(child);
        }
    }
    let mut interface = Hasher::new();
    let mut layout = Hasher::new();
    walk.hash_ranges(0, tokens.kind.len() as u32 - 1, &holes, 0, &mut interface, &mut layout);
    out.push(Item {
        key: String::new(),
        kind: N::File,
        parent: ROOT,
        node: root,
        token_lo: 0,
        token_hi: tokens.kind.len() as u32 - 1,
        interface: interface.finish(),
        body: Hasher::new().finish(),
        layout: layout.finish(),
        anchor: 1,
    });
    let mut ordinal = Vec::new();
    for child in nested {
        walk.item(child, 0, "", &mut ordinal, out);
    }
}

pub fn compare(old: &Item, new: &Item) -> Change {
    if old.interface != new.interface || old.kind != new.kind {
        Change::Interface
    } else if old.body != new.body {
        Change::Body
    } else if old.layout != new.layout {
        Change::Layout
    } else if old.anchor != new.anchor {
        Change::Moved
    } else {
        Change::Unchanged
    }
}

pub fn diff(old: &[Item], new: &[Item], out: &mut Vec<(String, Change)>) {
    out.clear();
    let mut old_sorted: Vec<&Item> = old.iter().collect();
    let mut new_sorted: Vec<&Item> = new.iter().collect();
    old_sorted.sort_by(|a, b| a.key.cmp(&b.key));
    new_sorted.sort_by(|a, b| a.key.cmp(&b.key));
    let (mut a, mut b) = (0, 0);
    while a < old_sorted.len() || b < new_sorted.len() {
        if b >= new_sorted.len() || (a < old_sorted.len() && old_sorted[a].key < new_sorted[b].key) {
            out.push((old_sorted[a].key.clone(), Change::Removed));
            a += 1;
        } else if a >= old_sorted.len() || new_sorted[b].key < old_sorted[a].key {
            out.push((new_sorted[b].key.clone(), Change::Added));
            b += 1;
        } else {
            out.push((new_sorted[b].key.clone(), compare(old_sorted[a], new_sorted[b])));
            a += 1;
            b += 1;
        }
    }
}
