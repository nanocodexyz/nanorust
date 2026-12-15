use nanorust_syntax::{Ast, N, T, Tokens};
use std::ops::Deref;

pub struct SmallChildren {
    inline: [u32; 8],
    len: u8,
    overflow: Option<Vec<u32>>,
}

impl Default for SmallChildren {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl SmallChildren {
    #[inline]
    pub fn new() -> Self {
        Self {
            inline: [0u32; 8],
            len: 0,
            overflow: None,
        }
    }

    #[inline]
    pub fn push(&mut self, value: u32) {
        if let Some(ref mut vec) = self.overflow {
            vec.push(value);
        } else if (self.len as usize) < 8 {
            self.inline[self.len as usize] = value;
            self.len += 1;
        } else {
            let mut vec = Vec::with_capacity(16);
            vec.extend_from_slice(&self.inline);
            vec.push(value);
            self.overflow = Some(vec);
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u32] {
        match &self.overflow {
            Some(vec) => vec.as_slice(),
            None => &self.inline[..self.len as usize],
        }
    }
}

impl Deref for SmallChildren {
    type Target = [u32];

    #[inline]
    fn deref(&self) -> &[u32] {
        self.as_slice()
    }
}

pub enum SmallChildrenIter {
    Inline { buf: [u32; 8], pos: u8, len: u8 },
    Overflow(std::vec::IntoIter<u32>),
}

impl Iterator for SmallChildrenIter {
    type Item = u32;

    #[inline]
    fn next(&mut self) -> Option<u32> {
        match self {
            SmallChildrenIter::Inline { buf, pos, len } => {
                if *pos < *len {
                    let v = buf[*pos as usize];
                    *pos += 1;
                    Some(v)
                } else {
                    None
                }
            }
            SmallChildrenIter::Overflow(it) => it.next(),
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            SmallChildrenIter::Inline { pos, len, .. } => {
                let rem = (*len - *pos) as usize;
                (rem, Some(rem))
            }
            SmallChildrenIter::Overflow(it) => it.size_hint(),
        }
    }
}

impl ExactSizeIterator for SmallChildrenIter {}

impl DoubleEndedIterator for SmallChildrenIter {
    #[inline]
    fn next_back(&mut self) -> Option<u32> {
        match self {
            SmallChildrenIter::Inline { buf, pos, len } => {
                if *pos < *len {
                    *len -= 1;
                    Some(buf[*len as usize])
                } else {
                    None
                }
            }
            SmallChildrenIter::Overflow(it) => it.next_back(),
        }
    }
}

impl IntoIterator for SmallChildren {
    type Item = u32;
    type IntoIter = SmallChildrenIter;

    #[inline]
    fn into_iter(self) -> SmallChildrenIter {
        match self.overflow {
            Some(vec) => SmallChildrenIter::Overflow(vec.into_iter()),
            None => SmallChildrenIter::Inline {
                buf: self.inline,
                pos: 0,
                len: self.len,
            },
        }
    }
}

impl<'a> IntoIterator for &'a SmallChildren {
    type Item = &'a u32;
    type IntoIter = std::slice::Iter<'a, u32>;

    #[inline]
    fn into_iter(self) -> std::slice::Iter<'a, u32> {
        self.as_slice().iter()
    }
}

#[derive(Clone, Copy)]
pub struct Src<'a> {
    pub source: &'a str,
    pub tokens: &'a Tokens,
    pub ast: &'a Ast,
}

impl<'a> Src<'a> {
    pub fn kind(&self, node: u32) -> N {
        self.ast.kind[node as usize]
    }

    pub fn lo(&self, node: u32) -> u32 {
        self.ast.lo[node as usize]
    }

    pub fn hi(&self, node: u32) -> u32 {
        self.ast.hi[node as usize]
    }

    pub fn tok(&self, token: u32) -> T {
        self.tokens.kind.get(token as usize).copied().unwrap_or(T::Eof)
    }

    pub fn text(&self, token: u32) -> &'a str {
        let index = token as usize;
        &self.source[self.tokens.start[index] as usize..self.tokens.end[index] as usize]
    }

    pub fn ident(&self, token: u32) -> &'a str {
        let text = self.text(token);
        text.strip_prefix("r#").unwrap_or(text)
    }

    #[inline]
    pub fn children(&self, node: u32) -> SmallChildren {
        let mut inline = [0u32; 8];
        let mut len = 0usize;
        let first = self.ast.first_descendant(node);
        let mut child = node;
        let mut overflow: Option<Vec<u32>> = None;
        while child > first {
            child -= 1;
            if let Some(ref mut vec) = overflow {
                vec.push(child);
            } else if len < 8 {
                inline[len] = child;
                len += 1;
            } else {
                let mut vec = Vec::with_capacity(16);
                vec.extend_from_slice(&inline);
                vec.push(child);
                overflow = Some(vec);
            }
            child = self.ast.first_descendant(child);
        }
        if let Some(ref mut vec) = overflow {
            vec.reverse();
            SmallChildren { inline, len: 0, overflow }
        } else {
            inline[..len].reverse();
            SmallChildren {
                inline,
                len: len as u8,
                overflow: None,
            }
        }
    }

    pub fn first(&self, node: u32) -> u32 {
        self.ast.first_descendant(node)
    }

    pub fn after_attrs(&self, node: u32) -> u32 {
        let mut token = self.lo(node);
        for child in self.children(node) {
            if matches!(self.kind(child), N::Attr | N::DocAttr | N::Vis) && self.lo(child) <= token + 1 {
                token = token.max(self.hi(child));
            }
        }
        token
    }

    pub fn keyword_ident(&self, node: u32, keyword: T) -> Option<u32> {
        let mut token = self.after_attrs(node);
        let hi = self.hi(node);
        while token + 1 < hi {
            if self.tok(token) == keyword {
                if matches!(self.tok(token + 1), T::Ident | T::RawIdent) {
                    return Some(token + 1);
                }
                if keyword == T::KwStatic
                    && token + 2 < hi
                    && self.tok(token + 1) == T::KwMut
                    && matches!(self.tok(token + 2), T::Ident | T::RawIdent)
                {
                    return Some(token + 2);
                }
            }
            token += 1;
        }
        None
    }

    pub fn first_ident(&self, node: u32) -> Option<u32> {
        let mut token = self.after_attrs(node);
        let hi = self.hi(node);
        while token < hi {
            match self.tok(token) {
                T::Ident | T::RawIdent => return Some(token),
                T::KwRef | T::KwMut | T::KwBox => token += 1,
                _ => return None,
            }
        }
        None
    }

    pub fn has_token(&self, node: u32, kind: T, limit: u32) -> bool {
        let lo = self.after_attrs(node);
        (lo..self.hi(node).min(lo + limit)).any(|token| self.tok(token) == kind)
    }

    pub fn attrs_contain(&self, node: u32, word: &str) -> bool {
        for child in self.children(node) {
            if self.kind(child) == N::Attr {
                for token in self.lo(child)..self.hi(child) {
                    if self.tok(token) == T::Ident && self.text(token) == word {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub fn line_col(&self, token: u32) -> (u32, u32) {
        let offset = self.tokens.start[token as usize] as usize;
        let before = &self.source[..offset];
        let line = before.bytes().filter(|byte| *byte == b'\n').count() as u32 + 1;
        let line_start = before.rfind('\n').map_or(0, |index| index + 1);
        let col = self.source[line_start..offset].chars().count() as u32 + 1;
        (line, col)
    }
}
