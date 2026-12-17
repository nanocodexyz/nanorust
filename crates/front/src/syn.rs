use nanorust_syntax::{Ast, N, T, Tokens};
use std::ops::Deref;

pub struct SmallChildren {
    inline: [u32; 8],
    start: u8,
    end: u8,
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
            start: 0,
            end: 0,
            overflow: None,
        }
    }

    #[inline]
    pub fn push(&mut self, value: u32) {
        if let Some(ref mut vec) = self.overflow {
            vec.push(value);
        } else if (self.end as usize) < 8 {
            self.inline[self.end as usize] = value;
            self.end += 1;
        } else {
            let mut vec = Vec::with_capacity(16);
            vec.extend_from_slice(&self.inline[self.start as usize..self.end as usize]);
            vec.push(value);
            self.overflow = Some(vec);
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u32] {
        match &self.overflow {
            Some(vec) => vec.as_slice(),
            None => &self.inline[self.start as usize..self.end as usize],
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
                pos: self.start,
                len: self.end,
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
    #[inline(always)]
    pub fn kind(&self, node: u32) -> N {
        self.ast.kind[node as usize]
    }

    #[inline(always)]
    pub fn lo(&self, node: u32) -> u32 {
        self.ast.lo[node as usize]
    }

    #[inline(always)]
    pub fn hi(&self, node: u32) -> u32 {
        self.ast.hi[node as usize]
    }

    #[inline(always)]
    pub fn tok(&self, token: u32) -> T {
        self.tokens.kind.get(token as usize).copied().unwrap_or(T::Eof)
    }

    #[inline(always)]
    pub fn text(&self, token: u32) -> &'a str {
        let index = token as usize;
        let s = self.tokens.start[index] as usize;
        let e = self.tokens.end[index] as usize;
        unsafe { std::str::from_utf8_unchecked(&self.source.as_bytes()[s..e]) }
    }

    #[inline(always)]
    pub fn ident(&self, token: u32) -> &'a str {
        let text = self.text(token);
        text.strip_prefix("r#").unwrap_or(text)
    }

    #[inline(always)]
    pub fn has_children(&self, node: u32) -> bool {
        self.ast.first_descendant(node) < node
    }

    #[inline(always)]
    pub fn last_child(&self, node: u32) -> Option<u32> {
        if self.ast.first_descendant(node) < node {
            Some(node - 1)
        } else {
            None
        }
    }

    #[inline]
    pub fn first_child(&self, node: u32) -> Option<u32> {
        let first = self.ast.first_descendant(node);
        let mut child = node;
        let mut result = None;
        while child > first {
            child -= 1;
            result = Some(child);
            child = self.ast.first_descendant(child);
        }
        result
    }

    #[inline]
    pub fn first_child_of_kind(&self, node: u32, want: N) -> Option<u32> {
        let first = self.ast.first_descendant(node);
        let mut child = node;
        let mut result = None;
        while child > first {
            child -= 1;
            if self.ast.kind[child as usize] == want {
                result = Some(child);
            }
            child = self.ast.first_descendant(child);
        }
        result
    }

    #[cold]
    fn children_of_kind_overflow(&self, inline: [u32; 8], mut child: u32, first: u32, want: N) -> SmallChildren {
        let mut vec = Vec::with_capacity(16);
        for i in (0..8).rev() {
            vec.push(inline[i]);
        }
        vec.push(child);
        child = self.ast.first_descendant(child);
        while child > first {
            child -= 1;
            if self.ast.kind[child as usize] == want {
                vec.push(child);
            }
            child = self.ast.first_descendant(child);
        }
        vec.reverse();
        SmallChildren {
            inline,
            start: 0,
            end: 0,
            overflow: Some(vec),
        }
    }

    #[inline]
    pub fn children_of_kind(&self, node: u32, want: N) -> SmallChildren {
        let first = self.ast.first_descendant(node);
        if first == node {
            return SmallChildren::new();
        }
        let mut inline = [0u32; 8];
        let mut pos = 8usize;
        let mut child = node;
        while child > first {
            child -= 1;
            if self.ast.kind[child as usize] == want {
                if pos > 0 {
                    pos -= 1;
                    inline[pos] = child;
                } else {
                    return self.children_of_kind_overflow(inline, child, first, want);
                }
            }
            child = self.ast.first_descendant(child);
        }
        SmallChildren {
            inline,
            start: pos as u8,
            end: 8,
            overflow: None,
        }
    }

    #[inline]
    pub fn first_two_children(&self, node: u32) -> (Option<u32>, Option<u32>) {
        let first = self.ast.first_descendant(node);
        let mut child = node;
        let mut c0 = None;
        let mut c1 = None;
        while child > first {
            child -= 1;
            c1 = c0;
            c0 = Some(child);
            child = self.ast.first_descendant(child);
        }
        (c0, c1)
    }

    #[cold]
    fn children_overflow(&self, inline: [u32; 8], mut child: u32, first: u32) -> SmallChildren {
        let mut vec = Vec::with_capacity(16);
        for i in (0..8).rev() {
            vec.push(inline[i]);
        }
        vec.push(child);
        child = self.ast.first_descendant(child);
        while child > first {
            child -= 1;
            vec.push(child);
            child = self.ast.first_descendant(child);
        }
        vec.reverse();
        SmallChildren {
            inline,
            start: 0,
            end: 0,
            overflow: Some(vec),
        }
    }

    #[inline]
    pub fn children(&self, node: u32) -> SmallChildren {
        let first = self.ast.first_descendant(node);
        if first == node {
            return SmallChildren::new();
        }
        let mut inline = [0u32; 8];
        let mut pos = 8usize;
        let mut child = node;
        while child > first {
            child -= 1;
            if pos > 0 {
                pos -= 1;
                inline[pos] = child;
            } else {
                return self.children_overflow(inline, child, first);
            }
            child = self.ast.first_descendant(child);
        }
        SmallChildren {
            inline,
            start: pos as u8,
            end: 8,
            overflow: None,
        }
    }

    #[inline(always)]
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
