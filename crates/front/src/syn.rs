use nanorust_syntax::{Ast, N, T, Tokens};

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

    pub fn children(&self, node: u32) -> Vec<u32> {
        let mut out = Vec::new();
        self.ast.children(node, &mut out);
        out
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
            if self.tok(token) == keyword && matches!(self.tok(token + 1), T::Ident | T::RawIdent) {
                return Some(token + 1);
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
