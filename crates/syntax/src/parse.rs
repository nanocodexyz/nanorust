use crate::ast::{Ast, N, ParseError};
use crate::lex::Tokens;
use crate::token::{Edition, T};

pub struct Stop;
pub type R = Result<(), Stop>;

pub const DEPTH_MAX: u32 = 4096;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ctx {
    Mod,
    Trait,
    Impl,
    Foreign,
    Block,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PathStyle {
    Expr,
    Type,
    Mod,
}

pub struct P<'a> {
    pub k: &'a [T],
    pub s: &'a [u32],
    pub e: &'a [u32],
    pub src: &'a [u8],
    pub pos: usize,
    pub last: usize,
    pub ast: &'a mut Ast,
    ast_len: usize,
    ast_cap: usize,
    ast_kind: *mut N,
    ast_lo: *mut u32,
    ast_hi: *mut u32,
    ast_size: *mut u32,
    pub edition: Edition,
    pub depth: u32,
}

impl Drop for P<'_> {
    #[inline(always)]
    fn drop(&mut self) {
        unsafe {
            self.ast.kind.set_len(self.ast_len);
            self.ast.lo.set_len(self.ast_len);
            self.ast.hi.set_len(self.ast_len);
            self.ast.size.set_len(self.ast_len);
        }
    }
}

pub fn parse(tokens: &Tokens, source: &str, edition: Edition, ast: &mut Ast) {
    ast.clear();
    assert!(!tokens.kind.is_empty());
    assert!(tokens.kind.len() == tokens.start.len() && tokens.kind.len() == tokens.end.len());
    let last = tokens.kind.len() - 1;
    assert!(tokens.kind[last] == T::Eof);
    if let Some(error) = tokens.errors.first() {
        let token = tokens.start.partition_point(|&start| start < error.offset) as u32;
        ast.error = Some(ParseError { token, what: error.what });
        return;
    }
    let estimate = tokens.kind.len() + 32;
    let mut p = P::new(tokens, source, edition, 0, ast, estimate);
    let _ = p.file();
}

impl<'a> P<'a> {
    fn new(tokens: &'a Tokens, source: &'a str, edition: Edition, pos: usize, ast: &'a mut Ast, reserve: usize) -> Self {
        let ast_len = ast.kind.len();
        if ast.kind.capacity() < ast_len + reserve {
            ast.kind.reserve(reserve);
        }
        if ast.lo.capacity() < ast_len + reserve {
            ast.lo.reserve(reserve);
        }
        if ast.hi.capacity() < ast_len + reserve {
            ast.hi.reserve(reserve);
        }
        if ast.size.capacity() < ast_len + reserve {
            ast.size.reserve(reserve);
        }
        let ast_cap = ast
            .kind
            .capacity()
            .min(ast.lo.capacity())
            .min(ast.hi.capacity())
            .min(ast.size.capacity());
        let ast_kind = ast.kind.as_mut_ptr();
        let ast_lo = ast.lo.as_mut_ptr();
        let ast_hi = ast.hi.as_mut_ptr();
        let ast_size = ast.size.as_mut_ptr();
        P {
            k: &tokens.kind,
            s: &tokens.start,
            e: &tokens.end,
            src: source.as_bytes(),
            pos,
            last: tokens.kind.len() - 1,
            ast,
            ast_len,
            ast_cap,
            ast_kind,
            ast_lo,
            ast_hi,
            ast_size,
            edition,
            depth: 0,
        }
    }

    #[cold]
    #[inline(never)]
    fn grow_ast(&mut self) {
        let target = (self.ast_cap.max(32) * 2).max(self.ast_len + 64);
        let add = target - self.ast_len;
        unsafe {
            self.ast.kind.set_len(self.ast_len);
            self.ast.lo.set_len(self.ast_len);
            self.ast.hi.set_len(self.ast_len);
            self.ast.size.set_len(self.ast_len);
        }
        self.ast.kind.reserve(add);
        self.ast.lo.reserve(add);
        self.ast.hi.reserve(add);
        self.ast.size.reserve(add);
        self.ast_kind = self.ast.kind.as_mut_ptr();
        self.ast_lo = self.ast.lo.as_mut_ptr();
        self.ast_hi = self.ast.hi.as_mut_ptr();
        self.ast_size = self.ast.size.as_mut_ptr();
        self.ast_cap = self
            .ast
            .kind
            .capacity()
            .min(self.ast.lo.capacity())
            .min(self.ast.hi.capacity())
            .min(self.ast.size.capacity());
    }

    #[inline(always)]
    pub fn last_kind(&self) -> N {
        debug_assert!(self.ast_len > 0);
        unsafe { *self.ast_kind.add(self.ast_len - 1) }
    }

    #[inline(always)]
    pub fn set_last_kind(&mut self, kind: N) {
        debug_assert!(self.ast_len > 0);
        unsafe {
            *self.ast_kind.add(self.ast_len - 1) = kind;
        }
    }

    #[inline(always)]
    pub fn pop_last(&mut self) -> N {
        debug_assert!(self.ast_len > 0);
        self.ast_len -= 1;
        unsafe { *self.ast_kind.add(self.ast_len) }
    }

    #[inline(always)]
    pub fn prepend_attrs_to_last(&mut self, attrs: usize, lo: usize) {
        debug_assert!(self.ast_len > 0);
        let last = self.ast_len - 1;
        unsafe {
            *self.ast_size.add(last) += attrs as u32;
            *self.ast_lo.add(last) = lo as u32;
        }
    }

    #[inline(always)]
    pub fn k(&self) -> T {
        unsafe { *self.k.get_unchecked(self.pos) }
    }

    #[inline(always)]
    pub fn nth(&self, n: usize) -> T {
        let at = (self.pos + n).min(self.last);
        unsafe { *self.k.get_unchecked(at) }
    }

    #[inline(always)]
    pub fn next_k(&self) -> T {
        debug_assert!(self.pos < self.last);
        unsafe { *self.k.get_unchecked(self.pos + 1) }
    }

    #[inline(always)]
    pub fn joint(&self, at: usize) -> bool {
        at < self.last && unsafe { *self.e.get_unchecked(at) == *self.s.get_unchecked(at + 1) }
    }

    #[inline(always)]
    pub fn joint_here(&self) -> bool {
        debug_assert!(self.pos < self.last);
        unsafe { *self.e.get_unchecked(self.pos) == *self.s.get_unchecked(self.pos + 1) }
    }

    #[inline(always)]
    pub fn at(&self, t: T) -> bool {
        self.k() == t
    }

    #[inline(always)]
    pub fn at2(&self, a: T, b: T) -> bool {
        self.k() == a && self.nth(1) == b && self.joint(self.pos)
    }

    #[inline(always)]
    pub fn at3(&self, a: T, b: T, c: T) -> bool {
        self.at2(a, b) && self.nth(2) == c && self.joint(self.pos + 1)
    }

    #[inline(always)]
    pub fn bump(&mut self) {
        debug_assert!(self.pos < self.last);
        self.pos += 1;
    }

    #[inline(always)]
    pub fn eat(&mut self, t: T) -> bool {
        if self.at(t) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    #[inline(always)]
    pub fn eat2(&mut self, a: T, b: T) -> bool {
        if self.at2(a, b) {
            self.pos += 2;
            true
        } else {
            false
        }
    }

    #[inline(always)]
    pub fn expect(&mut self, t: T, what: &'static str) -> R {
        if self.eat(t) { Ok(()) } else { self.err(what) }
    }

    #[cold]
    #[inline(never)]
    pub fn err<X>(&mut self, what: &'static str) -> Result<X, Stop> {
        if self.ast.error.is_none() {
            self.ast.error = Some(ParseError {
                token: self.pos as u32,
                what,
            });
        }
        Err(Stop)
    }

    #[inline(always)]
    pub fn text(&self, at: usize) -> &'a [u8] {
        let s = unsafe { *self.s.get_unchecked(at) } as usize;
        let e = unsafe { *self.e.get_unchecked(at) } as usize;
        unsafe { self.src.get_unchecked(s..e) }
    }

    #[inline(always)]
    pub fn at_word(&self, word: &[u8]) -> bool {
        self.k() == T::Ident && self.text(self.pos) == word
    }

    #[inline(always)]
    pub fn nth_word(&self, n: usize, word: &[u8]) -> bool {
        self.nth(n) == T::Ident && self.text(self.pos + n) == word
    }

    #[inline(always)]
    pub fn mark(&self) -> usize {
        self.ast_len
    }

    #[inline(always)]
    pub fn ensure_ast(&mut self, need: usize) {
        if self.ast_len + need > self.ast_cap {
            self.grow_ast();
        }
    }

    #[inline(always)]
    pub fn finish(&mut self, kind: N, mark: usize, lo: usize) {
        let len = self.ast_len;
        if len == self.ast_cap {
            self.grow_ast();
        }
        let size = (len - mark + 1) as u32;
        unsafe {
            self.ast_kind.add(len).write(kind);
            self.ast_lo.add(len).write(lo as u32);
            self.ast_hi.add(len).write(self.pos as u32);
            self.ast_size.add(len).write(size);
        }
        self.ast_len = len + 1;
    }

    #[inline(always)]
    pub fn emit_ident_path_wrap(&mut self, wrapper: N) {
        self.ensure_ast(3);
        let len = self.ast_len;
        let lo = self.pos as u32;
        let hi = lo + 1;
        self.pos = hi as usize;
        unsafe {
            self.ast_kind.add(len).write(N::PathSeg);
            self.ast_lo.add(len).write(lo);
            self.ast_hi.add(len).write(hi);
            self.ast_size.add(len).write(1);
            self.ast_kind.add(len + 1).write(N::Path);
            self.ast_lo.add(len + 1).write(lo);
            self.ast_hi.add(len + 1).write(hi);
            self.ast_size.add(len + 1).write(2);
            self.ast_kind.add(len + 2).write(wrapper);
            self.ast_lo.add(len + 2).write(lo);
            self.ast_hi.add(len + 2).write(hi);
            self.ast_size.add(len + 2).write(3);
        }
        self.ast_len = len + 3;
    }

    #[inline(always)]
    pub fn emit_ident_path(&mut self) {
        self.ensure_ast(2);
        let len = self.ast_len;
        let lo = self.pos as u32;
        let hi = lo + 1;
        self.pos = hi as usize;
        unsafe {
            self.ast_kind.add(len).write(N::PathSeg);
            self.ast_lo.add(len).write(lo);
            self.ast_hi.add(len).write(hi);
            self.ast_size.add(len).write(1);
            self.ast_kind.add(len + 1).write(N::Path);
            self.ast_lo.add(len + 1).write(lo);
            self.ast_hi.add(len + 1).write(hi);
            self.ast_size.add(len + 1).write(2);
        }
        self.ast_len = len + 2;
    }

    #[inline(always)]
    pub fn emit_ident_field(&mut self) {
        self.ensure_ast(4);
        let len = self.ast_len;
        let lo = self.pos as u32;
        let hi1 = lo + 1;
        let hi = lo + 3;
        self.pos = hi as usize;
        unsafe {
            self.ast_kind.add(len).write(N::PathSeg);
            self.ast_lo.add(len).write(lo);
            self.ast_hi.add(len).write(hi1);
            self.ast_size.add(len).write(1);
            self.ast_kind.add(len + 1).write(N::Path);
            self.ast_lo.add(len + 1).write(lo);
            self.ast_hi.add(len + 1).write(hi1);
            self.ast_size.add(len + 1).write(2);
            self.ast_kind.add(len + 2).write(N::ExprPath);
            self.ast_lo.add(len + 2).write(lo);
            self.ast_hi.add(len + 2).write(hi1);
            self.ast_size.add(len + 2).write(3);
            self.ast_kind.add(len + 3).write(N::ExprField);
            self.ast_lo.add(len + 3).write(lo);
            self.ast_hi.add(len + 3).write(hi);
            self.ast_size.add(len + 3).write(4);
        }
        self.ast_len = len + 4;
    }

    #[inline(always)]
    pub fn emit_ident_path2(&mut self) {
        self.ensure_ast(3);
        let len = self.ast_len;
        let lo = self.pos as u32;
        let hi1 = lo + 1;
        let lo2 = lo + 3;
        let hi = lo + 4;
        self.pos = hi as usize;
        unsafe {
            self.ast_kind.add(len).write(N::PathSeg);
            self.ast_lo.add(len).write(lo);
            self.ast_hi.add(len).write(hi1);
            self.ast_size.add(len).write(1);
            self.ast_kind.add(len + 1).write(N::PathSeg);
            self.ast_lo.add(len + 1).write(lo2);
            self.ast_hi.add(len + 1).write(hi);
            self.ast_size.add(len + 1).write(1);
            self.ast_kind.add(len + 2).write(N::Path);
            self.ast_lo.add(len + 2).write(lo);
            self.ast_hi.add(len + 2).write(hi);
            self.ast_size.add(len + 2).write(3);
        }
        self.ast_len = len + 3;
    }

    #[inline(always)]
    pub fn emit_ident_path2_wrap(&mut self, wrapper: N) {
        self.ensure_ast(4);
        let len = self.ast_len;
        let lo = self.pos as u32;
        let hi1 = lo + 1;
        let lo2 = lo + 3;
        let hi = lo + 4;
        self.pos = hi as usize;
        unsafe {
            self.ast_kind.add(len).write(N::PathSeg);
            self.ast_lo.add(len).write(lo);
            self.ast_hi.add(len).write(hi1);
            self.ast_size.add(len).write(1);
            self.ast_kind.add(len + 1).write(N::PathSeg);
            self.ast_lo.add(len + 1).write(lo2);
            self.ast_hi.add(len + 1).write(hi);
            self.ast_size.add(len + 1).write(1);
            self.ast_kind.add(len + 2).write(N::Path);
            self.ast_lo.add(len + 2).write(lo);
            self.ast_hi.add(len + 2).write(hi);
            self.ast_size.add(len + 2).write(3);
            self.ast_kind.add(len + 3).write(wrapper);
            self.ast_lo.add(len + 3).write(lo);
            self.ast_hi.add(len + 3).write(hi);
            self.ast_size.add(len + 3).write(4);
        }
        self.ast_len = len + 4;
    }

    #[inline(always)]
    pub fn emit_ref_ident_ty(&mut self, has_mut: bool) {
        self.ensure_ast(4);
        let len = self.ast_len;
        let lo = self.pos as u32;
        let ident_lo = lo + 1 + has_mut as u32;
        let hi = ident_lo + 1;
        self.pos = hi as usize;
        unsafe {
            self.ast_kind.add(len).write(N::PathSeg);
            self.ast_lo.add(len).write(ident_lo);
            self.ast_hi.add(len).write(hi);
            self.ast_size.add(len).write(1);
            self.ast_kind.add(len + 1).write(N::Path);
            self.ast_lo.add(len + 1).write(ident_lo);
            self.ast_hi.add(len + 1).write(hi);
            self.ast_size.add(len + 1).write(2);
            self.ast_kind.add(len + 2).write(N::TyPath);
            self.ast_lo.add(len + 2).write(ident_lo);
            self.ast_hi.add(len + 2).write(hi);
            self.ast_size.add(len + 2).write(3);
            self.ast_kind.add(len + 3).write(N::TyRef);
            self.ast_lo.add(len + 3).write(lo);
            self.ast_hi.add(len + 3).write(hi);
            self.ast_size.add(len + 3).write(4);
        }
        self.ast_len = len + 4;
    }

    #[inline(always)]
    pub fn leaf(&mut self, kind: N) {
        let len = self.ast_len;
        if len == self.ast_cap {
            self.grow_ast();
        }
        let lo = self.pos as u32;
        let hi = lo + 1;
        self.pos = hi as usize;
        unsafe {
            self.ast_kind.add(len).write(kind);
            self.ast_lo.add(len).write(lo);
            self.ast_hi.add(len).write(hi);
            self.ast_size.add(len).write(1);
        }
        self.ast_len = len + 1;
    }

    #[inline(always)]
    pub fn leaf2(&mut self, kind: N) {
        let len = self.ast_len;
        if len == self.ast_cap {
            self.grow_ast();
        }
        let lo = self.pos as u32;
        let hi = lo + 2;
        self.pos = hi as usize;
        unsafe {
            self.ast_kind.add(len).write(kind);
            self.ast_lo.add(len).write(lo);
            self.ast_hi.add(len).write(hi);
            self.ast_size.add(len).write(1);
        }
        self.ast_len = len + 1;
    }

    #[inline]
    pub fn empty(&mut self, kind: N) {
        let mark = self.mark();
        let lo = self.pos;
        self.finish(kind, mark, lo);
    }

    #[inline]
    pub fn enter(&mut self) -> R {
        self.depth += 1;
        if self.depth > DEPTH_MAX {
            return self.err("nesting too deep");
        }
        Ok(())
    }

    #[inline]
    pub fn leave(&mut self) {
        self.depth -= 1;
    }

    #[inline]
    pub fn is_ident(t: T) -> bool {
        t == T::Ident || t == T::RawIdent
    }

    #[inline]
    pub fn at_ident(&self) -> bool {
        P::is_ident(self.k())
    }

    #[inline]
    pub fn ident(&mut self) -> R {
        if self.at_ident() {
            self.bump();
            Ok(())
        } else {
            self.err("expected identifier")
        }
    }

    #[inline]
    pub fn at_path_sep(&self) -> bool {
        self.at2(T::Colon, T::Colon)
    }

    #[inline]
    pub fn nth_path_sep(&self, n: usize) -> bool {
        self.nth(n) == T::Colon && self.nth(n + 1) == T::Colon && self.joint(self.pos + n)
    }

    #[inline]
    pub fn skip_group(&mut self) -> R {
        let mut stack = [T::Eof; 32];
        let mut pos = self.pos;
        let k = self.k;
        let first = unsafe { *k.get_unchecked(pos) };
        let close = match first {
            T::OpenParen => T::CloseParen,
            T::OpenBracket => T::CloseBracket,
            T::OpenBrace => T::CloseBrace,
            T::CloseParen | T::CloseBracket | T::CloseBrace => {
                return self.err("unbalanced delimiter");
            }
            T::Eof => {
                return self.err("unclosed delimiter");
            }
            _ => {
                self.pos = pos + 1;
                return Ok(());
            }
        };
        stack[0] = close;
        let mut sp = 1usize;
        pos += 1;
        loop {
            let mut t = unsafe { *k.get_unchecked(pos) };
            while (t as u8).wrapping_sub(T::OpenParen as u8) > 5 && t != T::Eof {
                pos += 1;
                t = unsafe { *k.get_unchecked(pos) };
            }
            match t {
                T::OpenParen => {
                    if sp < 32 {
                        stack[sp] = T::CloseParen;
                        sp += 1;
                    } else {
                        self.pos = pos;
                        return self.skip_group_deep(&stack, sp);
                    }
                }
                T::OpenBracket => {
                    if sp < 32 {
                        stack[sp] = T::CloseBracket;
                        sp += 1;
                    } else {
                        self.pos = pos;
                        return self.skip_group_deep(&stack, sp);
                    }
                }
                T::OpenBrace => {
                    if sp < 32 {
                        stack[sp] = T::CloseBrace;
                        sp += 1;
                    } else {
                        self.pos = pos;
                        return self.skip_group_deep(&stack, sp);
                    }
                }
                T::CloseParen | T::CloseBracket | T::CloseBrace => {
                    if stack[sp - 1] != t {
                        self.pos = pos;
                        return self.err("unbalanced delimiter");
                    }
                    sp -= 1;
                    if sp == 0 {
                        self.pos = pos + 1;
                        return Ok(());
                    }
                }
                _ => {
                    self.pos = pos;
                    return self.err("unclosed delimiter");
                }
            }
            pos += 1;
        }
    }

    #[cold]
    fn skip_group_deep(&mut self, prefix: &[T], sp: usize) -> R {
        let base = self.ast.delimiters.len();
        self.ast.delimiters.extend_from_slice(&prefix[..sp]);
        loop {
            let t = self.k();
            match t {
                T::OpenParen => self.ast.delimiters.push(T::CloseParen),
                T::OpenBracket => self.ast.delimiters.push(T::CloseBracket),
                T::OpenBrace => self.ast.delimiters.push(T::CloseBrace),
                T::CloseParen | T::CloseBracket | T::CloseBrace => {
                    if self.ast.delimiters.len() == base || self.ast.delimiters.pop() != Some(t) {
                        self.ast.delimiters.truncate(base);
                        return self.err("unbalanced delimiter");
                    }
                }
                T::Eof => {
                    self.ast.delimiters.truncate(base);
                    return self.err("unclosed delimiter");
                }
                _ => {}
            }
            self.bump();
            if self.ast.delimiters.len() == base {
                return Ok(());
            }
        }
    }

    pub fn mac_args(&mut self) -> R {
        if !self.k().is_open() {
            return self.err("expected delimited token tree");
        }
        let mark = self.mark();
        let lo = self.pos;
        self.skip_group()?;
        self.finish(N::MacArgs, mark, lo);
        Ok(())
    }

    fn file(&mut self) -> R {
        let mark = self.mark();
        self.inner_attrs()?;
        while !self.at(T::Eof) {
            self.item(Ctx::Mod)?;
        }
        self.finish(N::File, mark, 0);
        Ok(())
    }

    #[inline(always)]
    pub fn inner_attrs(&mut self) -> R {
        let t = self.k();
        if t != T::Pound && !t.is_doc() {
            return Ok(());
        }
        self.inner_attrs_slow()
    }

    #[cold]
    fn inner_attrs_slow(&mut self) -> R {
        loop {
            match self.k() {
                T::DocInnerLine | T::DocInnerBlock => self.leaf(N::InnerAttr),
                T::Pound if self.nth(1) == T::Bang && self.nth(2) == T::OpenBracket => {
                    let mark = self.mark();
                    let lo = self.pos;
                    self.pos += 2;
                    self.attr_body()?;
                    self.finish(N::InnerAttr, mark, lo);
                }
                _ => return Ok(()),
            }
        }
    }

    #[inline(always)]
    pub fn outer_attrs(&mut self) -> R {
        let t = self.k();
        if t != T::Pound && !t.is_doc() {
            return Ok(());
        }
        self.outer_attrs_slow()
    }

    #[cold]
    fn outer_attrs_slow(&mut self) -> R {
        loop {
            match self.k() {
                T::DocOuterLine | T::DocOuterBlock => self.leaf(N::DocAttr),
                T::Pound if self.nth(1) == T::OpenBracket => {
                    let mark = self.mark();
                    let lo = self.pos;
                    self.pos += 1;
                    self.attr_body()?;
                    self.finish(N::Attr, mark, lo);
                }
                T::DocInnerLine | T::DocInnerBlock => return self.err("inner doc comment in outer position"),
                _ => return Ok(()),
            }
        }
    }

    fn attr_body(&mut self) -> R {
        self.expect(T::OpenBracket, "expected [")?;
        if self.at(T::KwUnsafe) && self.nth(1) == T::OpenParen {
            self.pos += 2;
            self.attr_item()?;
            self.expect(T::CloseParen, "expected )")?;
        } else {
            self.attr_item()?;
        }
        self.expect(T::CloseBracket, "expected ]")
    }

    pub fn meta(&mut self) -> R {
        self.attr_item()
    }

    fn attr_item(&mut self) -> R {
        self.path(PathStyle::Mod)?;
        if self.k().is_open() {
            self.mac_args()?;
        } else if self.at(T::Eq) && !self.at2(T::Eq, T::Gt) && !self.at2(T::Eq, T::Eq) {
            let mark = self.mark();
            let lo = self.pos;
            self.bump();
            self.expr()?;
            self.finish(N::AttrEq, mark, lo);
        }
        Ok(())
    }

    #[inline(always)]
    pub fn vis(&mut self) -> R {
        let t = self.k();
        if t != T::KwPub && t != T::KwCrate {
            return Ok(());
        }
        self.vis_slow()
    }

    fn vis_slow(&mut self) -> R {
        if self.at(T::KwCrate) && !self.nth_path_sep(1) && self.nth(1) != T::OpenParen && self.nth(1) != T::Bang {
            return self.err("crate visibility is unstable");
        }
        if !self.at(T::KwPub) {
            return Ok(());
        }
        let mark = self.mark();
        let lo = self.pos;
        self.bump();
        if self.at(T::OpenParen) {
            let next = self.nth(1);
            if matches!(next, T::KwCrate | T::KwSelfValue | T::KwSuper) && self.nth(2) == T::CloseParen {
                self.pos += 3;
            } else if next == T::KwIn {
                self.pos += 2;
                self.path(PathStyle::Mod)?;
                self.expect(T::CloseParen, "expected )")?;
            }
        }
        self.finish(N::Vis, mark, lo);
        Ok(())
    }

    pub fn at_item_start(&self) -> bool {
        let mut at = self.pos;
        if self.k[at] == T::KwPub {
            return true;
        }
        let word = |p: &P, at: usize, w: &[u8]| p.k[at] == T::Ident && p.text(at) == w;
        let kind_at = |at: usize| if at < self.last { self.k[at] } else { T::Eof };
        loop {
            match kind_at(at) {
                T::KwFn | T::KwUse | T::KwMod | T::KwStruct | T::KwEnum | T::KwTrait | T::KwImpl | T::KwType | T::KwExtern | T::KwMacro => {
                    if kind_at(at) == T::KwExtern && kind_at(at + 1) == T::Ident && at > self.pos {
                        return true;
                    }
                    if kind_at(at) == T::KwMacro && !P::is_ident(kind_at(at + 1)) {
                        return false;
                    }
                    return true;
                }
                T::KwStatic => {
                    let next = kind_at(at + 1);
                    return P::is_ident(next) || next == T::KwMut;
                }
                T::KwGen => {
                    return kind_at(at + 1) == T::KwFn;
                }
                T::KwConst => {
                    let next = kind_at(at + 1);
                    if next == T::OpenBrace {
                        return false;
                    }
                    if P::is_ident(next) || next == T::KwUnderscore {
                        return true;
                    }
                    at += 1;
                }
                T::KwUnsafe => {
                    let next = kind_at(at + 1);
                    if next == T::OpenBrace {
                        return false;
                    }
                    at += 1;
                }
                T::KwAsync => {
                    let next = kind_at(at + 1);
                    if next == T::OpenBrace || next == T::KwMove || next == T::Or || next == T::KwGen {
                        if next == T::KwGen && kind_at(at + 2) == T::KwFn {
                            return true;
                        }
                        return false;
                    }
                    at += 1;
                }
                T::Ident => {
                    if word(self, at, b"union") && P::is_ident(kind_at(at + 1)) {
                        return true;
                    }
                    if word(self, at, b"auto") && kind_at(at + 1) == T::KwTrait {
                        return true;
                    }
                    if word(self, at, b"macro_rules") && kind_at(at + 1) == T::Bang && P::is_ident(kind_at(at + 2)) {
                        return true;
                    }
                    if word(self, at, b"safe") && matches!(kind_at(at + 1), T::KwFn | T::KwStatic | T::KwExtern) {
                        return true;
                    }
                    if word(self, at, b"default")
                        && matches!(
                            kind_at(at + 1),
                            T::KwFn | T::KwType | T::KwConst | T::KwUnsafe | T::KwImpl | T::KwAsync | T::KwExtern
                        )
                    {
                        return true;
                    }
                    return false;
                }
                _ => return false,
            }
        }
    }

    pub fn item(&mut self, ctx: Ctx) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.outer_attrs()?;
        let kind = self.item_rest(ctx)?;
        self.finish(kind, mark, lo);
        Ok(())
    }

    fn item_rest(&mut self, ctx: Ctx) -> Result<N, Stop> {
        self.enter()?;
        let kind = self.item_kind(ctx);
        self.leave();
        kind
    }

    #[inline]
    fn at_fn_qualified(&self) -> bool {
        let mut at = 0;
        loop {
            match self.nth(at) {
                T::KwFn => return true,
                T::KwConst | T::KwAsync | T::KwUnsafe | T::KwGen => at += 1,
                T::Ident if self.nth_word(at, b"safe") => at += 1,
                T::KwExtern => {
                    at += 1;
                    if matches!(self.nth(at), T::Str | T::RawStr) {
                        at += 1;
                    }
                }
                _ => return false,
            }
        }
    }

    fn item_kind(&mut self, ctx: Ctx) -> Result<N, Stop> {
        self.vis()?;
        if self.at(T::Ident) {
            if matches!(
                self.nth(1),
                T::KwFn | T::KwType | T::KwConst | T::KwUnsafe | T::KwImpl | T::KwAsync | T::KwExtern | T::KwPub
            ) && self.at_word(b"default")
            {
                self.bump();
            }
            if self.at(T::Ident) && self.at_word(b"final") {
                self.bump();
            }
        }
        match self.k() {
            T::KwUse => {
                self.bump();
                self.use_tree()?;
                self.expect(T::Semi, "expected ; after use")?;
                return Ok(N::ItemUse);
            }
            T::KwExtern if self.nth(1) == T::KwCrate => {
                self.pos += 2;
                if self.at(T::KwSelfValue) {
                    self.bump();
                } else {
                    self.ident()?;
                }
                if self.eat(T::KwAs) && !self.eat(T::KwUnderscore) {
                    self.ident()?;
                }
                self.expect(T::Semi, "expected ; after extern crate")?;
                return Ok(N::ItemExternCrate);
            }
            T::KwExtern if self.nth(1) == T::OpenBrace || (matches!(self.nth(1), T::Str | T::RawStr) && self.nth(2) == T::OpenBrace) => {
                self.extern_block()?;
                return Ok(N::ItemExternBlock);
            }
            T::KwUnsafe
                if self.nth(1) == T::KwExtern
                    && (self.nth(2) == T::OpenBrace || (matches!(self.nth(2), T::Str | T::RawStr) && self.nth(3) == T::OpenBrace)) =>
            {
                self.bump();
                self.extern_block()?;
                return Ok(N::ItemExternBlock);
            }
            T::KwConst if (P::is_ident(self.nth(1)) || self.nth(1) == T::KwUnderscore) && !self.at_fn_qualified() => {
                self.bump();
                self.bump();
                self.generics_opt()?;
                if self.eat(T::Colon) {
                    self.ty()?;
                }
                if self.eat(T::Eq) {
                    self.expr()?;
                }
                self.where_opt()?;
                self.expect(T::Semi, "expected ; after const")?;
                return Ok(N::ItemConst);
            }
            T::KwStatic | T::KwUnsafe | T::Ident if self.at_static() => {
                if !self.at(T::KwStatic) {
                    self.bump();
                }
                self.bump();
                self.eat(T::KwMut);
                self.ident()?;
                if self.eat(T::Colon) {
                    self.ty()?;
                }
                if self.eat(T::Eq) {
                    self.expr()?;
                }
                self.expect(T::Semi, "expected ; after static")?;
                return Ok(N::ItemStatic);
            }
            _ => {}
        }
        if self.at_fn_qualified() {
            self.fn_item(ctx)?;
            return Ok(N::ItemFn);
        }
        let unsafe_prefix = self.at(T::KwUnsafe);
        if unsafe_prefix {
            self.bump();
        }
        match self.k() {
            T::KwImpl => {
                self.impl_item()?;
                return Ok(N::ItemImpl);
            }
            T::KwConst if self.nth(1) == T::KwImpl => {
                self.bump();
                self.impl_item()?;
                return Ok(N::ItemImpl);
            }
            T::KwTrait => return self.trait_item(),
            T::Ident if self.nth(1) == T::KwTrait && self.at_word(b"auto") => {
                self.bump();
                return self.trait_item();
            }
            T::KwConst if self.nth(1) == T::KwTrait => {
                self.bump();
                return self.trait_item();
            }
            T::KwMod => {
                self.bump();
                self.ident()?;
                if self.eat(T::Semi) {
                    return Ok(N::ItemMod);
                }
                self.expect(T::OpenBrace, "expected { or ; after mod")?;
                self.inner_attrs()?;
                while !self.at(T::CloseBrace) {
                    self.item(Ctx::Mod)?;
                }
                self.bump();
                return Ok(N::ItemMod);
            }
            _ => {}
        }
        if unsafe_prefix {
            return self.err("expected item after unsafe");
        }
        match self.k() {
            T::KwStruct => {
                self.bump();
                self.ident()?;
                self.generics_opt()?;
                self.where_opt()?;
                if self.eat(T::Semi) {
                    return Ok(N::ItemStruct);
                }
                if self.at(T::OpenParen) {
                    self.tuple_fields()?;
                    self.where_opt()?;
                    self.expect(T::Semi, "expected ; after tuple struct")?;
                } else {
                    self.named_fields()?;
                }
                Ok(N::ItemStruct)
            }
            T::Ident if P::is_ident(self.nth(1)) && self.at_word(b"union") => {
                self.bump();
                self.ident()?;
                self.generics_opt()?;
                self.where_opt()?;
                self.named_fields()?;
                Ok(N::ItemUnion)
            }
            T::KwEnum => {
                self.bump();
                self.ident()?;
                self.generics_opt()?;
                self.where_opt()?;
                self.expect(T::OpenBrace, "expected { after enum")?;
                while !self.at(T::CloseBrace) {
                    self.variant()?;
                    if !self.eat(T::Comma) {
                        break;
                    }
                }
                self.expect(T::CloseBrace, "expected } after variants")?;
                Ok(N::ItemEnum)
            }
            T::KwType => {
                self.bump();
                self.ident()?;
                self.generics_opt()?;
                if self.eat(T::Colon) {
                    self.bounds(true)?;
                }
                self.where_opt()?;
                if self.eat(T::Eq) {
                    self.ty()?;
                }
                self.where_opt()?;
                self.expect(T::Semi, "expected ; after type")?;
                Ok(N::ItemType)
            }
            T::Ident if self.nth(1) == T::Bang && P::is_ident(self.nth(2)) && self.at_word(b"macro_rules") => {
                self.pos += 3;
                let braces = self.at(T::OpenBrace);
                self.mac_args()?;
                if !braces {
                    self.expect(T::Semi, "expected ; after macro_rules")?;
                }
                Ok(N::ItemMacroRules)
            }
            T::KwMacro if P::is_ident(self.nth(1)) => {
                self.pos += 2;
                if self.at(T::OpenParen) {
                    self.mac_args()?;
                }
                if !self.at(T::OpenBrace) {
                    return self.err("expected { in macro definition");
                }
                self.mac_args()?;
                Ok(N::ItemMacro)
            }
            _ if self.at_path_start() => {
                self.path(PathStyle::Mod)?;
                if !self.eat(T::Bang) {
                    return self.err("expected item");
                }
                let braces = self.at(T::OpenBrace);
                self.mac_args()?;
                if !braces {
                    self.expect(T::Semi, "expected ; after macro invocation")?;
                }
                let _ = ctx;
                Ok(N::ItemMacCall)
            }
            _ => self.err("expected item"),
        }
    }

    #[inline]
    fn at_static(&self) -> bool {
        match self.k() {
            T::KwStatic => !matches!(self.nth(1), T::Or | T::KwMove) && !self.at2(T::Or, T::Or),
            T::KwUnsafe => self.nth(1) == T::KwStatic,
            T::Ident => self.nth(1) == T::KwStatic && self.at_word(b"safe"),
            _ => false,
        }
    }

    #[inline]
    pub fn at_path_start(&self) -> bool {
        match self.k() {
            T::Ident | T::RawIdent | T::KwSelfValue | T::KwSelfType | T::KwSuper | T::KwCrate | T::Lt => true,
            T::Colon => self.at_path_sep(),
            T::Dollar => self.nth(1) == T::KwCrate,
            _ => false,
        }
    }

    fn extern_block(&mut self) -> R {
        self.bump();
        if matches!(self.k(), T::Str | T::RawStr) {
            self.leaf(N::Abi);
        }
        self.expect(T::OpenBrace, "expected { after extern")?;
        self.inner_attrs()?;
        while !self.at(T::CloseBrace) {
            self.item(Ctx::Foreign)?;
        }
        self.bump();
        Ok(())
    }

    fn fn_item(&mut self, ctx: Ctx) -> R {
        loop {
            match self.k() {
                T::KwFn => break,
                T::KwExtern => {
                    self.bump();
                    if matches!(self.k(), T::Str | T::RawStr) {
                        self.leaf(N::Abi);
                    }
                }
                _ => self.bump(),
            }
        }
        self.bump();
        self.ident()?;
        self.generics_opt()?;
        self.fn_params(ctx == Ctx::Trait && self.edition == Edition::E2015, false)?;
        self.ret_ty(true)?;
        self.where_opt()?;
        if self.eat(T::Semi) {
            return Ok(());
        }
        self.block()
    }

    pub fn fn_params(&mut self, anonymous: bool, closure_like: bool) -> R {
        let _ = closure_like;
        self.expect(T::OpenParen, "expected ( for parameters")?;
        while !self.at(T::CloseParen) {
            self.param(anonymous)?;
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::CloseParen, "expected ) after parameters")
    }

    #[inline]
    fn at_self_param(&self) -> Option<usize> {
        let mut at = 0;
        if self.nth(at) == T::And {
            at += 1;
            if matches!(self.nth(at), T::Lifetime | T::RawLifetime) {
                at += 1;
            }
            if self.nth(at) == T::KwMut {
                at += 1;
            }
            if self.nth(at) == T::KwSelfValue && !self.nth_path_sep(at + 1) {
                return Some(at + 1);
            }
            return None;
        }
        if self.nth(at) == T::KwMut {
            at += 1;
        }
        if self.nth(at) == T::KwSelfValue && !self.nth_path_sep(at + 1) {
            return Some(at + 1);
        }
        None
    }

    fn param(&mut self, anonymous: bool) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.outer_attrs()?;
        if let Some(length) = self.at_self_param() {
            let self_lo = self.pos;
            self.pos += length;
            let _ = self_lo;
            if self.eat(T::Colon) {
                self.ty()?;
            }
            self.finish(N::SelfParam, mark, lo);
            return Ok(());
        }
        if self.at3(T::Dot, T::Dot, T::Dot) {
            let inner = self.mark();
            let start = self.pos;
            self.pos += 3;
            self.finish(N::TyVarArgs, inner, start);
            self.finish(N::Variadic, mark, lo);
            return Ok(());
        }
        if anonymous && !self.at_named_param() {
            self.empty(N::PatMissing);
            self.ty()?;
            self.finish(N::Param, mark, lo);
            return Ok(());
        }
        self.pat_no_top_alt()?;
        self.expect(T::Colon, "expected : in parameter")?;
        if self.at3(T::Dot, T::Dot, T::Dot) {
            let inner = self.mark();
            let start = self.pos;
            self.pos += 3;
            self.finish(N::TyVarArgs, inner, start);
            self.finish(N::Variadic, mark, lo);
            return Ok(());
        }
        self.ty()?;
        self.finish(N::Param, mark, lo);
        Ok(())
    }

    pub fn at_named_param(&self) -> bool {
        let mut at = 0;
        while matches!(self.nth(at), T::And | T::KwMut) {
            at += 1;
            if self.nth(at - 1) == T::And && matches!(self.nth(at), T::Lifetime | T::RawLifetime) {
                return false;
            }
        }
        (P::is_ident(self.nth(at)) || self.nth(at) == T::KwUnderscore) && self.nth(at + 1) == T::Colon && !self.nth_path_sep(at + 1)
    }

    #[inline(always)]
    pub fn ret_ty(&mut self, allow_plus: bool) -> R {
        if !self.at(T::Minus) {
            return Ok(());
        }
        self.ret_ty_slow(allow_plus)
    }

    fn ret_ty_slow(&mut self, allow_plus: bool) -> R {
        if self.at2(T::Minus, T::Gt) {
            let mark = self.mark();
            let lo = self.pos;
            self.pos += 2;
            self.ty_with(allow_plus)?;
            self.finish(N::RetTy, mark, lo);
        }
        Ok(())
    }

    fn named_fields(&mut self) -> R {
        self.expect(T::OpenBrace, "expected {")?;
        while !self.at(T::CloseBrace) {
            let mark = self.mark();
            let lo = self.pos;
            self.outer_attrs()?;
            self.vis()?;
            if self.at(T::KwUnsafe) {
                self.bump();
            }
            if self.at(T::KwUnderscore) {
                self.bump();
            } else {
                self.ident()?;
            }
            self.expect(T::Colon, "expected : in field")?;
            self.ty()?;
            if self.eat(T::Eq) {
                self.expr()?;
            }
            self.finish(N::NamedField, mark, lo);
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::CloseBrace, "expected } after fields")
    }

    fn tuple_fields(&mut self) -> R {
        self.expect(T::OpenParen, "expected (")?;
        while !self.at(T::CloseParen) {
            let mark = self.mark();
            let lo = self.pos;
            self.outer_attrs()?;
            self.vis()?;
            self.ty()?;
            self.finish(N::TupleField, mark, lo);
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::CloseParen, "expected ) after fields")
    }

    fn variant(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.outer_attrs()?;
        self.vis()?;
        self.ident()?;
        if self.at(T::OpenBrace) {
            self.named_fields()?;
        } else if self.at(T::OpenParen) {
            self.tuple_fields()?;
        }
        if self.at(T::Eq) {
            let inner = self.mark();
            let start = self.pos;
            self.bump();
            self.expr()?;
            self.finish(N::Discriminant, inner, start);
        }
        self.finish(N::Variant, mark, lo);
        Ok(())
    }

    fn trait_item(&mut self) -> Result<N, Stop> {
        self.bump();
        self.ident()?;
        self.generics_opt()?;
        if self.eat(T::Eq) {
            self.bounds(true)?;
            self.where_opt()?;
            self.expect(T::Semi, "expected ; after trait alias")?;
            return Ok(N::ItemTraitAlias);
        }
        if self.eat(T::Colon) {
            self.bounds(true)?;
        }
        self.where_opt()?;
        self.expect(T::OpenBrace, "expected { after trait")?;
        self.inner_attrs()?;
        while !self.at(T::CloseBrace) {
            self.item(Ctx::Trait)?;
        }
        self.bump();
        Ok(N::ItemTrait)
    }

    #[inline]
    fn at_impl_generics(&self) -> bool {
        if !self.at(T::Lt) {
            return false;
        }
        match self.nth(1) {
            T::Gt | T::Pound | T::Lifetime | T::RawLifetime | T::KwConst => true,
            T::Ident | T::RawIdent => matches!(self.nth(2), T::Gt | T::Comma | T::Colon | T::Eq),
            _ => false,
        }
    }

    fn impl_item(&mut self) -> R {
        self.bump();
        if self.at_impl_generics() {
            self.generics()?;
        }
        if self.at(T::KwConst) {
            self.bump();
        }
        if self.at(T::Bang) && self.nth(1) != T::OpenBrace {
            self.bump();
        }
        self.ty_with(true)?;
        if self.eat(T::KwFor) {
            self.set_last_kind(N::TraitRef);
            self.ty_with(true)?;
        }
        self.where_opt()?;
        self.expect(T::OpenBrace, "expected { after impl")?;
        self.inner_attrs()?;
        while !self.at(T::CloseBrace) {
            self.item(Ctx::Impl)?;
        }
        self.bump();
        Ok(())
    }

    fn use_tree(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        if self.at(T::Star) || (self.at_path_sep() && self.nth(2) == T::Star) {
            if !self.eat(T::Star) {
                self.pos += 3;
            }
        } else if self.at(T::OpenBrace) || (self.at_path_sep() && self.nth(2) == T::OpenBrace) {
            if self.at_path_sep() {
                self.pos += 2;
            }
            self.use_group()?;
        } else {
            self.path(PathStyle::Mod)?;
            if self.at_path_sep() && self.nth(2) == T::Star {
                self.pos += 3;
            } else if self.at_path_sep() && self.nth(2) == T::OpenBrace {
                self.pos += 2;
                self.use_group()?;
            } else if self.eat(T::KwAs) && !self.eat(T::KwUnderscore) {
                self.ident()?;
            }
        }
        self.finish(N::UseTree, mark, lo);
        Ok(())
    }

    fn use_group(&mut self) -> R {
        self.expect(T::OpenBrace, "expected {")?;
        while !self.at(T::CloseBrace) {
            self.use_tree()?;
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::CloseBrace, "expected } in use")
    }

    #[inline(always)]
    pub fn generics_opt(&mut self) -> R {
        if self.at(T::Lt) { self.generics() } else { Ok(()) }
    }

    pub fn generics(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.expect(T::Lt, "expected <")?;
        while !self.at(T::Gt) {
            let inner = self.mark();
            let start = self.pos;
            self.outer_attrs()?;
            match self.k() {
                T::Lifetime | T::RawLifetime => {
                    self.bump();
                    if self.eat(T::Colon) {
                        while matches!(self.k(), T::Lifetime | T::RawLifetime) {
                            self.leaf(N::Lifetime);
                            if !self.eat(T::Plus) {
                                break;
                            }
                        }
                    }
                    self.finish(N::LifetimeParam, inner, start);
                }
                T::KwConst => {
                    self.bump();
                    self.ident()?;
                    self.expect(T::Colon, "expected : in const parameter")?;
                    self.ty()?;
                    if self.eat(T::Eq) {
                        self.const_arg()?;
                    }
                    self.finish(N::ConstParam, inner, start);
                }
                T::Ident | T::RawIdent => {
                    self.bump();
                    if self.eat(T::Colon) {
                        self.bounds(true)?;
                    }
                    if self.eat(T::Eq) {
                        self.ty()?;
                    }
                    self.finish(N::TypeParam, inner, start);
                }
                _ => return self.err("expected generic parameter"),
            }
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::Gt, "expected > after generics")?;
        self.finish(N::Generics, mark, lo);
        Ok(())
    }

    #[inline(always)]
    pub fn where_opt(&mut self) -> R {
        if !self.at(T::KwWhere) {
            return Ok(());
        }
        self.where_slow()
    }

    fn where_slow(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.bump();
        loop {
            if !(self.at_ty_start() || matches!(self.k(), T::Lifetime | T::RawLifetime | T::Pound)) {
                break;
            }
            let inner = self.mark();
            let start = self.pos;
            self.outer_attrs()?;
            if matches!(self.k(), T::Lifetime | T::RawLifetime) {
                self.bump();
                self.expect(T::Colon, "expected : in where clause")?;
                while matches!(self.k(), T::Lifetime | T::RawLifetime) {
                    self.leaf(N::Lifetime);
                    if !self.eat(T::Plus) {
                        break;
                    }
                }
            } else {
                if self.at(T::KwFor) {
                    self.for_binder()?;
                }
                self.ty_with(false)?;
                if self.eat(T::Colon) {
                    if self.at_bound_start() {
                        self.bounds(true)?;
                    }
                } else if self.eat(T::Eq) {
                    self.ty()?;
                } else {
                    return self.err("expected : in where clause");
                }
            }
            self.finish(N::WherePred, inner, start);
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.finish(N::WhereClause, mark, lo);
        Ok(())
    }

    pub fn for_binder(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.expect(T::KwFor, "expected for")?;
        self.generics()?;
        self.finish(N::ForBinder, mark, lo);
        Ok(())
    }

    #[inline]
    pub fn at_bound_start(&self) -> bool {
        match self.k() {
            T::Lifetime
            | T::RawLifetime
            | T::Question
            | T::Tilde
            | T::KwFor
            | T::OpenParen
            | T::KwConst
            | T::KwAsync
            | T::KwUse
            | T::Bang
            | T::KwDyn => true,
            _ => self.at_path_start(),
        }
    }

    pub fn bounds(&mut self, allow_plus: bool) -> R {
        loop {
            if !self.at_bound_start() {
                break;
            }
            self.bound()?;
            if !allow_plus || !self.eat(T::Plus) {
                break;
            }
        }
        Ok(())
    }

    fn bound(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        match self.k() {
            T::Lifetime | T::RawLifetime => {
                self.bump();
                self.finish(N::LifetimeBound, mark, lo);
                return Ok(());
            }
            T::KwUse => {
                self.bump();
                self.expect(T::Lt, "expected < after use")?;
                while !self.at(T::Gt) {
                    if !matches!(self.k(), T::Lifetime | T::RawLifetime | T::Ident | T::RawIdent | T::KwSelfType) {
                        return self.err("expected precise capture");
                    }
                    self.bump();
                    if !self.eat(T::Comma) {
                        break;
                    }
                }
                self.expect(T::Gt, "expected >")?;
                self.finish(N::UseBound, mark, lo);
                return Ok(());
            }
            T::OpenParen => {
                self.bump();
                self.bound_modifiers()?;
                if self.at(T::KwFor) {
                    self.for_binder()?;
                }
                self.path(PathStyle::Type)?;
                self.expect(T::CloseParen, "expected ) after bound")?;
                self.finish(N::TraitBound, mark, lo);
                return Ok(());
            }
            _ => {}
        }
        if self.at(T::KwFor) {
            self.for_binder()?;
        }
        self.bound_modifiers()?;
        if self.at(T::KwFor) {
            self.for_binder()?;
        }
        self.path(PathStyle::Type)?;
        self.finish(N::TraitBound, mark, lo);
        Ok(())
    }

    fn bound_modifiers(&mut self) -> R {
        if self.at(T::Tilde) && self.nth(1) == T::KwConst {
            self.pos += 2;
        } else if self.at(T::KwConst) {
            self.bump();
        } else if self.at(T::OpenBracket) && self.nth(1) == T::KwConst && self.nth(2) == T::CloseBracket {
            self.pos += 3;
        }
        if self.at(T::KwAsync) {
            self.bump();
        }
        if self.at(T::Question) || self.at(T::Bang) {
            self.bump();
        }
        Ok(())
    }

    pub fn path(&mut self, style: PathStyle) -> R {
        if self.k() == T::Ident {
            let next = self.next_k();
            let simple = match style {
                PathStyle::Mod | PathStyle::Expr => next != T::Colon,
                PathStyle::Type => next != T::Colon && next != T::Lt && next != T::OpenParen,
            };
            if simple {
                self.emit_ident_path();
                return Ok(());
            }
            if next == T::Colon && self.nth(2) == T::Colon && self.joint(self.pos + 1) && self.nth(3) == T::Ident {
                let after = self.nth(4);
                let simple2 = match style {
                    PathStyle::Mod | PathStyle::Expr => after != T::Colon,
                    PathStyle::Type => after != T::Colon && after != T::Lt && after != T::OpenParen,
                };
                if simple2 {
                    self.emit_ident_path2();
                    return Ok(());
                }
            }
        }
        let mark = self.mark();
        let lo = self.pos;
        if self.at(T::Lt) {
            self.bump();
            self.ty()?;
            if self.eat(T::KwAs) {
                self.path(PathStyle::Type)?;
            }
            self.expect(T::Gt, "expected > in qualified path")?;
            if !self.at_path_sep() {
                return self.err("expected :: after qualified path");
            }
            self.pos += 2;
        } else if self.at_path_sep() {
            self.pos += 2;
        }
        loop {
            self.path_segment(style)?;
            if self.at_path_sep() && self.nth(2) != T::Lt && self.nth(2) != T::OpenBrace && self.nth(2) != T::Star {
                if style == PathStyle::Expr && self.nth(2) == T::OpenParen {
                    break;
                }
                self.pos += 2;
                continue;
            }
            break;
        }
        self.finish(N::Path, mark, lo);
        Ok(())
    }

    fn path_segment(&mut self, style: PathStyle) -> R {
        let mark = self.mark();
        let lo = self.pos;
        match self.k() {
            T::Ident | T::RawIdent | T::KwSelfValue | T::KwSelfType | T::KwSuper | T::KwCrate => self.bump(),
            T::Dollar if self.nth(1) == T::KwCrate => self.pos += 2,
            _ => return self.err("expected path segment"),
        }
        match style {
            PathStyle::Mod => {}
            PathStyle::Expr => {
                if self.at_path_sep() && self.nth(2) == T::Lt {
                    self.pos += 2;
                    self.generic_args()?;
                }
            }
            PathStyle::Type => {
                if self.at_path_sep() && (self.nth(2) == T::Lt || self.nth(2) == T::OpenParen) {
                    self.pos += 2;
                }
                if self.at(T::Lt)
                    && !self.at2(T::Lt, T::Eq)
                    && !(self.at2(T::Lt, T::Lt) && self.joint(self.pos + 1) && self.nth(2) == T::Eq)
                {
                    self.generic_args()?;
                } else if self.at(T::OpenParen) {
                    let inner = self.mark();
                    let start = self.pos;
                    self.bump();
                    if self.at2(T::Dot, T::Dot) && self.nth(2) == T::CloseParen {
                        self.pos += 2;
                    } else {
                        while !self.at(T::CloseParen) {
                            self.ty()?;
                            if !self.eat(T::Comma) {
                                break;
                            }
                        }
                    }
                    self.expect(T::CloseParen, "expected ) in parenthesized arguments")?;
                    self.ret_ty(false)?;
                    self.finish(N::ParenArgs, inner, start);
                }
            }
        }
        self.finish(N::PathSeg, mark, lo);
        Ok(())
    }

    pub fn generic_args(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.expect(T::Lt, "expected <")?;
        while !self.at(T::Gt) {
            self.generic_arg()?;
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::Gt, "expected > after generic arguments")?;
        self.finish(N::GenericArgs, mark, lo);
        Ok(())
    }

    fn generic_arg(&mut self) -> R {
        match self.k() {
            T::Lifetime | T::RawLifetime => {
                self.leaf(N::Lifetime);
                return Ok(());
            }
            T::Ident | T::RawIdent => {
                let next = self.nth(1);
                let constraint = (next == T::Eq && !(self.nth(2) == T::Eq && self.joint(self.pos + 1)))
                    || (next == T::Colon && !self.nth_path_sep(1))
                    || (next == T::Lt && self.constraint_after_args())
                    || (next == T::OpenParen && self.constraint_after_parens());
                if constraint {
                    let mark = self.mark();
                    let lo = self.pos;
                    self.bump();
                    if self.at(T::Lt) {
                        self.generic_args()?;
                    } else if self.at(T::OpenParen) {
                        self.skip_group()?;
                    }
                    if self.eat(T::Eq) {
                        if self.at_const_arg_start() {
                            self.const_arg()?;
                        } else {
                            self.ty()?;
                        }
                    } else {
                        self.expect(T::Colon, "expected : or = in constraint")?;
                        self.bounds(true)?;
                    }
                    self.finish(N::Constraint, mark, lo);
                    return Ok(());
                }
            }
            _ => {}
        }
        if self.at_const_arg_start() {
            return self.const_arg();
        }
        self.ty()
    }

    fn constraint_after_args(&self) -> bool {
        let mut at = self.pos + 1;
        let mut depth = 0i32;
        while at < self.last {
            match self.k[at] {
                T::Lt => depth += 1,
                T::Gt => {
                    depth -= 1;
                    if depth == 0 {
                        let next = if at + 1 < self.last { self.k[at + 1] } else { T::Eof };
                        return (next == T::Eq && !(at + 2 < self.last && self.k[at + 2] == T::Eq && self.e[at + 1] == self.s[at + 2]))
                            || (next == T::Colon
                                && !(at + 2 < self.last && self.k[at + 2] == T::Colon && self.e[at + 1] == self.s[at + 2]));
                    }
                }
                T::Semi | T::OpenBrace | T::CloseBrace => return false,
                _ => {}
            }
            at += 1;
        }
        false
    }

    fn constraint_after_parens(&self) -> bool {
        let mut at = self.pos + 1;
        let mut depth = 0i32;
        while at < self.last {
            let t = self.k[at];
            if t.is_open() {
                depth += 1;
            } else if t.is_close() {
                depth -= 1;
                if depth == 0 {
                    let next = if at + 1 < self.last { self.k[at + 1] } else { T::Eof };
                    return next == T::Colon && !(at + 2 < self.last && self.k[at + 2] == T::Colon);
                }
            }
            at += 1;
        }
        false
    }

    #[inline]
    fn at_const_arg_start(&self) -> bool {
        match self.k() {
            T::OpenBrace => true,
            T::Minus => self.nth(1).is_literal(),
            T::KwTrue | T::KwFalse => true,
            t => t.is_literal(),
        }
    }

    pub fn const_arg(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        match self.k() {
            T::OpenBrace => self.block_expr()?,
            T::Minus => {
                let inner = self.mark();
                let start = self.pos;
                self.bump();
                self.literal()?;
                self.finish(N::ExprUnary, inner, start);
            }
            _ if self.at_path_start() => self.path_expr()?,
            _ => self.literal()?,
        }
        self.finish(N::ConstArg, mark, lo);
        Ok(())
    }

    #[inline]
    pub fn literal(&mut self) -> R {
        let t = self.k();
        if t.is_literal() || t == T::KwTrue || t == T::KwFalse {
            self.leaf(N::ExprLit);
            Ok(())
        } else {
            self.err("expected literal")
        }
    }

    pub fn ty(&mut self) -> R {
        self.ty_with(true)
    }

    #[inline(always)]
    pub fn at_ty_start(&self) -> bool {
        const fn table() -> [u8; 256] {
            let mut t = [0u8; 256];
            t[T::Ident as usize] = 1;
            t[T::RawIdent as usize] = 1;
            t[T::KwSelfValue as usize] = 1;
            t[T::KwSelfType as usize] = 1;
            t[T::KwSuper as usize] = 1;
            t[T::KwCrate as usize] = 1;
            t[T::Lt as usize] = 1;
            t[T::OpenParen as usize] = 1;
            t[T::OpenBracket as usize] = 1;
            t[T::Bang as usize] = 1;
            t[T::Star as usize] = 1;
            t[T::And as usize] = 1;
            t[T::KwUnderscore as usize] = 1;
            t[T::KwFn as usize] = 1;
            t[T::KwUnsafe as usize] = 1;
            t[T::KwExtern as usize] = 1;
            t[T::KwImpl as usize] = 1;
            t[T::KwDyn as usize] = 1;
            t[T::KwFor as usize] = 1;
            t[T::Question as usize] = 1;
            t[T::Lifetime as usize] = 1;
            t[T::RawLifetime as usize] = 1;
            t[T::KwTypeof as usize] = 1;
            t[T::Colon as usize] = 2;
            t[T::Dollar as usize] = 3;
            t
        }
        const TABLE: [u8; 256] = table();
        match TABLE[self.k() as usize] {
            0 => false,
            1 => true,
            2 => self.at_path_sep(),
            _ => self.nth(1) == T::KwCrate,
        }
    }

    #[inline]
    fn at_dyn_2015(&self) -> bool {
        self.edition == Edition::E2015
            && self.at_word(b"dyn")
            && matches!(
                self.nth(1),
                T::Ident
                    | T::RawIdent
                    | T::Lifetime
                    | T::Question
                    | T::KwFor
                    | T::KwSelfType
                    | T::KwCrate
                    | T::KwSuper
                    | T::KwSelfValue
                    | T::OpenParen
            )
            && !(self.nth(1) == T::Ident && self.nth(2) == T::Bang && false)
    }

    #[inline]
    pub fn ty_with(&mut self, allow_plus: bool) -> R {
        const fn simple_ty_after() -> [bool; 256] {
            let mut t = [false; 256];
            t[T::Comma as usize] = true;
            t[T::CloseParen as usize] = true;
            t[T::Gt as usize] = true;
            t[T::Semi as usize] = true;
            t[T::OpenBrace as usize] = true;
            t[T::CloseBrace as usize] = true;
            t[T::Eq as usize] = true;
            t[T::CloseBracket as usize] = true;
            t[T::KwWhere as usize] = true;
            t[T::Minus as usize] = true;
            t
        }
        const SIMPLE_TY_AFTER: [bool; 256] = simple_ty_after();
        let t = self.k();
        if t == T::Ident || t == T::KwSelfType {
            if SIMPLE_TY_AFTER[self.next_k() as usize] {
                self.emit_ident_path_wrap(N::TyPath);
                return Ok(());
            }
        } else if t == T::And {
            let n1 = self.next_k();
            if (n1 == T::Ident || n1 == T::KwSelfType) && SIMPLE_TY_AFTER[self.nth(2) as usize] {
                self.emit_ref_ident_ty(false);
                return Ok(());
            }
            if n1 == T::KwMut {
                let n2 = self.nth(2);
                if (n2 == T::Ident || n2 == T::KwSelfType) && SIMPLE_TY_AFTER[self.nth(3) as usize] {
                    self.emit_ref_ident_ty(true);
                    return Ok(());
                }
            }
        }
        self.enter()?;
        let result = self.ty_inner(allow_plus);
        self.leave();
        result
    }

    fn ty_inner(&mut self, allow_plus: bool) -> R {
        let mark = self.mark();
        let lo = self.pos;
        let kind = match self.k() {
            T::OpenParen => {
                self.bump();
                if self.eat(T::CloseParen) {
                    N::TyTuple
                } else {
                    self.ty()?;
                    if self.eat(T::Comma) {
                        while !self.at(T::CloseParen) {
                            self.ty()?;
                            if !self.eat(T::Comma) {
                                break;
                            }
                        }
                        self.expect(T::CloseParen, "expected ) after tuple type")?;
                        N::TyTuple
                    } else {
                        self.expect(T::CloseParen, "expected ) after type")?;
                        if allow_plus && self.at(T::Plus) {
                            self.finish(N::TyParen, mark, lo);
                            while self.eat(T::Plus) {
                                self.bounds(true)?;
                            }
                            N::TyBareTrait
                        } else {
                            N::TyParen
                        }
                    }
                }
            }
            T::OpenBracket => {
                self.bump();
                self.ty()?;
                if self.eat(T::Semi) {
                    self.expr()?;
                    self.expect(T::CloseBracket, "expected ] after array type")?;
                    N::TyArray
                } else {
                    self.expect(T::CloseBracket, "expected ] after slice type")?;
                    N::TySlice
                }
            }
            T::Bang => {
                self.bump();
                N::TyNever
            }
            T::KwUnderscore => {
                self.bump();
                N::TyInfer
            }
            T::Star => {
                self.bump();
                if !self.eat(T::KwConst) && !self.eat(T::KwMut) {
                    return self.err("expected const or mut after *");
                }
                self.ty_with(false)?;
                N::TyPtr
            }
            T::And => {
                self.bump();
                if matches!(self.k(), T::Lifetime | T::RawLifetime) {
                    self.leaf(N::Lifetime);
                }
                if self.at(T::Ident) && matches!(self.nth(1), T::KwMut | T::KwConst) && self.at_word(b"pin") {
                    self.pos += 2;
                } else {
                    self.eat(T::KwMut);
                }
                self.ty_with(false)?;
                N::TyRef
            }
            T::KwFn | T::KwUnsafe | T::KwExtern => {
                self.fn_ptr()?;
                N::TyFnPtr
            }
            T::Ident if matches!(self.nth(1), T::KwFn | T::KwExtern) && self.at_word(b"safe") => {
                self.fn_ptr()?;
                N::TyFnPtr
            }
            T::KwFor => {
                let after = self.after_binder_pos();
                let is_fn_ptr = if after < self.last {
                    match self.k[after] {
                        T::KwFn | T::KwUnsafe | T::KwExtern => true,
                        T::Ident => {
                            after + 1 < self.last && matches!(self.k[after + 1], T::KwFn | T::KwExtern) && self.text(after) == b"safe"
                        }
                        _ => false,
                    }
                } else {
                    false
                };
                if is_fn_ptr {
                    self.for_binder()?;
                    self.fn_ptr()?;
                    N::TyFnPtr
                } else {
                    self.bounds(allow_plus)?;
                    N::TyBareTrait
                }
            }
            T::KwImpl => {
                self.bump();
                self.bounds(allow_plus)?;
                N::TyImplTrait
            }
            T::KwDyn => {
                self.bump();
                self.bounds(allow_plus)?;
                N::TyDynTrait
            }
            _ if self.at_dyn_2015() => {
                self.bump();
                self.bounds(allow_plus)?;
                N::TyDynTrait
            }
            T::Question | T::Lifetime | T::RawLifetime => {
                self.bounds(allow_plus)?;
                N::TyBareTrait
            }
            T::KwTypeof => {
                self.bump();
                self.expect(T::OpenParen, "expected ( after typeof")?;
                self.expr()?;
                self.expect(T::CloseParen, "expected )")?;
                N::TyTypeof
            }
            _ if self.at_path_start() => {
                self.path(PathStyle::Type)?;
                if self.at(T::Bang) && !self.at2(T::Bang, T::Eq) {
                    self.bump();
                    self.mac_args()?;
                    N::TyMac
                } else if allow_plus && self.at(T::Plus) {
                    let inner = self.mark();
                    let _ = inner;
                    while self.eat(T::Plus) {
                        self.bounds(true)?;
                    }
                    N::TyBareTrait
                } else {
                    N::TyPath
                }
            }
            _ => return self.err("expected type"),
        };
        self.finish(kind, mark, lo);
        Ok(())
    }

    fn after_binder_pos(&self) -> usize {
        let mut at = self.pos + 1;
        let mut depth = 0i32;
        while at < self.last {
            match self.k[at] {
                T::Lt => depth += 1,
                T::Gt => {
                    depth -= 1;
                    if depth == 0 {
                        return at + 1;
                    }
                }
                _ => {}
            }
            at += 1;
        }
        self.last
    }

    fn fn_ptr(&mut self) -> R {
        loop {
            match self.k() {
                T::KwFn => break,
                T::KwUnsafe => self.bump(),
                T::Ident if self.at_word(b"safe") => self.bump(),
                T::KwExtern => {
                    self.bump();
                    if matches!(self.k(), T::Str | T::RawStr) {
                        self.leaf(N::Abi);
                    }
                }
                _ => return self.err("expected fn"),
            }
        }
        self.bump();
        self.fn_params(true, false)?;
        self.ret_ty(false)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fragment {
    Ident,
    Lifetime,
    Literal,
    Tt,
    Block,
    Expr,
    Ty,
    Pat,
    PatParam,
    Path,
    Stmt,
    Item,
    Meta,
    Vis,
}

impl Fragment {
    pub fn parse(name: &str) -> Option<Fragment> {
        Some(match name {
            "ident" => Fragment::Ident,
            "lifetime" => Fragment::Lifetime,
            "literal" => Fragment::Literal,
            "tt" => Fragment::Tt,
            "block" => Fragment::Block,
            "expr" | "expr_2021" => Fragment::Expr,
            "ty" => Fragment::Ty,
            "pat" => Fragment::Pat,
            "pat_param" => Fragment::PatParam,
            "path" => Fragment::Path,
            "stmt" => Fragment::Stmt,
            "item" => Fragment::Item,
            "meta" => Fragment::Meta,
            "vis" => Fragment::Vis,
            _ => return None,
        })
    }
}

pub fn fragment_end(tokens: &Tokens, source: &str, edition: Edition, start: usize, fragment: Fragment, ast: &mut Ast) -> Option<usize> {
    assert!(!tokens.kind.is_empty());
    let last = tokens.kind.len() - 1;
    assert!(start <= last);
    let kind = tokens.kind[start];
    match fragment {
        Fragment::Ident => return (kind.is_ident_like() && kind != T::KwUnderscore).then_some(start + 1),
        Fragment::Lifetime => return matches!(kind, T::Lifetime | T::RawLifetime).then_some(start + 1),
        Fragment::Literal => {
            let at = if kind == T::Minus { start + 1 } else { start };
            let literal = tokens.kind[at];
            return (literal.is_literal() || literal == T::KwTrue || literal == T::KwFalse).then_some(at + 1);
        }
        Fragment::Tt => {
            if kind == T::Eof || kind.is_close() {
                return None;
            }
            if !kind.is_open() {
                return Some(start + glued_len(tokens, start));
            }
        }
        Fragment::Block if kind != T::OpenBrace => return None,
        Fragment::Vis if kind != T::KwPub => return Some(start),
        _ => {}
    }
    ast.clear();
    assert!(tokens.kind.len() == tokens.start.len() && tokens.kind.len() == tokens.end.len());
    assert!(tokens.kind[last] == T::Eof);
    let mut p = P::new(tokens, source, edition, start, ast, 16);
    let result = match fragment {
        Fragment::Tt => p.skip_group(),
        Fragment::Block => p.block(),
        Fragment::Expr => p.expr(),
        Fragment::Ty => p.ty(),
        Fragment::Pat => {
            if edition < Edition::E2021 {
                p.pat_no_top_alt()
            } else {
                p.pat_top()
            }
        }
        Fragment::PatParam => p.pat_no_top_alt(),
        Fragment::Path => p.path(PathStyle::Type),
        Fragment::Stmt => p.stmt_fragment(),
        Fragment::Item => p.item(Ctx::Mod),
        Fragment::Meta => p.meta(),
        Fragment::Vis => p.vis(),
        _ => unreachable!(),
    };
    if result.is_err() || p.pos == start && fragment != Fragment::Vis {
        return None;
    }
    Some(p.pos)
}

pub fn glued_len(tokens: &Tokens, at: usize) -> usize {
    let kind = |offset: usize| tokens.kind.get(at + offset).copied().unwrap_or(T::Eof);
    let joint = |offset: usize| at + offset + 1 < tokens.kind.len() && tokens.end[at + offset] == tokens.start[at + offset + 1];
    let (first, second, third) = (kind(0), kind(1), kind(2));
    if !first.is_punct() || first.is_open() || first.is_close() {
        return 1;
    }
    if joint(0) && joint(1) {
        let three = matches!(
            (first, second, third),
            (T::Lt, T::Lt, T::Eq) | (T::Gt, T::Gt, T::Eq) | (T::Dot, T::Dot, T::Dot) | (T::Dot, T::Dot, T::Eq)
        );
        if three {
            return 3;
        }
    }
    if joint(0) {
        let two = matches!(
            (first, second),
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
        );
        if two {
            return 2;
        }
    }
    1
}
