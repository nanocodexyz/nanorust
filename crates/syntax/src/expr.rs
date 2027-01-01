use crate::ast::N;
use crate::parse::{Ctx, P, PathStyle, R, Stop};
use crate::token::{Edition, T};
use nanorust_sim_core::{Canary, armed};

pub const NO_STRUCT: u8 = 1;
pub const STMT: u8 = 2;
pub const ALLOW_LET: u8 = 4;

const PREC_ASSIGN: u8 = 1;
const PREC_RANGE: u8 = 2;
const PREC_LOR: u8 = 3;
const PREC_LAND: u8 = 4;
const PREC_COMPARE: u8 = 5;
const PREC_BITOR: u8 = 6;
const PREC_BITXOR: u8 = 7;
const PREC_BITAND: u8 = 8;
const PREC_SHIFT: u8 = 9;
const PREC_SUM: u8 = 10;
const PREC_PRODUCT: u8 = 11;
const PREC_CAST: u8 = 12;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Binary,
    Compare,
    Assign,
    Compound,
    Cast,
    Range,
}

const fn expr_simple_end_table() -> [bool; 256] {
    let mut t = [false; 256];
    t[T::Comma as usize] = true;
    t[T::CloseParen as usize] = true;
    t[T::Semi as usize] = true;
    t[T::CloseBracket as usize] = true;
    t[T::CloseBrace as usize] = true;
    t
}

const EXPR_SIMPLE_END: [bool; 256] = expr_simple_end_table();

const fn stmt_expr_only_table() -> [bool; 256] {
    let mut t = [false; 256];
    t[T::KwIf as usize] = true;
    t[T::KwMatch as usize] = true;
    t[T::KwFor as usize] = true;
    t[T::KwWhile as usize] = true;
    t[T::KwLoop as usize] = true;
    t[T::KwReturn as usize] = true;
    t[T::KwBreak as usize] = true;
    t[T::KwContinue as usize] = true;
    t[T::OpenBrace as usize] = true;
    t[T::OpenParen as usize] = true;
    t[T::OpenBracket as usize] = true;
    t[T::Star as usize] = true;
    t[T::And as usize] = true;
    t[T::Bang as usize] = true;
    t[T::Minus as usize] = true;
    t[T::Lifetime as usize] = true;
    t[T::RawLifetime as usize] = true;
    t[T::Int as usize] = true;
    t[T::Float as usize] = true;
    t[T::Char as usize] = true;
    t[T::Byte as usize] = true;
    t[T::Str as usize] = true;
    t[T::ByteStr as usize] = true;
    t[T::CStr as usize] = true;
    t[T::RawStr as usize] = true;
    t[T::RawByteStr as usize] = true;
    t[T::RawCStr as usize] = true;
    t[T::KwTrue as usize] = true;
    t[T::KwFalse as usize] = true;
    t[T::KwMove as usize] = true;
    t[T::Or as usize] = true;
    t[T::KwUnderscore as usize] = true;
    t[T::Dot as usize] = true;
    t[T::KwYield as usize] = true;
    t[T::KwTry as usize] = true;
    t[T::KwBecome as usize] = true;
    t[T::KwDo as usize] = true;
    t
}

const STMT_EXPR_ONLY: [bool; 256] = stmt_expr_only_table();

const fn ident_stmt_special_next() -> [bool; 256] {
    let mut t = [false; 256];
    t[T::Ident as usize] = true;
    t[T::RawIdent as usize] = true;
    t[T::Bang as usize] = true;
    t[T::Colon as usize] = true;
    t[T::KwTrait as usize] = true;
    t[T::KwFn as usize] = true;
    t[T::KwStatic as usize] = true;
    t[T::KwExtern as usize] = true;
    t[T::KwType as usize] = true;
    t[T::KwConst as usize] = true;
    t[T::KwUnsafe as usize] = true;
    t[T::KwImpl as usize] = true;
    t[T::KwAsync as usize] = true;
    t[T::KwPub as usize] = true;
    t
}

const IDENT_STMT_SPECIAL_NEXT: [bool; 256] = ident_stmt_special_next();

const fn pat_simple_after_table() -> [bool; 256] {
    let mut t = [false; 256];
    t[T::Eq as usize] = true;
    t[T::Comma as usize] = true;
    t[T::CloseParen as usize] = true;
    t[T::KwIn as usize] = true;
    t[T::CloseBracket as usize] = true;
    t
}

const PAT_SIMPLE_AFTER: [bool; 256] = pat_simple_after_table();

const fn op_maybe_table() -> [bool; 256] {
    let mut m = [false; 256];
    m[T::Eq as usize] = true;
    m[T::Bang as usize] = true;
    m[T::Lt as usize] = true;
    m[T::Gt as usize] = true;
    m[T::Plus as usize] = true;
    m[T::Minus as usize] = true;
    m[T::Star as usize] = true;
    m[T::Slash as usize] = true;
    m[T::Percent as usize] = true;
    m[T::Caret as usize] = true;
    m[T::And as usize] = true;
    m[T::Or as usize] = true;
    m[T::Dot as usize] = true;
    m[T::KwAs as usize] = true;
    m
}

const OP_MAYBE: [bool; 256] = op_maybe_table();

#[inline]
fn requires_semi(kind: N) -> bool {
    !matches!(
        kind,
        N::ExprIf | N::ExprMatch | N::ExprBlock | N::ExprWhile | N::ExprLoop | N::ExprFor | N::ExprTryBlock | N::ExprConstBlock
    )
}

impl<'a> P<'a> {
    #[inline(always)]
    fn try_simple_expr(&mut self) -> Option<N> {
        let t = self.k();
        if t == T::Ident || t == T::KwSelfValue {
            let n1 = self.next_k();
            if EXPR_SIMPLE_END[n1 as usize] {
                self.emit_ident_path_wrap(N::ExprPath);
                return Some(N::ExprPath);
            }
            if n1 == T::Dot {
                let n2 = self.nth(2);
                if (n2 == T::Ident || n2 == T::Int) && EXPR_SIMPLE_END[self.nth(3) as usize] {
                    self.emit_ident_field();
                    return Some(N::ExprField);
                }
            } else if n1 == T::Colon
                && t == T::Ident
                && self.nth(2) == T::Colon
                && self.joint(self.pos + 1)
                && self.nth(3) == T::Ident
                && EXPR_SIMPLE_END[self.nth(4) as usize]
            {
                self.emit_ident_path2_wrap(N::ExprPath);
                return Some(N::ExprPath);
            }
            return None;
        }
        if (t.is_literal() || t == T::KwTrue || t == T::KwFalse) && EXPR_SIMPLE_END[self.next_k() as usize] {
            self.leaf(N::ExprLit);
            return Some(N::ExprLit);
        }
        None
    }

    #[inline]
    pub fn expr(&mut self) -> R {
        if self.try_simple_expr().is_some() {
            return Ok(());
        }
        self.enter()?;
        let result = self.assoc_slow(0, 0);
        self.leave();
        result.map(|_| ())
    }

    #[inline]
    pub fn expr_res(&mut self, r: u8) -> Result<N, Stop> {
        if let Some(kind) = self.try_simple_expr() {
            return Ok(kind);
        }
        self.enter()?;
        let result = self.assoc_slow(r, 0);
        self.leave();
        result
    }

    #[inline]
    fn at_range_op(&self) -> bool {
        self.at2(T::Dot, T::Dot)
    }

    #[inline]
    fn range_op_len(&self) -> usize {
        if self.at3(T::Dot, T::Dot, T::Eq) || self.at3(T::Dot, T::Dot, T::Dot) {
            3
        } else {
            2
        }
    }

    #[inline]
    fn assoc(&mut self, r: u8, min: u8) -> Result<N, Stop> {
        if let Some(kind) = self.try_simple_expr() {
            return Ok(kind);
        }
        self.assoc_slow(r, min)
    }

    fn assoc_slow(&mut self, r: u8, min: u8) -> Result<N, Stop> {
        let mark = self.mark();
        let lo = self.pos;
        let t0 = self.k();
        if t0 == T::Ident || t0 == T::KwSelfValue {
            let n1 = self.next_k();
            if n1 != T::Colon && n1 != T::Bang && n1 != T::OpenBrace && n1 != T::Pound {
                self.emit_ident_path_wrap(N::ExprPath);
                let lhs = match self.k() {
                    T::Question | T::Dot | T::OpenParen | T::OpenBracket => self.postfix(r, mark, lo, N::ExprPath)?,
                    _ => N::ExprPath,
                };
                if !OP_MAYBE[self.k() as usize] {
                    return Ok(lhs);
                }
                return self.assoc_rest(r, min, mark, lo, lhs);
            }
        }
        let attrs = if t0 == T::Pound {
            self.outer_attrs()?;
            self.mark() - mark
        } else {
            0
        };
        if self.k() == T::Dot && self.at_range_op() {
            self.pos += self.range_op_len();
            if self.at_range_rhs_start(r) {
                self.enter()?;
                self.assoc(r, PREC_RANGE + 1)?;
                self.leave();
            }
            self.finish(N::ExprRange, mark, lo);
            return Ok(N::ExprRange);
        }
        let lhs = self.prefix(r)?;
        if attrs > 0 {
            self.prepend_attrs_to_last(attrs, lo);
        }
        if !OP_MAYBE[self.k() as usize] {
            return Ok(lhs);
        }
        self.assoc_rest(r, min, mark, lo, lhs)
    }

    #[inline]
    fn at_range_rhs_start(&self, r: u8) -> bool {
        if self.at(T::OpenBrace) {
            return r & NO_STRUCT == 0;
        }
        self.at_expr_start()
    }

    #[inline(always)]
    pub fn at_expr_start(&self) -> bool {
        const fn table() -> [u8; 256] {
            let mut t = [0u8; 256];
            t[T::Ident as usize] = 1;
            t[T::RawIdent as usize] = 1;
            t[T::Lifetime as usize] = 1;
            t[T::RawLifetime as usize] = 1;
            t[T::OpenParen as usize] = 1;
            t[T::OpenBracket as usize] = 1;
            t[T::OpenBrace as usize] = 1;
            t[T::Bang as usize] = 1;
            t[T::Minus as usize] = 1;
            t[T::Star as usize] = 1;
            t[T::Or as usize] = 1;
            t[T::And as usize] = 1;
            t[T::Lt as usize] = 1;
            t[T::Pound as usize] = 1;
            t[T::KwSelfValue as usize] = 1;
            t[T::KwSelfType as usize] = 1;
            t[T::KwSuper as usize] = 1;
            t[T::KwCrate as usize] = 1;
            t[T::KwAsync as usize] = 1;
            t[T::KwDo as usize] = 1;
            t[T::KwBox as usize] = 1;
            t[T::KwBreak as usize] = 1;
            t[T::KwConst as usize] = 1;
            t[T::KwContinue as usize] = 1;
            t[T::KwFalse as usize] = 1;
            t[T::KwFor as usize] = 1;
            t[T::KwGen as usize] = 1;
            t[T::KwIf as usize] = 1;
            t[T::KwLet as usize] = 1;
            t[T::KwLoop as usize] = 1;
            t[T::KwMatch as usize] = 1;
            t[T::KwMove as usize] = 1;
            t[T::KwReturn as usize] = 1;
            t[T::KwTrue as usize] = 1;
            t[T::KwTry as usize] = 1;
            t[T::KwUnsafe as usize] = 1;
            t[T::KwWhile as usize] = 1;
            t[T::KwYield as usize] = 1;
            t[T::KwStatic as usize] = 1;
            t[T::Int as usize] = 1;
            t[T::Float as usize] = 1;
            t[T::Char as usize] = 1;
            t[T::Byte as usize] = 1;
            t[T::Str as usize] = 1;
            t[T::RawStr as usize] = 1;
            t[T::ByteStr as usize] = 1;
            t[T::RawByteStr as usize] = 1;
            t[T::CStr as usize] = 1;
            t[T::RawCStr as usize] = 1;
            t[T::Dot as usize] = 2;
            t[T::Colon as usize] = 3;
            t[T::Dollar as usize] = 4;
            t
        }
        const TABLE: [u8; 256] = table();
        match TABLE[self.k() as usize] {
            0 => false,
            1 => true,
            2 => self.at_range_op(),
            3 => self.at_path_sep(),
            _ => self.nth(1) == T::KwCrate,
        }
    }

    #[inline(always)]
    fn assoc_op(&self) -> Option<(Op, usize, u8)> {
        let t = self.k();
        if !OP_MAYBE[t as usize] {
            return None;
        }
        if t == T::KwAs {
            return Some((Op::Cast, 1, PREC_CAST));
        }
        let next_joint = if self.joint_here() { self.next_k() } else { T::Eof };
        match t {
            T::Eq => match next_joint {
                T::Eq => Some((Op::Compare, 2, PREC_COMPARE)),
                T::Gt => None,
                _ => Some((Op::Assign, 1, PREC_ASSIGN)),
            },
            T::Bang => {
                if next_joint == T::Eq {
                    Some((Op::Compare, 2, PREC_COMPARE))
                } else {
                    None
                }
            }
            T::Lt => match next_joint {
                T::Lt => {
                    if self.joint(self.pos + 1) && self.nth(2) == T::Eq {
                        Some((Op::Compound, 3, PREC_ASSIGN))
                    } else {
                        Some((Op::Binary, 2, PREC_SHIFT))
                    }
                }
                T::Eq => Some((Op::Compare, 2, PREC_COMPARE)),
                _ => Some((Op::Compare, 1, PREC_COMPARE)),
            },
            T::Gt => match next_joint {
                T::Gt => {
                    if self.joint(self.pos + 1) && self.nth(2) == T::Eq {
                        Some((Op::Compound, 3, PREC_ASSIGN))
                    } else {
                        Some((Op::Binary, 2, PREC_SHIFT))
                    }
                }
                T::Eq => Some((Op::Compare, 2, PREC_COMPARE)),
                _ => Some((Op::Compare, 1, PREC_COMPARE)),
            },
            T::And => match next_joint {
                T::And => Some((Op::Binary, 2, PREC_LAND)),
                T::Eq => Some((Op::Compound, 2, PREC_ASSIGN)),
                _ => Some((Op::Binary, 1, PREC_BITAND)),
            },
            T::Or => match next_joint {
                T::Or => Some((Op::Binary, 2, PREC_LOR)),
                T::Eq => Some((Op::Compound, 2, PREC_ASSIGN)),
                _ => Some((Op::Binary, 1, PREC_BITOR)),
            },
            T::Minus => match next_joint {
                T::Gt => None,
                T::Eq => Some((Op::Compound, 2, PREC_ASSIGN)),
                _ => Some((Op::Binary, 1, PREC_SUM)),
            },
            T::Plus | T::Star | T::Slash | T::Percent | T::Caret => {
                if next_joint == T::Eq {
                    Some((Op::Compound, 2, PREC_ASSIGN))
                } else {
                    let prec = match t {
                        T::Plus => PREC_SUM,
                        T::Caret => PREC_BITXOR,
                        _ => PREC_PRODUCT,
                    };
                    Some((Op::Binary, 1, prec))
                }
            }
            T::Dot if next_joint == T::Dot => {
                let len = if self.joint(self.pos + 1) && matches!(self.nth(2), T::Eq | T::Dot) {
                    3
                } else {
                    2
                };
                Some((Op::Range, len, PREC_RANGE))
            }
            _ => None,
        }
    }

    fn assoc_rest(&mut self, r: u8, min: u8, mark: usize, lo: usize, mut lhs: N) -> Result<N, Stop> {
        if r & STMT != 0 && !requires_semi(lhs) {
            return Ok(lhs);
        }
        while let Some((op, length, prec)) = self.assoc_op() {
            if prec < min {
                break;
            }
            if op == Op::Compare && length == 1 && self.k() == T::Lt && self.nth(1) == T::Minus && self.joint(self.pos) {
                return self.err("unexpected token <-");
            }
            self.pos += length;
            match op {
                Op::Cast => {
                    self.ty_with(false)?;
                    self.finish(N::ExprCast, mark, lo);
                    lhs = N::ExprCast;
                    continue;
                }
                Op::Range => {
                    if self.at_range_rhs_start(r) {
                        self.enter()?;
                        self.assoc(r, PREC_RANGE + 1)?;
                        self.leave();
                    }
                    self.finish(N::ExprRange, mark, lo);
                    lhs = N::ExprRange;
                    break;
                }
                _ => {}
            }
            let next_min = if op == Op::Assign || op == Op::Compound { prec } else { prec + 1 };
            let rr = if op == Op::Assign || op == Op::Compound {
                r & NO_STRUCT
            } else {
                r & !STMT
            };
            if self.try_simple_expr().is_none() {
                self.enter()?;
                self.assoc_slow(rr, next_min)?;
                self.leave();
            }
            lhs = match op {
                Op::Assign => N::ExprAssign,
                Op::Compound => N::ExprAssignOp,
                _ => N::ExprBinary,
            };
            self.finish(lhs, mark, lo);
            if op == Op::Compare && matches!(self.assoc_op(), Some((Op::Compare, _, _))) {
                return self.err("comparison operators cannot be chained");
            }
        }
        Ok(lhs)
    }

    fn prefix(&mut self, r: u8) -> Result<N, Stop> {
        let mark = self.mark();
        let lo = self.pos;
        match self.k() {
            T::Bang | T::Minus | T::Star => {
                self.bump();
                self.enter()?;
                self.prefix_operand(r)?;
                self.leave();
                self.finish(N::ExprUnary, mark, lo);
                Ok(N::ExprUnary)
            }
            T::And => {
                self.bump();
                if self.at(T::And) {
                    self.enter()?;
                    self.prefix(r)?;
                    self.leave();
                    self.finish(N::ExprRef, mark, lo);
                    return Ok(N::ExprRef);
                }
                if self.at(T::Ident) && matches!(self.nth(1), T::KwConst | T::KwMut) && (self.at_word(b"raw") || self.at_word(b"pin")) {
                    self.pos += 2;
                } else {
                    self.eat(T::KwMut);
                }
                self.enter()?;
                self.prefix_operand(r)?;
                self.leave();
                self.finish(N::ExprRef, mark, lo);
                Ok(N::ExprRef)
            }
            T::KwBox if self.at_expr_start_at(1) => self.err("box syntax is removed"),
            _ => self.dot_or_call(r),
        }
    }

    fn at_expr_start_at(&self, n: usize) -> bool {
        let at = self.pos + n;
        at < self.last
            && !matches!(
                self.k[at],
                T::Semi | T::Comma | T::CloseParen | T::CloseBrace | T::CloseBracket | T::Eof | T::Eq | T::Colon
            )
    }

    fn prefix_operand(&mut self, r: u8) -> Result<N, Stop> {
        let mark = self.mark();
        if self.at(T::Pound) {
            self.outer_attrs()?;
        }
        let _ = mark;
        self.prefix(r & !STMT)
    }

    #[inline(always)]
    fn dot_or_call(&mut self, r: u8) -> Result<N, Stop> {
        let mark = self.mark();
        let lo = self.pos;
        let kind = self.bottom(r)?;
        match self.k() {
            T::Question | T::Dot | T::OpenParen | T::OpenBracket => self.postfix(r, mark, lo, kind),
            _ => Ok(kind),
        }
    }

    pub fn postfix(&mut self, r: u8, mark: usize, lo: usize, mut kind: N) -> Result<N, Stop> {
        loop {
            match self.k() {
                T::Question => {
                    self.bump();
                    self.finish(N::ExprTry, mark, lo);
                    kind = N::ExprTry;
                }
                T::Dot if !self.at_range_op() => {
                    self.bump();
                    kind = self.dot_suffix(mark, lo)?;
                }
                T::OpenParen if self.text(self.pos) == crate::expand::INVISIBLE_OPEN_TEXT.as_bytes() => return Ok(kind),
                T::OpenParen if r & STMT == 0 || requires_semi(kind) => {
                    if self.next_k() == T::CloseParen {
                        self.pos += 2;
                    } else {
                        self.call_args()?;
                    }
                    if armed(Canary::SyntaxCallSpan) {
                        self.pos -= 1;
                        self.finish(N::ExprCall, mark, lo);
                        self.pos += 1;
                    } else {
                        self.finish(N::ExprCall, mark, lo);
                    }
                    kind = N::ExprCall;
                }
                T::OpenBracket if r & STMT == 0 || requires_semi(kind) => {
                    self.bump();
                    self.expr()?;
                    self.expect(T::CloseBracket, "expected ] after index")?;
                    self.finish(N::ExprIndex, mark, lo);
                    kind = N::ExprIndex;
                }
                _ => return Ok(kind),
            }
        }
    }

    fn call_args(&mut self) -> R {
        self.bump();
        while !self.at(T::CloseParen) {
            self.expr()?;
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::CloseParen, "expected ) after arguments")
    }

    fn dot_suffix(&mut self, mark: usize, lo: usize) -> Result<N, Stop> {
        match self.k() {
            T::KwAwait => {
                self.bump();
                self.finish(N::ExprAwait, mark, lo);
                Ok(N::ExprAwait)
            }
            T::Int => {
                self.bump();
                self.finish(N::ExprField, mark, lo);
                Ok(N::ExprField)
            }
            T::Ident | T::RawIdent => {
                self.bump();
                if self.at_path_sep() && self.nth(2) == T::Lt {
                    self.pos += 2;
                    self.generic_args()?;
                    if !self.at(T::OpenParen) {
                        return self.err("expected ( after turbofish");
                    }
                }
                if self.at(T::OpenParen) {
                    if self.next_k() == T::CloseParen {
                        self.pos += 2;
                    } else {
                        self.call_args()?;
                    }
                    self.finish(N::ExprMethod, mark, lo);
                    return Ok(N::ExprMethod);
                }
                self.finish(N::ExprField, mark, lo);
                Ok(N::ExprField)
            }
            _ => self.err("expected field or method after ."),
        }
    }

    #[inline]
    fn label_opt(&mut self) {
        if matches!(self.k(), T::Lifetime | T::RawLifetime) {
            self.leaf(N::Label);
        }
    }

    fn bottom(&mut self, r: u8) -> Result<N, Stop> {
        let mark = self.mark();
        let lo = self.pos;
        let t = self.k();
        let kind = match t {
            _ if t.is_literal() => {
                self.bump();
                N::ExprLit
            }
            T::KwTrue | T::KwFalse => {
                self.bump();
                N::ExprLit
            }
            T::OpenParen => {
                self.bump();
                if self.eat(T::CloseParen) {
                    N::ExprTuple
                } else {
                    self.expr()?;
                    if self.eat(T::Comma) {
                        while !self.at(T::CloseParen) {
                            self.expr()?;
                            if !self.eat(T::Comma) {
                                break;
                            }
                        }
                        self.expect(T::CloseParen, "expected ) after tuple")?;
                        N::ExprTuple
                    } else {
                        self.expect(T::CloseParen, "expected )")?;
                        N::ExprParen
                    }
                }
            }
            T::OpenBracket => {
                self.bump();
                if self.eat(T::CloseBracket) {
                    N::ExprArray
                } else {
                    self.expr()?;
                    if self.eat(T::Semi) {
                        self.expr()?;
                        self.expect(T::CloseBracket, "expected ] after repeat")?;
                        N::ExprRepeat
                    } else {
                        while self.eat(T::Comma) {
                            if self.at(T::CloseBracket) {
                                break;
                            }
                            self.expr()?;
                        }
                        self.expect(T::CloseBracket, "expected ] after array")?;
                        N::ExprArray
                    }
                }
            }
            T::OpenBrace => {
                self.block()?;
                N::ExprBlock
            }
            T::Or | T::KwMove | T::KwStatic => {
                self.closure()?;
                N::ExprClosure
            }
            T::KwFor if self.nth(1) == T::Lt => {
                self.closure()?;
                N::ExprClosure
            }
            T::KwAsync | T::KwGen => {
                let mut at = 1;
                if self.nth(at) == T::KwGen {
                    at += 1;
                }
                let after_move = if self.nth(at) == T::KwMove { at + 1 } else { at };
                if self.nth(after_move) == T::OpenBrace {
                    self.pos += after_move;
                    self.block()?;
                    if t == T::KwGen { N::ExprGen } else { N::ExprAsync }
                } else if self.nth(after_move) == T::Or || self.nth(at) == T::Or {
                    self.closure()?;
                    N::ExprClosure
                } else if t == T::KwGen {
                    return self.err("expected gen block");
                } else {
                    return self.err("expected async block or closure");
                }
            }
            T::KwUnsafe => {
                self.bump();
                if !self.at(T::OpenBrace) {
                    return self.err("expected { after unsafe");
                }
                self.block()?;
                N::ExprBlock
            }
            T::KwConst if self.nth(1) == T::OpenBrace => {
                self.bump();
                self.block_expr()?;
                N::ExprConstBlock
            }
            T::KwConst if matches!(self.nth(1), T::Or | T::KwMove | T::KwAsync) => {
                self.closure()?;
                N::ExprClosure
            }
            T::KwTry if self.nth(1) == T::OpenBrace => {
                self.bump();
                self.block()?;
                N::ExprTryBlock
            }
            T::KwIf => {
                self.if_expr()?;
                return Ok(N::ExprIf);
            }
            T::KwMatch => {
                self.bump();
                self.expr_res(NO_STRUCT)?;
                self.expect(T::OpenBrace, "expected { after match scrutinee")?;
                self.inner_attrs()?;
                while !self.at(T::CloseBrace) {
                    self.arm()?;
                }
                self.bump();
                N::ExprMatch
            }
            T::Lifetime | T::RawLifetime if self.nth(1) == T::Colon => {
                self.leaf(N::Label);
                self.bump();
                match self.k() {
                    T::KwLoop | T::KwWhile | T::KwFor => self.loop_expr()?,
                    T::OpenBrace => {
                        self.block()?;
                        N::ExprBlock
                    }
                    _ => return self.err("expected loop or block after label"),
                }
            }
            T::KwLoop | T::KwWhile | T::KwFor => self.loop_expr()?,
            T::KwLet => {
                if r & ALLOW_LET == 0 {
                    return self.err("expected expression, found let statement");
                }
                self.bump();
                self.pat_top()?;
                self.expect(T::Eq, "expected = in let")?;
                self.enter()?;
                self.assoc(r & NO_STRUCT, PREC_COMPARE + 1)?;
                self.leave();
                N::ExprLet
            }
            T::KwReturn | T::KwYield => {
                self.bump();
                if self.at_expr_start() {
                    self.expr()?;
                }
                if t == T::KwReturn { N::ExprReturn } else { N::ExprYield }
            }
            T::KwBecome => {
                self.bump();
                self.expr()?;
                N::ExprBecome
            }
            T::KwDo if self.nth_word(1, b"yeet") => {
                self.pos += 2;
                if self.at_expr_start() {
                    self.expr()?;
                }
                N::ExprYeet
            }
            T::KwBreak => {
                self.bump();
                let labeled = matches!(self.k(), T::Lifetime | T::RawLifetime);
                if labeled && self.nth(1) == T::Colon {
                    self.dot_or_call(0)?;
                } else {
                    self.label_opt();
                    if (!self.at(T::OpenBrace) || r & NO_STRUCT == 0) && self.at_expr_start() {
                        self.expr()?;
                    }
                }
                N::ExprBreak
            }
            T::KwContinue => {
                self.bump();
                self.label_opt();
                N::ExprContinue
            }
            T::KwUnderscore => {
                self.bump();
                N::ExprUnderscore
            }
            T::Ident if self.nth(1) == T::Pound && (self.at_word(b"builtin") || self.at_word(b"k")) => {
                self.pos += 2;
                self.ident()?;
                self.mac_args()?;
                N::ExprBuiltin
            }
            T::Ident | T::KwSelfValue | T::KwSelfType => {
                if self.next_k() != T::Colon {
                    self.emit_ident_path();
                } else {
                    self.path(PathStyle::Expr)?;
                }
                match self.k() {
                    T::Bang if !self.at2(T::Bang, T::Eq) && self.nth(1).is_open() => {
                        self.bump();
                        self.mac_args()?;
                        N::ExprMac
                    }
                    T::OpenBrace if r & NO_STRUCT == 0 => {
                        self.struct_lit()?;
                        N::ExprStruct
                    }
                    _ => N::ExprPath,
                }
            }
            _ if self.at_path_start() => {
                self.path(PathStyle::Expr)?;
                if self.at(T::Bang) && !self.at2(T::Bang, T::Eq) && self.nth(1).is_open() {
                    self.bump();
                    self.mac_args()?;
                    N::ExprMac
                } else if self.at(T::OpenBrace) && r & NO_STRUCT == 0 {
                    self.struct_lit()?;
                    N::ExprStruct
                } else {
                    N::ExprPath
                }
            }
            _ => return self.err("expected expression"),
        };
        self.finish(kind, mark, lo);
        Ok(kind)
    }

    pub fn path_expr(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.path(PathStyle::Expr)?;
        self.finish(N::ExprPath, mark, lo);
        Ok(())
    }

    fn struct_lit(&mut self) -> R {
        self.expect(T::OpenBrace, "expected {")?;
        while !self.at(T::CloseBrace) {
            let mark = self.mark();
            let lo = self.pos;
            self.outer_attrs()?;
            if self.at_range_op() && self.range_op_len() == 2 {
                self.pos += 2;
                if !self.at(T::CloseBrace) {
                    self.expr()?;
                }
                self.finish(N::StructBase, mark, lo);
                break;
            }
            if (self.at_ident() || self.at(T::Int)) && self.nth(1) == T::Colon && !self.nth_path_sep(1) {
                self.pos += 2;
                self.expr()?;
            } else if self.at_ident() {
                self.leaf(N::ExprPath);
            } else {
                return self.err("expected field");
            }
            self.finish(N::FieldInit, mark, lo);
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::CloseBrace, "expected } after struct literal")
    }

    fn closure(&mut self) -> R {
        if self.at(T::KwFor) {
            self.for_binder()?;
        }
        self.eat(T::KwConst);
        self.eat(T::KwStatic);
        let is_async = self.eat(T::KwAsync);
        self.eat(T::KwGen);
        self.eat(T::KwMove);
        if self.at2(T::Or, T::Or) {
            self.pos += 2;
        } else {
            self.expect(T::Or, "expected | for closure")?;
            while !self.at(T::Or) {
                let mark = self.mark();
                let lo = self.pos;
                self.outer_attrs()?;
                self.pat_no_top_alt()?;
                if self.eat(T::Colon) {
                    self.ty()?;
                }
                self.finish(N::ClosureParam, mark, lo);
                if !self.eat(T::Comma) {
                    break;
                }
            }
            self.expect(T::Or, "expected | after closure parameters")?;
        }
        if self.at2(T::Minus, T::Gt) {
            self.ret_ty(true)?;
            if !self.at(T::OpenBrace) {
                return self.err("expected block after closure return type");
            }
            if !is_async {
                return self.block_expr();
            }
        }
        let mark = self.mark();
        let lo = self.pos;
        self.expr_res(0)?;
        if is_async {
            self.finish(N::StmtExpr, mark, lo);
            self.finish(N::Block, mark, lo);
            self.finish(N::ExprAsync, mark, lo);
        }
        Ok(())
    }

    pub fn closure_body_restrictions(r: u8) -> u8 {
        r & NO_STRUCT
    }

    fn if_expr(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.expect(T::KwIf, "expected if")?;
        self.expr_res(NO_STRUCT | ALLOW_LET)?;
        if !self.at(T::OpenBrace) {
            return self.err("expected { after if condition");
        }
        self.block()?;
        if self.eat(T::KwElse) {
            if self.at(T::KwIf) {
                self.if_expr()?;
            } else if self.at(T::OpenBrace) {
                self.block_expr()?;
            } else {
                return self.err("expected { or if after else");
            }
        }
        self.finish(N::ExprIf, mark, lo);
        Ok(())
    }

    fn loop_expr(&mut self) -> Result<N, Stop> {
        match self.k() {
            T::KwLoop => {
                self.bump();
                self.block()?;
                Ok(N::ExprLoop)
            }
            T::KwWhile => {
                self.bump();
                self.expr_res(NO_STRUCT | ALLOW_LET)?;
                self.block()?;
                Ok(N::ExprWhile)
            }
            _ => {
                self.bump();
                self.pat_top()?;
                self.expect(T::KwIn, "expected in")?;
                self.expr_res(NO_STRUCT)?;
                self.block()?;
                Ok(N::ExprFor)
            }
        }
    }

    fn arm(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.outer_attrs()?;
        self.pat_top()?;
        if self.at(T::KwIf) {
            let inner = self.mark();
            let start = self.pos;
            self.bump();
            self.expr_res(ALLOW_LET)?;
            self.finish(N::Guard, inner, start);
        }
        if !self.eat2(T::Eq, T::Gt) {
            return self.err("expected => in match arm");
        }
        let kind = self.expr_res(STMT)?;
        let require_comma = requires_semi(kind) && !self.at(T::CloseBrace);
        if require_comma {
            self.expect(T::Comma, "expected , after match arm")?;
        } else {
            self.eat(T::Comma);
        }
        self.finish(N::Arm, mark, lo);
        Ok(())
    }

    pub fn block_expr(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        self.block()?;
        self.finish(N::ExprBlock, mark, lo);
        Ok(())
    }

    pub fn block(&mut self) -> R {
        self.enter()?;
        let mark = self.mark();
        let lo = self.pos;
        self.expect(T::OpenBrace, "expected {")?;
        self.inner_attrs()?;
        while !self.at(T::CloseBrace) {
            self.stmt()?;
        }
        self.bump();
        self.finish(N::Block, mark, lo);
        self.leave();
        Ok(())
    }

    pub fn stmt_fragment(&mut self) -> R {
        if self.at(T::Semi) {
            self.leaf(N::StmtEmpty);
            return Ok(());
        }
        let mark = self.mark();
        let lo = self.pos;
        if self.at(T::Pound) || self.k().is_doc() {
            self.outer_attrs()?;
            if self.at(T::KwSuper) && self.nth(1) == T::KwLet {
                self.bump();
            }
            if self.at(T::KwLet) {
                self.bump();
                self.pat_top()?;
                if self.eat(T::Colon) {
                    self.ty()?;
                }
                if self.eat(T::Eq) {
                    self.expr()?;
                    if self.at(T::KwElse) {
                        self.bump();
                        self.block()?;
                    }
                }
                self.finish(N::StmtLet, mark, lo);
                return Ok(());
            }
            if self.at_item_start() {
                let kind = self.item_in_block()?;
                self.finish(kind, mark, lo);
                return Ok(());
            }
            return self.expr_res(STMT).map(|_| ());
        }
        if self.at(T::KwSuper) && self.nth(1) == T::KwLet {
            self.bump();
        }
        if self.at(T::KwLet) {
            self.bump();
            self.pat_top()?;
            if self.eat(T::Colon) {
                self.ty()?;
            }
            if self.eat(T::Eq) {
                self.expr()?;
                if self.at(T::KwElse) {
                    self.bump();
                    self.block()?;
                }
            }
            self.finish(N::StmtLet, mark, lo);
            return Ok(());
        }
        if self.at_item_start() {
            return self.item(Ctx::Block);
        }
        self.expr_res(STMT).map(|_| ())
    }

    fn stmt(&mut self) -> R {
        let mark = self.mark();
        let lo = self.pos;
        let t0 = self.k();
        if t0 == T::KwLet {
            self.bump();
            self.pat_top()?;
            if self.eat(T::Colon) {
                self.ty()?;
            }
            if self.eat(T::Eq) {
                self.expr()?;
                if self.at(T::KwElse) {
                    let inner = self.mark();
                    let start = self.pos;
                    self.bump();
                    self.block()?;
                    self.finish(N::LetElse, inner, start);
                }
            }
            self.expect(T::Semi, "expected ; after let")?;
            self.finish(N::StmtLet, mark, lo);
            return Ok(());
        }
        if STMT_EXPR_ONLY[t0 as usize]
            || (t0 == T::Ident && !IDENT_STMT_SPECIAL_NEXT[self.next_k() as usize])
            || (t0 == T::KwSelfValue && !matches!(self.next_k(), T::Colon | T::Bang))
        {
            let kind = self.expr_res(STMT)?;
            return self.stmt_end(mark, lo, kind);
        }
        if t0 == T::Semi {
            self.leaf(N::StmtEmpty);
            return Ok(());
        }
        self.outer_attrs()?;
        if self.at(T::KwSuper) && self.nth(1) == T::KwLet {
            self.bump();
        }
        if self.at(T::KwLet) {
            self.bump();
            self.pat_top()?;
            if self.eat(T::Colon) {
                self.ty()?;
            }
            if self.eat(T::Eq) {
                self.expr()?;
                if self.at(T::KwElse) {
                    let inner = self.mark();
                    let start = self.pos;
                    self.bump();
                    self.block()?;
                    self.finish(N::LetElse, inner, start);
                }
            }
            self.expect(T::Semi, "expected ; after let")?;
            self.finish(N::StmtLet, mark, lo);
            return Ok(());
        }
        let t = self.k();
        let fast_expr = STMT_EXPR_ONLY[t as usize]
            || (t == T::Ident && !IDENT_STMT_SPECIAL_NEXT[self.next_k() as usize])
            || (t == T::KwSelfValue && !matches!(self.next_k(), T::Colon | T::Bang));
        if !fast_expr {
            if self.at_item_start() {
                let inner = mark;
                let kind = self.item_in_block()?;
                self.finish(kind, inner, lo);
                self.finish(N::StmtItem, mark, lo);
                return Ok(());
            }
            if self.at_path_start() && t != T::Lt && self.at_mac_stmt() {
                let inner = self.mark();
                let start = self.pos;
                self.path(PathStyle::Expr)?;
                self.bump();
                let braces = self.at(T::OpenBrace);
                self.mac_args()?;
                if (braces && !self.at(T::Dot) && !self.at(T::Question)) || self.at(T::Semi) {
                    self.eat(T::Semi);
                    self.finish(N::StmtMac, mark, lo);
                    return Ok(());
                }
                self.finish(N::ExprMac, inner, start);
                let kind = self.postfix(STMT, inner, start, N::ExprMac)?;
                let kind = self.assoc_rest(STMT, 0, inner, start, kind)?;
                return self.stmt_end(mark, lo, kind);
            }
        }
        let kind = self.expr_res(STMT)?;
        self.stmt_end(mark, lo, kind)
    }

    fn stmt_end(&mut self, mark: usize, lo: usize, kind: N) -> R {
        if self.eat(T::Semi) {
            self.finish(N::StmtSemi, mark, lo);
            return Ok(());
        }
        if requires_semi(kind) && !self.at(T::CloseBrace) {
            return self.err("expected ; after expression");
        }
        self.finish(N::StmtExpr, mark, lo);
        Ok(())
    }

    fn at_mac_stmt(&self) -> bool {
        let mut at = self.pos;
        if self.at_path_sep() {
            at += 2;
        }
        loop {
            if at >= self.last {
                return false;
            }
            match self.k[at] {
                T::Ident | T::RawIdent | T::KwSelfValue | T::KwSuper | T::KwCrate | T::KwSelfType => at += 1,
                T::Dollar if at + 1 < self.last && self.k[at + 1] == T::KwCrate => at += 2,
                _ => return false,
            }
            if at + 1 < self.last && self.k[at] == T::Colon && self.k[at + 1] == T::Colon && self.e[at] == self.s[at + 1] {
                at += 2;
                continue;
            }
            return at + 1 < self.last && self.k[at] == T::Bang && self.k[at + 1].is_open();
        }
    }

    fn item_in_block(&mut self) -> Result<N, Stop> {
        let mark = self.mark();
        let lo = self.pos;
        self.item(Ctx::Block)?;
        let kind = self.last_kind();
        let _ = (mark, lo);
        let _ = self.pop_last();
        Ok(kind)
    }

    #[inline]
    pub fn pat_top(&mut self) -> R {
        let t = self.k();
        if t == T::Ident {
            let next = self.next_k();
            if PAT_SIMPLE_AFTER[next as usize] || (next == T::Colon && !self.nth_path_sep(1)) {
                self.leaf(N::PatIdent);
                return Ok(());
            }
        } else if t == T::KwMut && self.next_k() == T::Ident {
            let after = self.nth(2);
            if PAT_SIMPLE_AFTER[after as usize] || (after == T::Colon && !self.nth_path_sep(2)) {
                self.leaf2(N::PatIdent);
                return Ok(());
            }
        } else if t == T::KwUnderscore && self.next_k() != T::Or {
            self.leaf(N::PatWild);
            return Ok(());
        }
        let leading = t == T::Or && !self.at2(T::Or, T::Or);
        if leading {
            self.bump();
        }
        let mark = self.mark();
        let lo = self.pos;
        self.pat_no_top_alt()?;
        if self.at(T::Or) && !self.at2(T::Or, T::Or) {
            while self.at(T::Or) && !self.at2(T::Or, T::Or) {
                self.bump();
                self.pat_no_top_alt()?;
            }
            self.finish(N::PatOr, mark, lo);
        }
        Ok(())
    }

    #[inline]
    pub fn pat_no_top_alt(&mut self) -> R {
        let t = self.k();
        if t == T::Ident {
            let next = self.next_k();
            if PAT_SIMPLE_AFTER[next as usize] || (next == T::Colon && !self.nth_path_sep(1)) {
                self.leaf(N::PatIdent);
                return Ok(());
            }
        } else if t == T::KwMut && self.next_k() == T::Ident {
            let after = self.nth(2);
            if PAT_SIMPLE_AFTER[after as usize] || (after == T::Colon && !self.nth_path_sep(2)) {
                self.leaf2(N::PatIdent);
                return Ok(());
            }
        } else if t == T::KwUnderscore {
            self.leaf(N::PatWild);
            return Ok(());
        }
        self.enter()?;
        let result = self.pat(true);
        self.leave();
        result
    }

    #[inline]
    fn at_pat_range_op(&self) -> bool {
        self.at_range_op()
    }

    #[inline]
    fn pat_range_end_start(&self) -> bool {
        match self.k() {
            T::Minus => true,
            T::KwConst => self.nth(1) == T::OpenBrace,
            T::KwTrue | T::KwFalse => true,
            T::Lt => true,
            t if t.is_literal() => true,
            _ => self.at_path_start(),
        }
    }

    fn pat_range_end(&mut self) -> R {
        match self.k() {
            T::Minus => {
                let mark = self.mark();
                let lo = self.pos;
                self.bump();
                self.literal()?;
                self.finish(N::ExprUnary, mark, lo);
                Ok(())
            }
            T::KwConst => {
                let mark = self.mark();
                let lo = self.pos;
                self.bump();
                self.block_expr()?;
                self.finish(N::ExprConstBlock, mark, lo);
                Ok(())
            }
            t if t.is_literal() || t == T::KwTrue || t == T::KwFalse => self.literal(),
            _ => self.path_expr(),
        }
    }

    fn pat_range_rest(&mut self, mark: usize, lo: usize) -> R {
        let length = self.range_op_len();
        self.pos += length;
        if length == 3 || self.pat_range_end_start() {
            self.pat_range_end()?;
        }
        self.finish(N::PatRange, mark, lo);
        Ok(())
    }

    fn pat(&mut self, allow_range: bool) -> R {
        let mark = self.mark();
        let lo = self.pos;
        let t = self.k();
        match t {
            T::KwUnderscore => {
                self.bump();
                self.finish(N::PatWild, mark, lo);
            }
            T::And => {
                self.bump();
                if self.at(T::Ident) && matches!(self.nth(1), T::KwMut | T::KwConst) && self.at_word(b"pin") {
                    self.pos += 2;
                } else {
                    self.eat(T::KwMut);
                }
                self.enter()?;
                self.pat(false)?;
                self.leave();
                self.finish(N::PatRef, mark, lo);
            }
            T::OpenParen => {
                self.bump();
                let mut tuple = true;
                if !self.at(T::CloseParen) {
                    self.pat_top()?;
                    if self.eat(T::Comma) {
                        while !self.at(T::CloseParen) {
                            self.pat_top()?;
                            if !self.eat(T::Comma) {
                                break;
                            }
                        }
                    } else {
                        let only = self.last_kind();
                        tuple = only == N::PatRest;
                    }
                }
                self.expect(T::CloseParen, "expected ) in pattern")?;
                self.finish(if tuple { N::PatTuple } else { N::PatParen }, mark, lo);
            }
            T::OpenBracket => {
                self.bump();
                while !self.at(T::CloseBracket) {
                    self.pat_top()?;
                    if !self.eat(T::Comma) {
                        break;
                    }
                }
                self.expect(T::CloseBracket, "expected ] in pattern")?;
                self.finish(N::PatSlice, mark, lo);
            }
            T::Dot if self.at_range_op() => {
                let length = self.range_op_len();
                if length == 3 {
                    self.pos += 3;
                    self.pat_range_end()?;
                    self.finish(N::PatRange, mark, lo);
                } else {
                    self.pos += 2;
                    if self.pat_range_end_start() {
                        self.pat_range_end()?;
                        self.finish(N::PatRange, mark, lo);
                    } else {
                        self.finish(N::PatRest, mark, lo);
                    }
                }
            }
            T::Minus | T::KwTrue | T::KwFalse => {
                self.pat_range_end()?;
                if allow_range && self.at_pat_range_op() {
                    return self.pat_range_rest(mark, lo);
                }
                self.finish(N::PatLit, mark, lo);
            }
            _ if t.is_literal() => {
                self.literal()?;
                if allow_range && self.at_pat_range_op() {
                    return self.pat_range_rest(mark, lo);
                }
                self.finish(N::PatLit, mark, lo);
            }
            T::KwConst if self.nth(1) == T::OpenBrace => {
                self.pat_range_end()?;
                if allow_range && self.at_pat_range_op() {
                    return self.pat_range_rest(mark, lo);
                }
                self.finish(N::PatLit, mark, lo);
            }
            T::KwRef | T::KwMut => {
                self.eat(T::KwRef);
                self.eat(T::KwMut);
                self.ident_pat_rest(mark, lo)?;
            }
            T::KwBox => {
                self.bump();
                self.enter()?;
                self.pat(false)?;
                self.leave();
                self.finish(N::PatBox, mark, lo);
            }
            T::Ident | T::RawIdent if self.can_be_ident_pat() => {
                self.ident_pat_rest(mark, lo)?;
            }
            _ if self.at_path_start() => {
                let inner = self.mark();
                self.path(PathStyle::Expr)?;
                match self.k() {
                    T::Bang if self.nth(1).is_open() => {
                        self.bump();
                        self.mac_args()?;
                        self.finish(N::PatMac, mark, lo);
                    }
                    T::OpenParen => {
                        self.bump();
                        while !self.at(T::CloseParen) {
                            self.pat_top()?;
                            if !self.eat(T::Comma) {
                                break;
                            }
                        }
                        self.expect(T::CloseParen, "expected ) in tuple struct pattern")?;
                        self.finish(N::PatTupleStruct, mark, lo);
                    }
                    T::OpenBrace => {
                        self.struct_pat_fields()?;
                        self.finish(N::PatStruct, mark, lo);
                    }
                    _ if allow_range && self.at_pat_range_op() => {
                        self.finish(N::ExprPath, inner, lo);
                        return self.pat_range_rest(mark, lo);
                    }
                    _ => self.finish(N::PatPath, mark, lo),
                }
            }
            _ => return self.err("expected pattern"),
        }
        Ok(())
    }

    #[inline]
    fn can_be_ident_pat(&self) -> bool {
        let next = self.nth(1);
        match next {
            T::OpenParen | T::OpenBrace | T::Bang => false,
            T::Dot => !self.nth_range_op(1),
            T::Colon => !self.nth_path_sep(1),
            _ => true,
        }
    }

    #[inline]
    fn nth_range_op(&self, n: usize) -> bool {
        self.nth(n) == T::Dot && self.nth(n + 1) == T::Dot && self.joint(self.pos + n)
    }

    fn ident_pat_rest(&mut self, mark: usize, lo: usize) -> R {
        match self.k() {
            T::Ident | T::RawIdent | T::KwSelfValue => self.bump(),
            _ => return self.err("expected identifier in pattern"),
        }
        if self.eat(T::At) {
            self.enter()?;
            self.pat(true)?;
            self.leave();
        }
        self.finish(N::PatIdent, mark, lo);
        Ok(())
    }

    fn struct_pat_fields(&mut self) -> R {
        self.expect(T::OpenBrace, "expected {")?;
        while !self.at(T::CloseBrace) {
            let mark = self.mark();
            let lo = self.pos;
            self.outer_attrs()?;
            if self.at_range_op() && self.range_op_len() == 2 {
                self.pos += 2;
                self.finish(N::FieldsRest, mark, lo);
                break;
            }
            if (self.at_ident() || self.at(T::Int)) && self.nth(1) == T::Colon && !self.nth_path_sep(1) {
                self.pos += 2;
                self.pat_top()?;
            } else {
                let inner = self.mark();
                let start = self.pos;
                if self.eat(T::KwBox) {
                    let ident = self.mark();
                    let ident_lo = self.pos;
                    self.eat(T::KwRef);
                    self.eat(T::KwMut);
                    self.ident_simple()?;
                    self.finish(N::PatIdent, ident, ident_lo);
                    self.finish(N::PatBox, inner, start);
                } else {
                    self.eat(T::KwRef);
                    self.eat(T::KwMut);
                    self.ident_simple()?;
                    self.finish(N::PatIdent, inner, start);
                }
            }
            self.finish(N::FieldPat, mark, lo);
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::CloseBrace, "expected } in struct pattern")
    }

    fn ident_simple(&mut self) -> R {
        if self.at_ident() {
            self.bump();
            Ok(())
        } else {
            self.err("expected field name")
        }
    }

    pub fn edition_2015(&self) -> bool {
        self.edition == Edition::E2015
    }
}
