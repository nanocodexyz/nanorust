use crate::read::Record;
use crate::schema::{self, NONE};
use crate::section::S;
use crate::text::Text;
use std::fmt::Write;

struct Cursor<'r, 'a> {
    record: &'r Record<'a>,
    at: usize,
}

impl Cursor<'_, '_> {
    fn next(&mut self) -> u32 {
        let word = self.record.u32(S::MirCode, self.at);
        self.at += 1;
        word
    }
}

fn block(out: &mut String, block: u32) {
    if block == NONE {
        out.push_str("none");
    } else {
        let _ = write!(out, "bb{block}");
    }
}

impl Text<'_, '_> {
    pub fn mir_const(&self, out: &mut String, id: u32) {
        let r = self.record;
        let row = id as usize;
        let kind = r.u8(S::McKind, row);
        let ty = r.u32(S::McTy, row);
        let a = r.u32(S::McA, row);
        let b = r.u32(S::McB, row);
        let value = r.u128(S::McValue, row);
        match kind {
            schema::MC_TY => {
                out.push_str("ty(");
                self.konst(out, a);
                out.push(')');
            }
            schema::MC_UNEVALUATED => {
                out.push_str("uneval ");
                out.push_str(&r.def_path_string(a));
                self.args_list(out, b, "::<", ">");
                let _ = write!(out, " p{value}");
            }
            schema::MC_INT => {
                let _ = write!(out, "{value}u{a}");
            }
            schema::MC_PTR => {
                out.push_str("ptr ");
                self.global_alloc(out, a);
                let _ = write!(out, "+{value} s{b}");
            }
            schema::MC_ZERO_SIZED => out.push_str("zst"),
            schema::MC_SLICE => {
                out.push_str("slice ");
                self.global_alloc(out, a);
                let _ = write!(out, " len {value}");
            }
            _ => {
                out.push_str("indirect ");
                self.global_alloc(out, a);
                let _ = write!(out, "+{value}");
            }
        }
        out.push_str(": ");
        self.ty(out, ty);
    }

    fn args_list(&self, out: &mut String, list: u32, open: &str, close: &str) {
        let r = self.record;
        if r.list_len(list) == 0 {
            return;
        }
        out.push_str(open);
        for (at, arg) in r.list(list).enumerate() {
            if at > 0 {
                out.push_str(", ");
            }
            self.arg(out, arg);
        }
        out.push_str(close);
    }

    pub fn global_alloc(&self, out: &mut String, id: u32) {
        let r = self.record;
        let row = id as usize;
        let kind = r.u8(S::GaKind, row);
        let a = r.u32(S::GaA, row);
        let b = r.u32(S::GaB, row);
        match kind & 7 {
            schema::GA_FUNCTION => {
                let _ = write!(out, "fn{} {}", kind >> 3, r.def_path_string(a));
                self.args_list(out, b, "<", ">");
                let _ = write!(out, " x{}", r.u32(S::GaC, row));
            }
            schema::GA_VTABLE => {
                out.push_str("vtable ");
                self.ty(out, a);
                self.args_list(out, b, " [", "]");
            }
            schema::GA_STATIC => {
                out.push_str("static ");
                out.push_str(&r.def_path_string(a));
            }
            schema::GA_MEMORY => {
                let alloc = a as usize;
                let _ = write!(out, "mem a{}", r.u8(S::AllocAlign, alloc));
                if r.u8(S::AllocFlags, alloc) & schema::ALLOC_MUTABLE != 0 {
                    out.push_str(" mut");
                }
                out.push_str(" [");
                for at in r.csr(S::AllocByteStart, alloc) {
                    let _ = write!(out, "{:02x}", r.u8(S::AllocBytes, at));
                }
                out.push_str("] prov[");
                for at in r.csr(S::AllocProvStart, alloc) {
                    let _ = write!(out, "{}->", r.u64(S::ProvOffset, at));
                    self.global_alloc(out, r.u32(S::ProvRef, at));
                    out.push(',');
                }
                out.push(']');
            }
            _ => {
                out.push_str("typeid ");
                self.ty(out, a);
            }
        }
    }

    fn place(&self, out: &mut String, c: &mut Cursor) {
        let local = c.next();
        let count = c.next();
        let _ = write!(out, "_{local}");
        for _ in 0..count {
            match c.next() {
                schema::PROJ_DEREF => out.push_str(".*"),
                schema::PROJ_FIELD => {
                    let field = c.next();
                    let _ = write!(out, ".{field}:");
                    let ty = c.next();
                    self.ty(out, ty);
                }
                schema::PROJ_INDEX => {
                    let _ = write!(out, "[_{}]", c.next());
                }
                schema::PROJ_CONSTANT_INDEX => {
                    let (offset, min, end) = (c.next(), c.next(), c.next());
                    let _ = write!(out, "[{offset} of {min}{}]", if end == 1 { "-" } else { "" });
                }
                schema::PROJ_SUBSLICE => {
                    let (from, to, end) = (c.next(), c.next(), c.next());
                    let _ = write!(out, "[{from}..{to}{}]", if end == 1 { "-" } else { "" });
                }
                schema::PROJ_DOWNCAST => {
                    let _ = write!(out, " as v{}", c.next());
                }
                schema::PROJ_OPAQUE_CAST => {
                    out.push_str(" opaque ");
                    let ty = c.next();
                    self.ty(out, ty);
                }
                schema::PROJ_UNWRAP_BINDER => {
                    out.push_str(" unwrap ");
                    let ty = c.next();
                    self.ty(out, ty);
                }
                _ => out.push_str(".phantom*"),
            }
        }
    }

    fn operand(&self, out: &mut String, c: &mut Cursor) {
        match c.next() {
            schema::OPERAND_COPY => {
                out.push_str("copy ");
                self.place(out, c);
            }
            schema::OPERAND_MOVE => {
                out.push_str("move ");
                self.place(out, c);
            }
            schema::OPERAND_CONST => {
                out.push_str("const ");
                let id = c.next();
                self.mir_const(out, id);
            }
            _ => {
                let _ = write!(out, "checks{}", c.next());
            }
        }
    }

    fn operands(&self, out: &mut String, c: &mut Cursor, count: u32) {
        for at in 0..count {
            if at > 0 {
                out.push_str(", ");
            }
            self.operand(out, c);
        }
    }

    fn rvalue(&self, out: &mut String, c: &mut Cursor) {
        let r = self.record;
        match c.next() {
            schema::RV_USE => {
                out.push_str("use ");
                self.operand(out, c);
                if c.next() == 1 {
                    out.push_str(" retag");
                }
            }
            schema::RV_REPEAT => {
                out.push('[');
                self.operand(out, c);
                out.push_str("; ");
                let count = c.next();
                self.konst(out, count);
                out.push(']');
            }
            schema::RV_REF => {
                out.push('&');
                let region = c.next();
                self.region(out, region);
                let _ = write!(out, " b{} ", c.next());
                self.place(out, c);
            }
            schema::RV_THREAD_LOCAL_REF => {
                let def = c.next();
                let _ = write!(out, "tls {}", r.def_path_string(def));
            }
            schema::RV_RAW_PTR => {
                let _ = write!(out, "&raw{} ", c.next());
                self.place(out, c);
            }
            schema::RV_CAST => {
                let (kind, ty) = (c.next(), c.next());
                let _ = write!(out, "cast{kind} ");
                self.operand(out, c);
                out.push_str(" as ");
                self.ty(out, ty);
            }
            schema::RV_BINARY => {
                let op = c.next();
                let _ = write!(out, "{}(", schema::BIN_NAMES[op as usize]);
                self.operands(out, c, 2);
                out.push(')');
            }
            schema::RV_UNARY => {
                let op = c.next();
                let _ = write!(out, "{}(", schema::UN_NAMES[op as usize]);
                self.operand(out, c);
                out.push(')');
            }
            schema::RV_DISCRIMINANT => {
                out.push_str("discriminant(");
                self.place(out, c);
                out.push(')');
            }
            schema::RV_AGGREGATE => {
                let (kind, a, b, list, field, count) = (c.next(), c.next(), c.next(), c.next(), c.next(), c.next());
                let _ = write!(out, "agg{kind} ");
                match kind {
                    schema::AGG_ARRAY | schema::AGG_RAW_PTR => self.ty(out, a),
                    schema::AGG_TUPLE => {}
                    _ => out.push_str(&r.def_path_string(a)),
                }
                let _ = write!(out, " v{b}");
                self.args_list(out, list, " <", ">");
                if field != NONE {
                    let _ = write!(out, " f{field}");
                }
                out.push_str(" (");
                self.operands(out, c, count);
                out.push(')');
            }
            schema::RV_COPY_FOR_DEREF => {
                out.push_str("deref_copy ");
                self.place(out, c);
            }
            schema::RV_WRAP_BINDER => {
                let ty = c.next();
                out.push_str("wrap ");
                self.operand(out, c);
                out.push_str(" as ");
                self.ty(out, ty);
            }
            _ => {
                let (ty, mutable) = (c.next(), c.next());
                let _ = write!(out, "reborrow{mutable} ");
                self.ty(out, ty);
                out.push(' ');
                self.place(out, c);
            }
        }
    }

    fn unwind(&self, out: &mut String, c: &mut Cursor) {
        let kind = c.next();
        let _ = write!(out, " unwind{kind}:");
        block(out, c.next());
    }

    fn location(&self, out: &mut String, c: &mut Cursor) {
        let location = c.next();
        out.push_str(" @");
        if location == schema::LOCATION_INCOMING {
            out.push_str("incoming");
        } else {
            self.mir_const(out, location);
        }
    }

    fn mir_statement(&self, out: &mut String, c: &mut Cursor) -> bool {
        out.push_str("    ");
        match c.next() {
            schema::ST_ASSIGN => {
                self.place(out, c);
                out.push_str(" = ");
                self.rvalue(out, c);
            }
            schema::ST_SET_DISCRIMINANT => {
                out.push_str("discr(");
                self.place(out, c);
                let _ = write!(out, ") = {}", c.next());
            }
            schema::ST_STORAGE_LIVE => {
                let _ = write!(out, "live _{}", c.next());
            }
            schema::ST_STORAGE_DEAD => {
                let _ = write!(out, "dead _{}", c.next());
            }
            schema::ST_ASSUME => {
                out.push_str("assume(");
                self.operand(out, c);
                out.push(')');
            }
            schema::ST_COPY_NONOVERLAPPING => {
                out.push_str("copy_nonoverlapping(");
                self.operands(out, c, 3);
                out.push(')');
            }
            schema::TM_GOTO => {
                out.push_str("goto ");
                block(out, c.next());
                return true;
            }
            schema::TM_SWITCH => {
                out.push_str("switch ");
                self.operand(out, c);
                out.push_str(" [");
                let count = c.next();
                for _ in 0..count {
                    let value = c.next() as u128 | (c.next() as u128) << 32 | (c.next() as u128) << 64 | (c.next() as u128) << 96;
                    let _ = write!(out, "{value}: ");
                    block(out, c.next());
                    out.push_str(", ");
                }
                out.push_str("] otherwise ");
                block(out, c.next());
                return true;
            }
            schema::TM_RESUME => {
                out.push_str("resume");
                return true;
            }
            schema::TM_TERMINATE => {
                let _ = write!(out, "terminate{}", c.next());
                return true;
            }
            schema::TM_RETURN => {
                out.push_str("return");
                return true;
            }
            schema::TM_UNREACHABLE => {
                out.push_str("unreachable");
                return true;
            }
            schema::TM_DROP => {
                out.push_str("drop ");
                self.place(out, c);
                out.push_str(" -> ");
                block(out, c.next());
                self.unwind(out, c);
                let _ = write!(out, " r{} d", c.next());
                block(out, c.next());
                self.location(out, c);
                return true;
            }
            schema::TM_CALL => {
                out.push_str("call ");
                self.operand(out, c);
                out.push('(');
                let count = c.next();
                self.operands(out, c, count);
                out.push_str(") -> ");
                self.place(out, c);
                out.push(' ');
                block(out, c.next());
                self.unwind(out, c);
                self.location(out, c);
                return true;
            }
            schema::TM_TAIL_CALL => {
                out.push_str("tailcall ");
                self.operand(out, c);
                out.push('(');
                let count = c.next();
                self.operands(out, c, count);
                out.push(')');
                self.location(out, c);
                return true;
            }
            schema::TM_ASSERT => {
                out.push_str("assert ");
                self.operand(out, c);
                let expected = c.next();
                let kind = c.next();
                let _ = write!(out, " == {expected} k{kind}(");
                match kind {
                    schema::ASSERT_BOUNDS_CHECK | schema::ASSERT_MISALIGNED => self.operands(out, c, 2),
                    schema::ASSERT_OVERFLOW => {
                        let op = c.next();
                        let _ = write!(out, "{} ", schema::BIN_NAMES[op as usize]);
                        self.operands(out, c, 2);
                    }
                    schema::ASSERT_OVERFLOW_NEG
                    | schema::ASSERT_DIVISION_BY_ZERO
                    | schema::ASSERT_REMAINDER_BY_ZERO
                    | schema::ASSERT_INVALID_ENUM => self.operand(out, c),
                    _ => {}
                }
                out.push_str(") -> ");
                block(out, c.next());
                self.unwind(out, c);
                self.location(out, c);
                return true;
            }
            _ => {
                out.push_str("unsupported");
                return true;
            }
        }
        false
    }

    pub fn body(&self, out: &mut String, row: usize) {
        let r = self.record;
        let def = r.u32(S::MirDef, row);
        let flags = r.u32(S::MirFlags, row);
        let _ = writeln!(
            out,
            "body {} flags={flags:#x} args={}",
            r.def_path_string(def),
            r.u32(S::MirArgCount, row)
        );
        for (at, local) in r.csr(S::MirLocalStart, row).enumerate() {
            let _ = write!(out, "  _{at}: ");
            self.ty(out, r.u32(S::LocalTy, local));
            if r.u8(S::LocalFlags, local) & schema::LOCAL_MUT != 0 {
                out.push_str(" mut");
            }
            out.push('\n');
        }
        for (at, block_row) in r.csr(S::MirBlockStart, row).enumerate() {
            let cleanup = r.u8(S::BlockFlags, block_row) & schema::BLOCK_CLEANUP != 0;
            let _ = writeln!(out, "  bb{at}{}:", if cleanup { " cleanup" } else { "" });
            let mut cursor = Cursor {
                record: r,
                at: r.u32(S::BlockCode, block_row) as usize,
            };
            loop {
                let done = self.mir_statement(out, &mut cursor);
                out.push('\n');
                if done {
                    break;
                }
            }
        }
    }
}
