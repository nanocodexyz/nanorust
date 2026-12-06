use crate::mir::{AssertMessage, Body, Op, Operand, Operands, Place, Proj, Rvalue, Statement, Terminator, Unwind};
use crate::schema::{self, NONE};
use crate::section::S;
use crate::text::Text;
use std::fmt::Write;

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

    fn place(&self, out: &mut String, place: &Place) {
        let _ = write!(out, "_{}", place.local);
        for projection in place.projections() {
            match projection {
                Proj::Deref => out.push_str(".*"),
                Proj::Field { field, ty } => {
                    let _ = write!(out, ".{field}:");
                    self.ty(out, ty);
                }
                Proj::Index { local } => {
                    let _ = write!(out, "[_{local}]");
                }
                Proj::ConstantIndex {
                    offset,
                    min_length,
                    from_end,
                } => {
                    let _ = write!(out, "[{offset} of {min_length}{}]", if from_end { "-" } else { "" });
                }
                Proj::Subslice { from, to, from_end } => {
                    let _ = write!(out, "[{from}..{to}{}]", if from_end { "-" } else { "" });
                }
                Proj::Downcast { variant } => {
                    let _ = write!(out, " as v{variant}");
                }
                Proj::OpaqueCast { ty } => {
                    out.push_str(" opaque ");
                    self.ty(out, ty);
                }
                Proj::UnwrapUnsafeBinder { ty } => {
                    out.push_str(" unwrap ");
                    self.ty(out, ty);
                }
                Proj::PhantomDeref => out.push_str(".phantom*"),
            }
        }
    }

    fn operand(&self, out: &mut String, operand: &Operand) {
        match operand {
            Operand::Copy(place) => {
                out.push_str("copy ");
                self.place(out, place);
            }
            Operand::Move(place) => {
                out.push_str("move ");
                self.place(out, place);
            }
            Operand::Const(id) => {
                out.push_str("const ");
                self.mir_const(out, *id);
            }
            Operand::RuntimeChecks(which) => {
                let _ = write!(out, "checks{which}");
            }
        }
    }

    fn operands(&self, out: &mut String, operands: &Operands) {
        for (at, operand) in operands.iter().enumerate() {
            if at > 0 {
                out.push_str(", ");
            }
            self.operand(out, &operand);
        }
    }

    fn pair(&self, out: &mut String, left: &Operand, right: &Operand) {
        self.operand(out, left);
        out.push_str(", ");
        self.operand(out, right);
    }

    fn rvalue(&self, out: &mut String, rvalue: &Rvalue) {
        let r = self.record;
        match rvalue {
            Rvalue::Use { operand, retag } => {
                out.push_str("use ");
                self.operand(out, operand);
                if *retag {
                    out.push_str(" retag");
                }
            }
            Rvalue::Repeat { operand, count } => {
                out.push('[');
                self.operand(out, operand);
                out.push_str("; ");
                self.konst(out, *count);
                out.push(']');
            }
            Rvalue::Ref { region, kind, place } => {
                out.push('&');
                self.region(out, *region);
                let _ = write!(out, " b{kind} ");
                self.place(out, place);
            }
            Rvalue::ThreadLocalRef { def } => {
                let _ = write!(out, "tls {}", r.def_path_string(*def));
            }
            Rvalue::RawPtr { kind, place } => {
                let _ = write!(out, "&raw{kind} ");
                self.place(out, place);
            }
            Rvalue::Cast { kind, ty, operand } => {
                let _ = write!(out, "cast{kind} ");
                self.operand(out, operand);
                out.push_str(" as ");
                self.ty(out, *ty);
            }
            Rvalue::Binary { op, left, right } => {
                let _ = write!(out, "{}(", schema::BIN_NAMES[*op as usize]);
                self.pair(out, left, right);
                out.push(')');
            }
            Rvalue::Unary { op, operand } => {
                let _ = write!(out, "{}(", schema::UN_NAMES[*op as usize]);
                self.operand(out, operand);
                out.push(')');
            }
            Rvalue::Discriminant { place } => {
                out.push_str("discriminant(");
                self.place(out, place);
                out.push(')');
            }
            Rvalue::Aggregate {
                kind,
                a,
                b,
                list,
                field,
                operands,
            } => {
                let _ = write!(out, "agg{kind} ");
                match *kind {
                    schema::AGG_ARRAY | schema::AGG_RAW_PTR => self.ty(out, *a),
                    schema::AGG_TUPLE => {}
                    _ => out.push_str(&r.def_path_string(*a)),
                }
                let _ = write!(out, " v{b}");
                self.args_list(out, *list, " <", ">");
                if *field != NONE {
                    let _ = write!(out, " f{field}");
                }
                out.push_str(" (");
                self.operands(out, operands);
                out.push(')');
            }
            Rvalue::CopyForDeref { place } => {
                out.push_str("deref_copy ");
                self.place(out, place);
            }
            Rvalue::WrapUnsafeBinder { ty, operand } => {
                out.push_str("wrap ");
                self.operand(out, operand);
                out.push_str(" as ");
                self.ty(out, *ty);
            }
            Rvalue::Reborrow { ty, mutable, place } => {
                let _ = write!(out, "reborrow{} ", *mutable as u32);
                self.ty(out, *ty);
                out.push(' ');
                self.place(out, place);
            }
        }
    }

    fn unwind(&self, out: &mut String, unwind: Unwind) {
        let _ = write!(out, " unwind{}:", unwind.kind);
        block(out, unwind.block);
    }

    fn location(&self, out: &mut String, location: u32) {
        out.push_str(" @");
        if location == schema::LOCATION_INCOMING {
            out.push_str("incoming");
        } else {
            self.mir_const(out, location);
        }
    }

    fn statement(&self, out: &mut String, statement: &Statement) {
        match statement {
            Statement::Assign { place, rvalue } => {
                self.place(out, place);
                out.push_str(" = ");
                self.rvalue(out, rvalue);
            }
            Statement::SetDiscriminant { place, variant } => {
                out.push_str("discr(");
                self.place(out, place);
                let _ = write!(out, ") = {variant}");
            }
            Statement::StorageLive { local } => {
                let _ = write!(out, "live _{local}");
            }
            Statement::StorageDead { local } => {
                let _ = write!(out, "dead _{local}");
            }
            Statement::Assume { operand } => {
                out.push_str("assume(");
                self.operand(out, operand);
                out.push(')');
            }
            Statement::CopyNonOverlapping { src, dst, count } => {
                out.push_str("copy_nonoverlapping(");
                self.pair(out, src, dst);
                out.push_str(", ");
                self.operand(out, count);
                out.push(')');
            }
        }
    }

    fn terminator(&self, out: &mut String, terminator: &Terminator) {
        match terminator {
            Terminator::Goto { target } => {
                out.push_str("goto ");
                block(out, *target);
            }
            Terminator::Switch { discr, targets, otherwise } => {
                out.push_str("switch ");
                self.operand(out, discr);
                out.push_str(" [");
                for (value, target) in targets.iter() {
                    let _ = write!(out, "{value}: ");
                    block(out, target);
                    out.push_str(", ");
                }
                out.push_str("] otherwise ");
                block(out, *otherwise);
            }
            Terminator::Resume => out.push_str("resume"),
            Terminator::Terminate { abi } => {
                let _ = write!(out, "terminate{}", *abi as u32);
            }
            Terminator::Return => out.push_str("return"),
            Terminator::Unreachable => out.push_str("unreachable"),
            Terminator::Drop {
                place,
                target,
                unwind,
                replace,
                drop,
                location,
            } => {
                out.push_str("drop ");
                self.place(out, place);
                out.push_str(" -> ");
                block(out, *target);
                self.unwind(out, *unwind);
                let _ = write!(out, " r{} d", *replace as u32);
                block(out, *drop);
                self.location(out, *location);
            }
            Terminator::Call {
                func,
                args,
                destination,
                target,
                unwind,
                location,
            } => {
                out.push_str("call ");
                self.operand(out, func);
                out.push('(');
                self.operands(out, args);
                out.push_str(") -> ");
                self.place(out, destination);
                out.push(' ');
                block(out, *target);
                self.unwind(out, *unwind);
                self.location(out, *location);
            }
            Terminator::TailCall { func, args, location } => {
                out.push_str("tailcall ");
                self.operand(out, func);
                out.push('(');
                self.operands(out, args);
                out.push(')');
                self.location(out, *location);
            }
            Terminator::Assert {
                cond,
                expected,
                message,
                target,
                unwind,
                location,
            } => {
                out.push_str("assert ");
                self.operand(out, cond);
                let kind = match message {
                    AssertMessage::BoundsCheck { .. } => schema::ASSERT_BOUNDS_CHECK,
                    AssertMessage::Overflow { .. } => schema::ASSERT_OVERFLOW,
                    AssertMessage::OverflowNeg { .. } => schema::ASSERT_OVERFLOW_NEG,
                    AssertMessage::DivisionByZero { .. } => schema::ASSERT_DIVISION_BY_ZERO,
                    AssertMessage::RemainderByZero { .. } => schema::ASSERT_REMAINDER_BY_ZERO,
                    AssertMessage::Misaligned { .. } => schema::ASSERT_MISALIGNED,
                    AssertMessage::InvalidEnum { .. } => schema::ASSERT_INVALID_ENUM,
                    AssertMessage::Other { kind } => *kind,
                };
                let _ = write!(out, " == {} k{kind}(", *expected as u32);
                match message {
                    AssertMessage::BoundsCheck { len, index } => self.pair(out, len, index),
                    AssertMessage::Misaligned { required, found } => self.pair(out, required, found),
                    AssertMessage::Overflow { op, left, right } => {
                        let _ = write!(out, "{} ", schema::BIN_NAMES[*op as usize]);
                        self.pair(out, left, right);
                    }
                    AssertMessage::OverflowNeg { operand }
                    | AssertMessage::DivisionByZero { operand }
                    | AssertMessage::RemainderByZero { operand }
                    | AssertMessage::InvalidEnum { operand } => self.operand(out, operand),
                    AssertMessage::Other { .. } => {}
                }
                out.push_str(") -> ");
                block(out, *target);
                self.unwind(out, *unwind);
                self.location(out, *location);
            }
            Terminator::Unsupported => out.push_str("unsupported"),
        }
    }

    pub fn body(&self, out: &mut String, row: usize) {
        let r = self.record;
        let body = Body::new(r, row);
        let flags = r.u32(S::MirFlags, row);
        let _ = writeln!(
            out,
            "body {} flags={flags:#x} args={}",
            r.def_path_string(body.def()),
            body.arg_count()
        );
        for (at, (ty, mutable)) in body.locals().enumerate() {
            let _ = write!(out, "  _{at}: ");
            self.ty(out, ty);
            if mutable {
                out.push_str(" mut");
            }
            out.push('\n');
        }
        for at in 0..body.block_count() {
            let data = body.block(at as u32);
            let _ = writeln!(out, "  bb{at}{}:", if data.cleanup() { " cleanup" } else { "" });
            for op in data.ops() {
                out.push_str("    ");
                match op {
                    Op::Statement(statement) => self.statement(out, &statement),
                    Op::Terminator(terminator) => self.terminator(out, &terminator),
                }
                out.push('\n');
            }
        }
    }
}
