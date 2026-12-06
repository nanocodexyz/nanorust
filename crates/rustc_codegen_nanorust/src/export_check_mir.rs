use crate::export_check::Printer;
use crate::export_mir::instance_code;
use nanorust_export::schema;
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc, Scalar};
use rustc_middle::mir::{
    self, AggregateKind, AssertKind, BinOp, Body, BorrowKind, ConstValue, FakeBorrowKind, MutBorrowKind, NonDivergingIntrinsic, Operand,
    Place, ProjectionElem, RawPtrKind, RuntimeChecks, Rvalue, StatementKind, TerminatorKind, UnOp, UnwindAction, UnwindTerminateReason,
};
use rustc_middle::ty::adjustment::PointerCoercion;
use std::fmt::Write;

fn block(out: &mut String, block: Option<mir::BasicBlock>) {
    match block {
        Some(block) => {
            let _ = write!(out, "bb{}", block.as_u32());
        }
        None => out.push_str("none"),
    }
}

fn bin_name(op: BinOp) -> String {
    format!("{op:?}")
}

fn un_name(op: UnOp) -> &'static str {
    match op {
        UnOp::Not => "Not",
        UnOp::Neg => "Neg",
        UnOp::PtrMetadata => "PtrMetadata",
    }
}

fn cast_code(kind: mir::CastKind) -> u32 {
    use mir::CastKind as C;
    match kind {
        C::PointerExposeProvenance => 0,
        C::PointerWithExposedProvenance => 1,
        C::PointerCoercion(coercion, source) => {
            let code = match coercion {
                PointerCoercion::ReifyFnPointer(safety) => 2 + safety.is_unsafe() as u32,
                PointerCoercion::UnsafeFnPointer => 4,
                PointerCoercion::ClosureFnPointer(safety) => 5 + safety.is_unsafe() as u32,
                PointerCoercion::MutToConstPointer => 7,
                PointerCoercion::ArrayToPointer => 8,
                PointerCoercion::Unsize => 9,
            };
            code | if matches!(source, mir::CoercionSource::Implicit) {
                schema::CAST_IMPLICIT
            } else {
                0
            }
        }
        C::IntToInt => 10,
        C::FloatToInt => 11,
        C::FloatToFloat => 12,
        C::IntToFloat => 13,
        C::PtrToPtr => 14,
        C::FnPtrToPtr => 15,
        C::Transmute => 16,
        C::BoxDerefTransmute => 17,
        C::Subtype => schema::CAST_SUBTYPE,
    }
}

impl<'tcx> Printer<'tcx> {
    pub fn mir_const(&self, out: &mut String, constant: mir::Const<'tcx>) {
        let ty = match constant {
            mir::Const::Ty(ty, konst) => {
                out.push_str("ty(");
                self.konst(out, konst);
                out.push(')');
                ty
            }
            mir::Const::Unevaluated(unevaluated, ty) => {
                out.push_str("uneval ");
                self.path(out, unevaluated.def);
                let args: Vec<_> = unevaluated.args.iter().collect();
                self.args(out, &args, "::<", ">");
                let _ = write!(out, " p{}", unevaluated.promoted.map(|promoted| promoted.as_u32() + 1).unwrap_or(0));
                ty
            }
            mir::Const::Val(value, ty) => {
                match value {
                    ConstValue::Scalar(Scalar::Int(int)) => {
                        let _ = write!(out, "{}u{}", int.to_bits_unchecked(), int.size().bytes());
                    }
                    ConstValue::Scalar(Scalar::Ptr(pointer, size)) => {
                        let (provenance, offset) = pointer.into_raw_parts();
                        out.push_str("ptr ");
                        self.global_alloc(out, provenance.alloc_id());
                        let _ = write!(out, "+{} s{}", offset.bytes(), size.get());
                    }
                    ConstValue::ZeroSized => out.push_str("zst"),
                    ConstValue::Slice { alloc_id, meta } => {
                        out.push_str("slice ");
                        self.global_alloc(out, alloc_id);
                        let _ = write!(out, " len {meta}");
                    }
                    ConstValue::Indirect { alloc_id, offset } => {
                        out.push_str("indirect ");
                        self.global_alloc(out, alloc_id);
                        let _ = write!(out, "+{}", offset.bytes());
                    }
                }
                ty
            }
        };
        out.push_str(": ");
        self.ty(out, ty);
    }

    fn global_alloc(&self, out: &mut String, alloc_id: AllocId) {
        match self.tcx.global_alloc(alloc_id) {
            GlobalAlloc::Function { instance } => {
                let (code, extra_ty, extra) = instance_code(instance);
                let _ = write!(out, "fn{code} ");
                self.path(out, instance.def_id());
                let mut args: Vec<_> = instance.args.iter().collect();
                if let Some(ty) = extra_ty {
                    args.push(ty.into());
                }
                self.args(out, &args, "<", ">");
                let _ = write!(out, " x{extra}");
            }
            GlobalAlloc::VTable(ty, preds) => {
                out.push_str("vtable ");
                self.ty(out, ty);
                if !preds.is_empty() {
                    out.push_str(" [");
                    for (at, pred) in preds.iter().enumerate() {
                        if at > 0 {
                            out.push_str(", ");
                        }
                        self.existential(out, pred);
                    }
                    out.push(']');
                }
            }
            GlobalAlloc::Static(def) => {
                out.push_str("static ");
                self.path(out, def);
            }
            GlobalAlloc::Memory(allocation) => {
                let inner = allocation.inner();
                let _ = write!(out, "mem a{}", inner.align.bytes().trailing_zeros());
                if inner.mutability.is_mut() {
                    out.push_str(" mut");
                }
                out.push_str(" [");
                for byte in inner.inspect_with_uninit_and_ptr_outside_interpreter(0..inner.len()) {
                    let _ = write!(out, "{byte:02x}");
                }
                out.push_str("] prov[");
                for (offset, provenance) in inner.provenance().ptrs().iter() {
                    let _ = write!(out, "{}->", offset.bytes());
                    self.global_alloc(out, provenance.alloc_id());
                    out.push(',');
                }
                out.push(']');
            }
            GlobalAlloc::TypeId { ty } => {
                out.push_str("typeid ");
                self.ty(out, ty);
            }
        }
    }

    fn place(&self, out: &mut String, place: Place<'tcx>) {
        let _ = write!(out, "_{}", place.local.as_u32());
        for element in place.projection.iter() {
            match element {
                ProjectionElem::Deref => out.push_str(".*"),
                ProjectionElem::Field(field, ty) => {
                    let _ = write!(out, ".{}:", field.as_u32());
                    self.ty(out, ty);
                }
                ProjectionElem::Index(local) => {
                    let _ = write!(out, "[_{}]", local.as_u32());
                }
                ProjectionElem::ConstantIndex {
                    offset,
                    min_length,
                    from_end,
                } => {
                    let _ = write!(out, "[{offset} of {min_length}{}]", if from_end { "-" } else { "" });
                }
                ProjectionElem::Subslice { from, to, from_end } => {
                    let _ = write!(out, "[{from}..{to}{}]", if from_end { "-" } else { "" });
                }
                ProjectionElem::Downcast(_, variant) => {
                    let _ = write!(out, " as v{}", variant.as_u32());
                }
                ProjectionElem::OpaqueCast(ty) => {
                    out.push_str(" opaque ");
                    self.ty(out, ty);
                }
                ProjectionElem::UnwrapUnsafeBinder(ty) => {
                    out.push_str(" unwrap ");
                    self.ty(out, ty);
                }
                ProjectionElem::PhantomDeref => out.push_str(".phantom*"),
            }
        }
    }

    fn operand(&self, out: &mut String, operand: &Operand<'tcx>) {
        match operand {
            Operand::Copy(place) => {
                out.push_str("copy ");
                self.place(out, *place);
            }
            Operand::Move(place) => {
                out.push_str("move ");
                self.place(out, *place);
            }
            Operand::Constant(constant) => {
                out.push_str("const ");
                self.mir_const(out, constant.const_);
            }
            Operand::RuntimeChecks(checks) => {
                let which = match checks {
                    RuntimeChecks::UbChecks => 0,
                    RuntimeChecks::ContractChecks => 1,
                    RuntimeChecks::OverflowChecks => 2,
                };
                let _ = write!(out, "checks{which}");
            }
        }
    }

    fn operands<'a>(&self, out: &mut String, operands: impl Iterator<Item = &'a Operand<'tcx>>)
    where
        'tcx: 'a,
    {
        for (at, operand) in operands.enumerate() {
            if at > 0 {
                out.push_str(", ");
            }
            self.operand(out, operand);
        }
    }

    fn rvalue(&self, out: &mut String, rvalue: &Rvalue<'tcx>) {
        match rvalue {
            Rvalue::Use(operand, retag) => {
                out.push_str("use ");
                self.operand(out, operand);
                if matches!(retag, mir::WithRetag::Yes) {
                    out.push_str(" retag");
                }
            }
            Rvalue::Repeat(operand, count) => {
                out.push('[');
                self.operand(out, operand);
                out.push_str("; ");
                self.konst(out, *count);
                out.push(']');
            }
            Rvalue::Ref(region, kind, place) => {
                out.push('&');
                self.region(out, *region);
                let kind = match kind {
                    BorrowKind::Shared => schema::BORROW_SHARED,
                    BorrowKind::Fake(FakeBorrowKind::Shallow) => schema::BORROW_FAKE_SHALLOW,
                    BorrowKind::Fake(FakeBorrowKind::Deep) => schema::BORROW_FAKE_DEEP,
                    BorrowKind::Mut {
                        kind: MutBorrowKind::Default,
                    } => schema::BORROW_MUT,
                    BorrowKind::Mut {
                        kind: MutBorrowKind::TwoPhaseBorrow,
                    } => schema::BORROW_TWO_PHASE,
                    BorrowKind::Mut {
                        kind: MutBorrowKind::ClosureCapture,
                    } => schema::BORROW_CLOSURE_CAPTURE,
                };
                let _ = write!(out, " b{kind} ");
                self.place(out, *place);
            }
            Rvalue::ThreadLocalRef(def) => {
                out.push_str("tls ");
                self.path(out, *def);
            }
            Rvalue::RawPtr(kind, place) => {
                let kind = match kind {
                    RawPtrKind::Mut => schema::RAW_MUT,
                    RawPtrKind::Const => schema::RAW_CONST,
                    RawPtrKind::FakeForPtrMetadata => schema::RAW_FAKE_FOR_PTR_METADATA,
                };
                let _ = write!(out, "&raw{kind} ");
                self.place(out, *place);
            }
            Rvalue::Cast(kind, operand, ty) => {
                let _ = write!(out, "cast{} ", cast_code(*kind));
                self.operand(out, operand);
                out.push_str(" as ");
                self.ty(out, *ty);
            }
            Rvalue::BinaryOp(op, operands) => {
                let _ = write!(out, "{}(", bin_name(*op));
                self.operands(out, [&operands.0, &operands.1].into_iter());
                out.push(')');
            }
            Rvalue::UnaryOp(op, operand) => {
                let _ = write!(out, "{}(", un_name(*op));
                self.operand(out, operand);
                out.push(')');
            }
            Rvalue::Discriminant(place) => {
                out.push_str("discriminant(");
                self.place(out, *place);
                out.push(')');
            }
            Rvalue::Aggregate(kind, operands) => {
                let (code, variant, args, field) = match &**kind {
                    AggregateKind::Array(_) => (schema::AGG_ARRAY, 0, None, None),
                    AggregateKind::Tuple => (schema::AGG_TUPLE, 0, None, None),
                    AggregateKind::Adt(_, variant, args, _, field) => (schema::AGG_ADT, variant.as_u32(), Some(*args), *field),
                    AggregateKind::Closure(_, args) => (schema::AGG_CLOSURE, 0, Some(*args), None),
                    AggregateKind::Coroutine(_, args) => (schema::AGG_COROUTINE, 0, Some(*args), None),
                    AggregateKind::CoroutineClosure(_, args) => (schema::AGG_COROUTINE_CLOSURE, 0, Some(*args), None),
                    AggregateKind::RawPtr(_, mutability) => (schema::AGG_RAW_PTR, mutability.is_mut() as u32, None, None),
                };
                let _ = write!(out, "agg{code} ");
                match &**kind {
                    AggregateKind::Array(ty) | AggregateKind::RawPtr(ty, _) => self.ty(out, *ty),
                    AggregateKind::Tuple => {}
                    AggregateKind::Adt(def, ..)
                    | AggregateKind::Closure(def, _)
                    | AggregateKind::Coroutine(def, _)
                    | AggregateKind::CoroutineClosure(def, _) => self.path(out, *def),
                }
                let _ = write!(out, " v{variant}");
                if let Some(args) = args {
                    let args: Vec<_> = args.iter().collect();
                    self.args(out, &args, " <", ">");
                }
                if let Some(field) = field {
                    let _ = write!(out, " f{}", field.as_u32());
                }
                out.push_str(" (");
                self.operands(out, operands.iter());
                out.push(')');
            }
            Rvalue::CopyForDeref(place) => {
                out.push_str("deref_copy ");
                self.place(out, *place);
            }
            Rvalue::WrapUnsafeBinder(operand, ty) => {
                out.push_str("wrap ");
                self.operand(out, operand);
                out.push_str(" as ");
                self.ty(out, *ty);
            }
            Rvalue::Reborrow(ty, mutability, place) => {
                let _ = write!(out, "reborrow{} ", mutability.is_mut() as u32);
                self.ty(out, *ty);
                out.push(' ');
                self.place(out, *place);
            }
        }
    }

    fn unwind(&self, out: &mut String, action: UnwindAction) {
        let (kind, target) = match action {
            UnwindAction::Continue => (schema::UNWIND_CONTINUE, None),
            UnwindAction::Unreachable => (schema::UNWIND_UNREACHABLE, None),
            UnwindAction::Terminate(UnwindTerminateReason::Abi) => (schema::UNWIND_TERMINATE_ABI, None),
            UnwindAction::Terminate(_) => (schema::UNWIND_TERMINATE_CLEANUP, None),
            UnwindAction::Cleanup(block) => (schema::UNWIND_CLEANUP, Some(block)),
        };
        let _ = write!(out, " unwind{kind}:");
        block(out, target);
    }

    fn location(&self, out: &mut String, body: &Body<'tcx>, source_info: mir::SourceInfo) {
        let tcx = self.tcx;
        out.push_str(" @");
        match body.caller_location_span(source_info, Some(None), tcx, Some) {
            None => out.push_str("incoming"),
            Some(span) => self.mir_const(out, mir::Const::Val(tcx.span_as_caller_location(span), tcx.caller_location_ty())),
        }
    }

    fn statement(&self, out: &mut String, kind: &StatementKind<'tcx>) {
        let start = out.len();
        out.push_str("    ");
        match kind {
            StatementKind::Assign(assign) => {
                self.place(out, assign.0);
                out.push_str(" = ");
                self.rvalue(out, &assign.1);
            }
            StatementKind::SetDiscriminant { place, variant_index } => {
                out.push_str("discr(");
                self.place(out, **place);
                let _ = write!(out, ") = {}", variant_index.as_u32());
            }
            StatementKind::StorageLive(local) => {
                let _ = write!(out, "live _{}", local.as_u32());
            }
            StatementKind::StorageDead(local) => {
                let _ = write!(out, "dead _{}", local.as_u32());
            }
            StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
                NonDivergingIntrinsic::Assume(operand) => {
                    out.push_str("assume(");
                    self.operand(out, operand);
                    out.push(')');
                }
                NonDivergingIntrinsic::CopyNonOverlapping(copy) => {
                    out.push_str("copy_nonoverlapping(");
                    self.operands(out, [&copy.src, &copy.dst, &copy.count].into_iter());
                    out.push(')');
                }
            },
            _ => {
                out.truncate(start);
                return;
            }
        }
        out.push('\n');
    }

    fn terminator(&self, out: &mut String, body: &Body<'tcx>, terminator: &mir::Terminator<'tcx>) {
        out.push_str("    ");
        match &terminator.kind {
            TerminatorKind::Goto { target, .. } => {
                out.push_str("goto ");
                block(out, Some(*target));
            }
            TerminatorKind::FalseEdge { real_target, .. } | TerminatorKind::FalseUnwind { real_target, .. } => {
                out.push_str("goto ");
                block(out, Some(*real_target));
            }
            TerminatorKind::SwitchInt { discr, targets } => {
                out.push_str("switch ");
                self.operand(out, discr);
                out.push_str(" [");
                for (value, target) in targets.iter() {
                    let _ = write!(out, "{value}: ");
                    block(out, Some(target));
                    out.push_str(", ");
                }
                out.push_str("] otherwise ");
                block(out, Some(targets.otherwise()));
            }
            TerminatorKind::UnwindResume => out.push_str("resume"),
            TerminatorKind::UnwindTerminate(reason) => {
                let _ = write!(out, "terminate{}", matches!(reason, UnwindTerminateReason::Abi) as u32);
            }
            TerminatorKind::Return => out.push_str("return"),
            TerminatorKind::Unreachable => out.push_str("unreachable"),
            TerminatorKind::Drop {
                place,
                target,
                unwind,
                replace,
                drop,
            } => {
                out.push_str("drop ");
                self.place(out, *place);
                out.push_str(" -> ");
                block(out, Some(*target));
                self.unwind(out, *unwind);
                let _ = write!(out, " r{} d", *replace as u32);
                block(out, *drop);
                self.location(out, body, terminator.source_info);
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                unwind,
                ..
            } => {
                out.push_str("call ");
                self.operand(out, func);
                out.push('(');
                self.operands(out, args.iter().map(|arg| &arg.node));
                out.push_str(") -> ");
                self.place(out, *destination);
                out.push(' ');
                block(out, *target);
                self.unwind(out, *unwind);
                self.location(out, body, terminator.source_info);
            }
            TerminatorKind::TailCall { func, args, .. } => {
                out.push_str("tailcall ");
                self.operand(out, func);
                out.push('(');
                self.operands(out, args.iter().map(|arg| &arg.node));
                out.push(')');
                self.location(out, body, terminator.source_info);
            }
            TerminatorKind::Assert {
                cond,
                expected,
                msg,
                target,
                unwind,
            } => {
                out.push_str("assert ");
                self.operand(out, cond);
                let (kind, ops): (u32, Vec<&Operand<'tcx>>) = match &**msg {
                    AssertKind::BoundsCheck { len, index } => (schema::ASSERT_BOUNDS_CHECK, vec![len, index]),
                    AssertKind::Overflow(_, left, right) => (schema::ASSERT_OVERFLOW, vec![left, right]),
                    AssertKind::OverflowNeg(operand) => (schema::ASSERT_OVERFLOW_NEG, vec![operand]),
                    AssertKind::DivisionByZero(operand) => (schema::ASSERT_DIVISION_BY_ZERO, vec![operand]),
                    AssertKind::RemainderByZero(operand) => (schema::ASSERT_REMAINDER_BY_ZERO, vec![operand]),
                    AssertKind::ResumedAfterReturn(_) => (schema::ASSERT_RESUMED_AFTER_RETURN, vec![]),
                    AssertKind::ResumedAfterPanic(_) => (schema::ASSERT_RESUMED_AFTER_PANIC, vec![]),
                    AssertKind::ResumedAfterDrop(_) => (schema::ASSERT_RESUMED_AFTER_DROP, vec![]),
                    AssertKind::MisalignedPointerDereference { required, found } => (schema::ASSERT_MISALIGNED, vec![required, found]),
                    AssertKind::NullPointerDereference => (schema::ASSERT_NULL_DEREF, vec![]),
                    AssertKind::NullReferenceConstructed => (schema::ASSERT_NULL_REFERENCE, vec![]),
                    AssertKind::InvalidEnumConstruction(operand) => (schema::ASSERT_INVALID_ENUM, vec![operand]),
                };
                let _ = write!(out, " == {} k{kind}(", *expected as u32);
                if let AssertKind::Overflow(op, ..) = &**msg {
                    let _ = write!(out, "{} ", bin_name(*op));
                }
                self.operands(out, ops.into_iter());
                out.push_str(") -> ");
                block(out, Some(*target));
                self.unwind(out, *unwind);
                self.location(out, body, terminator.source_info);
            }
            TerminatorKind::Yield { .. } | TerminatorKind::CoroutineDrop | TerminatorKind::InlineAsm { .. } => out.push_str("unsupported"),
        }
        out.push('\n');
    }

    pub fn body(&self, out: &mut String, def: rustc_hir::def_id::DefId, body: &Body<'tcx>, flags: u32) {
        let mut path = String::new();
        self.path(&mut path, def);
        let _ = writeln!(out, "body {path} flags={flags:#x} args={}", body.arg_count);
        for (at, local) in body.local_decls.iter().enumerate() {
            let _ = write!(out, "  _{at}: ");
            self.ty(out, local.ty);
            if local.mutability.is_mut() {
                out.push_str(" mut");
            }
            out.push('\n');
        }
        for (at, data) in body.basic_blocks.iter().enumerate() {
            let _ = writeln!(out, "  bb{at}{}:", if data.is_cleanup { " cleanup" } else { "" });
            for statement in &data.statements {
                self.statement(out, &statement.kind);
            }
            self.terminator(out, body, data.terminator());
        }
    }
}
