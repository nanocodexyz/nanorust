use crate::export::Cx;
use nanorust_export::S;
use nanorust_export::schema::{self, NONE, TAG_TY, tagged};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc, Scalar};
use rustc_middle::mir::{
    self, AggregateKind, AssertKind, BinOp, Body, BorrowKind, CastKind, ConstValue, FakeBorrowKind, MutBorrowKind, NonDivergingIntrinsic,
    Operand, Place, ProjectionElem, RawPtrKind, RuntimeChecks, Rvalue, StatementKind, TerminatorKind, UnOp, UnwindAction,
    UnwindTerminateReason,
};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, Instance, InstanceKind, ShimKind};

pub fn wants_mir(tcx: ty::TyCtxt<'_>, def: DefId) -> bool {
    let kind = tcx.def_kind(def);
    if !matches!(kind, DefKind::Fn | DefKind::AssocFn | DefKind::Closure) || !tcx.is_mir_available(def) {
        return false;
    }
    kind == DefKind::Closure || tcx.generics_of(def).requires_monomorphization(tcx) || tcx.cross_crate_inlinable(def)
}

pub fn instance_code(instance: Instance<'_>) -> (u32, Option<ty::Ty<'_>>, u32) {
    match instance.def {
        InstanceKind::Item(_) => (0, None, 0),
        InstanceKind::Intrinsic(_) => (1, None, 0),
        InstanceKind::LlvmIntrinsic(_) => (2, None, 0),
        InstanceKind::Virtual(_, index) => (3, None, index as u32),
        InstanceKind::Shim(shim) => match shim {
            ShimKind::VTable(_) => (4, None, 0),
            ShimKind::Reify(_, reason) => (5, None, reason.map(|reason| reason as u32 + 1).unwrap_or(0)),
            ShimKind::FnPtr(_, ty) => (6, Some(ty), 0),
            ShimKind::ClosureOnce { track_caller, .. } => (7, None, track_caller as u32),
            ShimKind::ConstructCoroutineInClosure { receiver_by_ref, .. } => (8, None, receiver_by_ref as u32),
            ShimKind::ThreadLocal(_) => (9, None, 0),
            ShimKind::FutureDropPoll(_, ty, _) => (10, Some(ty), 0),
            ShimKind::DropGlue(_, ty) => (11, ty, 0),
            ShimKind::Clone(_, ty) => (12, Some(ty), 0),
            ShimKind::FnAddrAsPtr(_, ty) => (13, Some(ty), 0),
            ShimKind::FnPtrFromPtr(_, ty) => (14, Some(ty), 0),
            ShimKind::AsyncDropGlueCtor(_, ty) => (15, Some(ty), 0),
            ShimKind::AsyncDropGlue(_, ty) => (16, Some(ty), 0),
        },
    }
}

fn unwind(action: UnwindAction) -> [u32; 2] {
    match action {
        UnwindAction::Continue => [schema::UNWIND_CONTINUE, NONE],
        UnwindAction::Unreachable => [schema::UNWIND_UNREACHABLE, NONE],
        UnwindAction::Terminate(UnwindTerminateReason::Abi) => [schema::UNWIND_TERMINATE_ABI, NONE],
        UnwindAction::Terminate(_) => [schema::UNWIND_TERMINATE_CLEANUP, NONE],
        UnwindAction::Cleanup(block) => [schema::UNWIND_CLEANUP, block.as_u32()],
    }
}

fn cast_code(kind: CastKind) -> u32 {
    let coercion = |coercion: PointerCoercion| match coercion {
        PointerCoercion::ReifyFnPointer(safety) => 2 + safety.is_unsafe() as u32,
        PointerCoercion::UnsafeFnPointer => 4,
        PointerCoercion::ClosureFnPointer(safety) => 5 + safety.is_unsafe() as u32,
        PointerCoercion::MutToConstPointer => 7,
        PointerCoercion::ArrayToPointer => 8,
        PointerCoercion::Unsize => 9,
    };
    match kind {
        CastKind::PointerExposeProvenance => 0,
        CastKind::PointerWithExposedProvenance => 1,
        CastKind::PointerCoercion(inner, source) => {
            coercion(inner)
                | if source == rustc_middle::mir::CoercionSource::Implicit {
                    schema::CAST_IMPLICIT
                } else {
                    0
                }
        }
        CastKind::IntToInt => 10,
        CastKind::FloatToInt => 11,
        CastKind::FloatToFloat => 12,
        CastKind::IntToFloat => 13,
        CastKind::PtrToPtr => 14,
        CastKind::FnPtrToPtr => 15,
        CastKind::Transmute => 16,
        CastKind::BoxDerefTransmute => 17,
        CastKind::Subtype => schema::CAST_SUBTYPE,
    }
}

fn bin_code(op: BinOp) -> u32 {
    let name = format!("{op:?}");
    schema::BIN_NAMES
        .iter()
        .position(|candidate| *candidate == name)
        .expect("a known binary op") as u32
}

fn un_code(op: UnOp) -> u32 {
    match op {
        UnOp::Not => 0,
        UnOp::Neg => 1,
        UnOp::PtrMetadata => 2,
    }
}

impl<'tcx> Cx<'tcx> {
    pub fn bodies(&mut self, defs: &[DefId]) {
        let tcx = self.tcx;
        if crate::env_flag("NANORUST_EXPORT_TIMING") {
            let start = std::time::Instant::now();
            let wanted: Vec<DefId> = defs.iter().copied().filter(|&def| wants_mir(tcx, def)).collect();
            let filtered = start.elapsed();
            for &def in &wanted {
                let _ = tcx.optimized_mir(def);
                let _ = tcx.promoted_mir(def);
            }
            eprintln!(
                "nanorust-export: timing mir queries filter={:.1}ms optimized_mir={:.1}ms bodies={}",
                filtered.as_secs_f64() * 1000.0,
                (start.elapsed() - filtered).as_secs_f64() * 1000.0,
                wanted.len()
            );
        }
        for &def in defs {
            if !wants_mir(tcx, def) {
                continue;
            }
            let id = self.def(def);
            self.flag(id, schema::DEF_MIR);
            let body = tcx.optimized_mir(def);
            self.body(id, body, schema::MIR_NOT_PROMOTED);
            for (index, promoted) in tcx.promoted_mir(def).iter_enumerated() {
                self.body(id, promoted, index.as_u32() + 1);
            }
        }
    }

    fn body(&mut self, def: u32, body: &Body<'tcx>, promoted: u32) {
        let locals: Vec<(u32, u8)> = body
            .local_decls
            .iter()
            .map(|local| (self.ty(local.ty), if local.mutability.is_mut() { schema::LOCAL_MUT } else { 0 }))
            .collect();
        let mut code = Vec::new();
        let mut blocks = Vec::with_capacity(body.basic_blocks.len());
        let mut supported = true;
        for block in body.basic_blocks.iter() {
            blocks.push((code.len() as u32, if block.is_cleanup { schema::BLOCK_CLEANUP } else { 0 }));
            for statement in &block.statements {
                self.statement(&mut code, &statement.kind);
            }
            let terminator = block.terminator();
            supported &= self.terminator(&mut code, body, terminator);
        }
        let base = self.b.rows(S::MirCode);
        for word in code {
            self.b.push(S::MirCode, word as u128);
        }
        let flags = promoted | if supported { 0 } else { schema::MIR_UNSUPPORTED };
        self.b.push(S::MirDef, def as u128);
        self.b.push(S::MirFlags, flags as u128);
        self.b.push(S::MirArgCount, body.arg_count as u128);
        self.b.open(S::MirLocalStart);
        for (ty, local_flags) in locals {
            self.b.push(S::LocalTy, ty as u128);
            self.b.push(S::LocalFlags, local_flags as u128);
        }
        self.b.open(S::MirBlockStart);
        for (offset, block_flags) in blocks {
            self.b.push(S::BlockCode, (base + offset) as u128);
            self.b.push(S::BlockFlags, block_flags as u128);
        }
    }

    fn place(&mut self, code: &mut Vec<u32>, place: Place<'tcx>) {
        code.push(place.local.as_u32());
        code.push(place.projection.len() as u32);
        for element in place.projection.iter() {
            match element {
                ProjectionElem::Deref => code.push(schema::PROJ_DEREF),
                ProjectionElem::Field(field, ty) => {
                    let ty = self.ty(ty);
                    code.extend([schema::PROJ_FIELD, field.as_u32(), ty]);
                }
                ProjectionElem::Index(local) => code.extend([schema::PROJ_INDEX, local.as_u32()]),
                ProjectionElem::ConstantIndex {
                    offset,
                    min_length,
                    from_end,
                } => code.extend([schema::PROJ_CONSTANT_INDEX, narrow(offset), narrow(min_length), from_end as u32]),
                ProjectionElem::Subslice { from, to, from_end } => {
                    code.extend([schema::PROJ_SUBSLICE, narrow(from), narrow(to), from_end as u32])
                }
                ProjectionElem::Downcast(_, variant) => code.extend([schema::PROJ_DOWNCAST, variant.as_u32()]),
                ProjectionElem::OpaqueCast(ty) => {
                    let ty = self.ty(ty);
                    code.extend([schema::PROJ_OPAQUE_CAST, ty]);
                }
                ProjectionElem::UnwrapUnsafeBinder(ty) => {
                    let ty = self.ty(ty);
                    code.extend([schema::PROJ_UNWRAP_BINDER, ty]);
                }
                ProjectionElem::PhantomDeref => code.push(schema::PROJ_PHANTOM_DEREF),
            }
        }
    }

    fn operand(&mut self, code: &mut Vec<u32>, operand: &Operand<'tcx>) {
        match operand {
            Operand::Copy(place) => {
                code.push(schema::OPERAND_COPY);
                self.place(code, *place);
            }
            Operand::Move(place) => {
                let planted = nanorust_sim_core::armed(nanorust_sim_core::Canary::ExportMirMove);
                code.push(if planted { schema::OPERAND_COPY } else { schema::OPERAND_MOVE });
                self.place(code, *place);
            }
            Operand::Constant(constant) => {
                let id = self.mir_const(constant.const_);
                code.extend([schema::OPERAND_CONST, id]);
            }
            Operand::RuntimeChecks(checks) => {
                let which = match checks {
                    RuntimeChecks::UbChecks => 0,
                    RuntimeChecks::ContractChecks => 1,
                    RuntimeChecks::OverflowChecks => 2,
                };
                code.extend([schema::OPERAND_RUNTIME_CHECKS, which]);
            }
        }
    }

    fn statement(&mut self, code: &mut Vec<u32>, kind: &StatementKind<'tcx>) {
        match kind {
            StatementKind::Assign(assign) => {
                code.push(schema::ST_ASSIGN);
                self.place(code, assign.0);
                self.rvalue(code, &assign.1);
            }
            StatementKind::SetDiscriminant { place, variant_index } => {
                code.push(schema::ST_SET_DISCRIMINANT);
                self.place(code, **place);
                code.push(variant_index.as_u32());
            }
            StatementKind::StorageLive(local) => code.extend([schema::ST_STORAGE_LIVE, local.as_u32()]),
            StatementKind::StorageDead(local) => code.extend([schema::ST_STORAGE_DEAD, local.as_u32()]),
            StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
                NonDivergingIntrinsic::Assume(operand) => {
                    code.push(schema::ST_ASSUME);
                    self.operand(code, operand);
                }
                NonDivergingIntrinsic::CopyNonOverlapping(copy) => {
                    code.push(schema::ST_COPY_NONOVERLAPPING);
                    self.operand(code, &copy.src);
                    self.operand(code, &copy.dst);
                    self.operand(code, &copy.count);
                }
            },
            StatementKind::FakeRead(_)
            | StatementKind::PlaceMention(_)
            | StatementKind::AscribeUserType(..)
            | StatementKind::Coverage(_)
            | StatementKind::ConstEvalCounter
            | StatementKind::Nop
            | StatementKind::BackwardIncompatibleDropHint { .. } => {}
        }
    }

    fn rvalue(&mut self, code: &mut Vec<u32>, rvalue: &Rvalue<'tcx>) {
        match rvalue {
            Rvalue::Use(operand, retag) => {
                code.push(schema::RV_USE);
                self.operand(code, operand);
                code.push(matches!(retag, mir::WithRetag::Yes) as u32);
            }
            Rvalue::Repeat(operand, count) => {
                code.push(schema::RV_REPEAT);
                self.operand(code, operand);
                let count = self.konst(*count);
                code.push(count);
            }
            Rvalue::Ref(region, kind, place) => {
                let region = self.region(*region);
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
                code.extend([schema::RV_REF, region, kind]);
                self.place(code, *place);
            }
            Rvalue::ThreadLocalRef(def) => {
                let def = self.def(*def);
                code.extend([schema::RV_THREAD_LOCAL_REF, def]);
            }
            Rvalue::RawPtr(kind, place) => {
                let kind = match kind {
                    RawPtrKind::Mut => schema::RAW_MUT,
                    RawPtrKind::Const => schema::RAW_CONST,
                    RawPtrKind::FakeForPtrMetadata => schema::RAW_FAKE_FOR_PTR_METADATA,
                };
                code.extend([schema::RV_RAW_PTR, kind]);
                self.place(code, *place);
            }
            Rvalue::Cast(kind, operand, ty) => {
                let ty = self.ty(*ty);
                code.extend([schema::RV_CAST, cast_code(*kind), ty]);
                self.operand(code, operand);
            }
            Rvalue::BinaryOp(op, operands) => {
                code.extend([schema::RV_BINARY, bin_code(*op)]);
                self.operand(code, &operands.0);
                self.operand(code, &operands.1);
            }
            Rvalue::UnaryOp(op, operand) => {
                code.extend([schema::RV_UNARY, un_code(*op)]);
                self.operand(code, operand);
            }
            Rvalue::Discriminant(place) => {
                code.push(schema::RV_DISCRIMINANT);
                self.place(code, *place);
            }
            Rvalue::Aggregate(kind, operands) => {
                let (kind, a, b, list, field) = match &**kind {
                    AggregateKind::Array(ty) => (schema::AGG_ARRAY, self.ty(*ty), 0, 0, NONE),
                    AggregateKind::Tuple => (schema::AGG_TUPLE, 0, 0, 0, NONE),
                    AggregateKind::Adt(def, variant, args, _, field) => (
                        schema::AGG_ADT,
                        self.def(*def),
                        variant.as_u32(),
                        self.args(*args),
                        field.map(|field| field.as_u32()).unwrap_or(NONE),
                    ),
                    AggregateKind::Closure(def, args) => (schema::AGG_CLOSURE, self.def(*def), 0, self.args(*args), NONE),
                    AggregateKind::Coroutine(def, args) => (schema::AGG_COROUTINE, self.def(*def), 0, self.args(*args), NONE),
                    AggregateKind::CoroutineClosure(def, args) => {
                        (schema::AGG_COROUTINE_CLOSURE, self.def(*def), 0, self.args(*args), NONE)
                    }
                    AggregateKind::RawPtr(ty, mutability) => (schema::AGG_RAW_PTR, self.ty(*ty), mutability.is_mut() as u32, 0, NONE),
                };
                code.extend([schema::RV_AGGREGATE, kind, a, b, list, field, operands.len() as u32]);
                for operand in operands.iter() {
                    self.operand(code, operand);
                }
            }
            Rvalue::CopyForDeref(place) => {
                code.push(schema::RV_COPY_FOR_DEREF);
                self.place(code, *place);
            }
            Rvalue::WrapUnsafeBinder(operand, ty) => {
                let ty = self.ty(*ty);
                code.extend([schema::RV_WRAP_BINDER, ty]);
                self.operand(code, operand);
            }
            Rvalue::Reborrow(ty, mutability, place) => {
                let ty = self.ty(*ty);
                code.extend([schema::RV_REBORROW, ty, mutability.is_mut() as u32]);
                self.place(code, *place);
            }
        }
    }

    fn location(&mut self, body: &Body<'tcx>, source_info: mir::SourceInfo) -> u32 {
        let tcx = self.tcx;
        match body.caller_location_span(source_info, Some(None), tcx, Some) {
            None => schema::LOCATION_INCOMING,
            Some(span) => {
                let value = tcx.span_as_caller_location(span);
                self.mir_const(mir::Const::Val(value, tcx.caller_location_ty()))
            }
        }
    }

    fn terminator(&mut self, code: &mut Vec<u32>, body: &Body<'tcx>, terminator: &mir::Terminator<'tcx>) -> bool {
        match &terminator.kind {
            TerminatorKind::Goto { target, .. } => code.extend([schema::TM_GOTO, target.as_u32()]),
            TerminatorKind::SwitchInt { discr, targets } => {
                code.push(schema::TM_SWITCH);
                self.operand(code, discr);
                code.push(targets.iter().count() as u32);
                for (value, target) in targets.iter() {
                    code.extend([
                        value as u32,
                        (value >> 32) as u32,
                        (value >> 64) as u32,
                        (value >> 96) as u32,
                        target.as_u32(),
                    ]);
                }
                code.push(targets.otherwise().as_u32());
            }
            TerminatorKind::UnwindResume => code.push(schema::TM_RESUME),
            TerminatorKind::UnwindTerminate(reason) => {
                code.extend([schema::TM_TERMINATE, matches!(reason, UnwindTerminateReason::Abi) as u32])
            }
            TerminatorKind::Return => code.push(schema::TM_RETURN),
            TerminatorKind::Unreachable => code.push(schema::TM_UNREACHABLE),
            TerminatorKind::Drop {
                place,
                target,
                unwind: action,
                replace,
                drop,
            } => {
                let location = self.location(body, terminator.source_info);
                code.push(schema::TM_DROP);
                self.place(code, *place);
                code.push(target.as_u32());
                code.extend(unwind(*action));
                code.extend([*replace as u32, drop.map(|block| block.as_u32()).unwrap_or(NONE), location]);
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                unwind: action,
                ..
            } => {
                let location = self.location(body, terminator.source_info);
                code.push(schema::TM_CALL);
                self.operand(code, func);
                code.push(args.len() as u32);
                for arg in args.iter() {
                    self.operand(code, &arg.node);
                }
                self.place(code, *destination);
                code.push(target.map(|block| block.as_u32()).unwrap_or(NONE));
                code.extend(unwind(*action));
                code.push(location);
            }
            TerminatorKind::TailCall { func, args, .. } => {
                let location = self.location(body, terminator.source_info);
                code.push(schema::TM_TAIL_CALL);
                self.operand(code, func);
                code.push(args.len() as u32);
                for arg in args.iter() {
                    self.operand(code, &arg.node);
                }
                code.push(location);
            }
            TerminatorKind::Assert {
                cond,
                expected,
                msg,
                target,
                unwind: action,
            } => {
                let location = self.location(body, terminator.source_info);
                code.push(schema::TM_ASSERT);
                self.operand(code, cond);
                code.push(*expected as u32);
                match &**msg {
                    AssertKind::BoundsCheck { len, index } => {
                        code.push(schema::ASSERT_BOUNDS_CHECK);
                        self.operand(code, len);
                        self.operand(code, index);
                    }
                    AssertKind::Overflow(op, left, right) => {
                        code.extend([schema::ASSERT_OVERFLOW, bin_code(*op)]);
                        self.operand(code, left);
                        self.operand(code, right);
                    }
                    AssertKind::OverflowNeg(operand) => {
                        code.push(schema::ASSERT_OVERFLOW_NEG);
                        self.operand(code, operand);
                    }
                    AssertKind::DivisionByZero(operand) => {
                        code.push(schema::ASSERT_DIVISION_BY_ZERO);
                        self.operand(code, operand);
                    }
                    AssertKind::RemainderByZero(operand) => {
                        code.push(schema::ASSERT_REMAINDER_BY_ZERO);
                        self.operand(code, operand);
                    }
                    AssertKind::ResumedAfterReturn(_) => code.push(schema::ASSERT_RESUMED_AFTER_RETURN),
                    AssertKind::ResumedAfterPanic(_) => code.push(schema::ASSERT_RESUMED_AFTER_PANIC),
                    AssertKind::ResumedAfterDrop(_) => code.push(schema::ASSERT_RESUMED_AFTER_DROP),
                    AssertKind::MisalignedPointerDereference { required, found } => {
                        code.push(schema::ASSERT_MISALIGNED);
                        self.operand(code, required);
                        self.operand(code, found);
                    }
                    AssertKind::NullPointerDereference => code.push(schema::ASSERT_NULL_DEREF),
                    AssertKind::NullReferenceConstructed => code.push(schema::ASSERT_NULL_REFERENCE),
                    AssertKind::InvalidEnumConstruction(operand) => {
                        code.push(schema::ASSERT_INVALID_ENUM);
                        self.operand(code, operand);
                    }
                }
                code.push(target.as_u32());
                code.extend(unwind(*action));
                code.push(location);
            }
            TerminatorKind::FalseEdge { real_target, .. } | TerminatorKind::FalseUnwind { real_target, .. } => {
                code.extend([schema::TM_GOTO, real_target.as_u32()])
            }
            TerminatorKind::Yield { .. } | TerminatorKind::CoroutineDrop | TerminatorKind::InlineAsm { .. } => {
                code.push(schema::TM_UNSUPPORTED);
                return false;
            }
        }
        true
    }

    pub fn mir_const(&mut self, constant: mir::Const<'tcx>) -> u32 {
        let (kind, ty, a, b, value) = match constant {
            mir::Const::Ty(ty, konst) => (schema::MC_TY, self.ty(ty), self.konst(konst), 0, 0),
            mir::Const::Unevaluated(unevaluated, ty) => (
                schema::MC_UNEVALUATED,
                self.ty(ty),
                self.def(unevaluated.def),
                self.args(unevaluated.args),
                unevaluated.promoted.map(|promoted| promoted.as_u32() as u128 + 1).unwrap_or(0),
            ),
            mir::Const::Val(value, ty) => {
                let ty = self.ty(ty);
                match value {
                    ConstValue::Scalar(Scalar::Int(int)) => (schema::MC_INT, ty, int.size().bytes() as u32, 0, int.to_bits_unchecked()),
                    ConstValue::Scalar(Scalar::Ptr(pointer, size)) => {
                        let (provenance, offset) = pointer.into_raw_parts();
                        let alloc = self.global_alloc(provenance.alloc_id());
                        (schema::MC_PTR, ty, alloc, size.get() as u32, offset.bytes() as u128)
                    }
                    ConstValue::ZeroSized => (schema::MC_ZERO_SIZED, ty, 0, 0, 0),
                    ConstValue::Slice { alloc_id, meta } => (schema::MC_SLICE, ty, self.global_alloc(alloc_id), 0, meta as u128),
                    ConstValue::Indirect { alloc_id, offset } => {
                        (schema::MC_INDIRECT, ty, self.global_alloc(alloc_id), 0, offset.bytes() as u128)
                    }
                }
            }
        };
        let key = (kind, ty, a, b, value);
        if let Some(&id) = self.mir_consts.get(&key) {
            return id;
        }
        let id = self.b.rows(S::McKind);
        self.b.push(S::McKind, kind as u128);
        self.b.push(S::McTy, ty as u128);
        self.b.push(S::McA, a as u128);
        self.b.push(S::McB, b as u128);
        self.b.push(S::McValue, value);
        self.mir_consts.insert(key, id);
        id
    }

    fn global_alloc(&mut self, alloc_id: AllocId) -> u32 {
        if let Some(&id) = self.allocs.get(&alloc_id) {
            return id;
        }
        let tcx = self.tcx;
        let (kind, a, b) = match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Function { instance } => {
                let (code, extra_ty, extra) = instance_code(instance);
                let def = self.def(instance.def_id());
                let mut items: Vec<u32> = instance.args.iter().map(|arg| self.arg(arg)).collect();
                if let Some(ty) = extra_ty {
                    items.push(tagged(TAG_TY, self.ty(ty)));
                }
                let list = self.b.list(&items);
                self.b.push(S::GaC, extra as u128);
                (schema::GA_FUNCTION | ((code as u8) << 3), def, list)
            }
            GlobalAlloc::VTable(ty, preds) => {
                self.b.push(S::GaC, 0);
                let ty = self.ty(ty);
                let items: Vec<u32> = preds.iter().map(|pred| tagged(schema::TAG_PRED, self.existential(pred))).collect();
                let list = self.b.list(&items);
                (schema::GA_VTABLE, ty, list)
            }
            GlobalAlloc::Static(def) => (schema::GA_STATIC, self.def(def), 0),
            GlobalAlloc::Memory(allocation) => (schema::GA_MEMORY, self.memory(allocation), 0),
            GlobalAlloc::TypeId { ty } => (schema::GA_TYPE_ID, self.ty(ty), 0),
        };
        if !matches!(kind & 7, schema::GA_FUNCTION | schema::GA_VTABLE) {
            self.b.push(S::GaC, 0);
        }
        let id = self.b.rows(S::GaKind);
        self.b.push(S::GaKind, kind as u128);
        self.b.push(S::GaA, a as u128);
        self.b.push(S::GaB, b as u128);
        self.allocs.insert(alloc_id, id);
        id
    }

    fn memory(&mut self, allocation: mir::interpret::ConstAllocation<'tcx>) -> u32 {
        let inner = allocation.inner();
        let bytes = inner.inspect_with_uninit_and_ptr_outside_interpreter(0..inner.len()).to_vec();
        let provenance: Vec<(u64, AllocId)> = inner
            .provenance()
            .ptrs()
            .iter()
            .map(|(offset, provenance)| (offset.bytes(), provenance.alloc_id()))
            .collect();
        let refs: Vec<(u64, u32)> = provenance
            .into_iter()
            .map(|(offset, alloc)| (offset, self.global_alloc(alloc)))
            .collect();
        let id = self.b.rows(S::AllocAlign);
        self.b.push(S::AllocAlign, inner.align.bytes().trailing_zeros() as u128);
        self.b.push(
            S::AllocFlags,
            if inner.mutability.is_mut() { schema::ALLOC_MUTABLE } else { 0 } as u128,
        );
        self.b.open(S::AllocByteStart);
        self.b.push_bytes(S::AllocBytes, &bytes);
        self.b.open(S::AllocProvStart);
        for (offset, alloc) in refs {
            self.b.push(S::ProvOffset, offset as u128);
            self.b.push(S::ProvRef, alloc as u128);
        }
        id
    }
}

fn narrow(value: u64) -> u32 {
    assert!(value < NONE as u64, "MIR offset {value} past u32");
    value as u32
}
