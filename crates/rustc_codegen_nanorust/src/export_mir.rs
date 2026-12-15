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
    match op {
        BinOp::Add => 0,
        BinOp::AddUnchecked => 1,
        BinOp::AddWithOverflow => 2,
        BinOp::Sub => 3,
        BinOp::SubUnchecked => 4,
        BinOp::SubWithOverflow => 5,
        BinOp::Mul => 6,
        BinOp::MulUnchecked => 7,
        BinOp::MulWithOverflow => 8,
        BinOp::Div => 9,
        BinOp::Rem => 10,
        BinOp::BitXor => 11,
        BinOp::BitAnd => 12,
        BinOp::BitOr => 13,
        BinOp::Shl => 14,
        BinOp::ShlUnchecked => 15,
        BinOp::Shr => 16,
        BinOp::ShrUnchecked => 17,
        BinOp::Eq => 18,
        BinOp::Lt => 19,
        BinOp::Le => 20,
        BinOp::Ne => 21,
        BinOp::Ge => 22,
        BinOp::Gt => 23,
        BinOp::Cmp => 24,
        BinOp::Offset => 25,
    }
}

fn un_code(op: UnOp) -> u32 {
    match op {
        UnOp::Not => 0,
        UnOp::Neg => 1,
        UnOp::PtrMetadata => 2,
    }
}

struct PrevCopier<'a> {
    prev: &'a nanorust_export::Record<'a>,
    strs: Vec<u32>,
    defs: Vec<u32>,
    lists: Vec<u32>,
    regions: Vec<u32>,
    tys: Vec<u32>,
    consts: Vec<u32>,
    preds: Vec<u32>,
    mcs: Vec<u32>,
    gas: Vec<u32>,
    mems: Vec<u32>,
}

impl<'a> PrevCopier<'a> {
    fn new(prev: &'a nanorust_export::Record<'a>) -> PrevCopier<'a> {
        PrevCopier {
            prev,
            strs: vec![NONE; prev.rows(S::StrEnd)],
            defs: vec![NONE; prev.defs()],
            lists: vec![NONE; prev.rows(S::ListStart)],
            regions: vec![NONE; prev.rows(S::RegKind)],
            tys: vec![NONE; prev.rows(S::TyKind)],
            consts: vec![NONE; prev.rows(S::ConstKind)],
            preds: vec![NONE; prev.rows(S::PredKind)],
            mcs: vec![NONE; prev.rows(S::McKind)],
            gas: vec![NONE; prev.rows(S::GaKind)],
            mems: vec![NONE; prev.rows(S::AllocAlign)],
        }
    }

    fn copy_str(&mut self, cx: &mut Cx<'_>, id: u32) -> u32 {
        if let Some(&mapped) = self.strs.get(id as usize)
            && mapped != NONE
        {
            return mapped;
        }
        let mapped = cx.b.str(self.prev.str(id));
        if let Some(slot) = self.strs.get_mut(id as usize) {
            *slot = mapped;
        }
        mapped
    }

    fn copy_def(&mut self, cx: &mut Cx<'_>, id: u32) -> u32 {
        if let Some(&mapped) = self.defs.get(id as usize)
            && mapped != NONE
        {
            return mapped;
        }
        let hash = self.prev.def_hash(id);
        if let Some(existing) = cx.b.def_of(hash) {
            if let Some(slot) = self.defs.get_mut(id as usize) {
                *slot = existing;
            }
            return existing;
        }
        let krate_str = self.prev.u32(S::DefKrate, id as usize);
        let krate = self.copy_str(cx, krate_str);
        let path = self.prev.def_segment(id);
        let name = self.prev.def_name(id);
        let kind = schema::DefKind::from_u8(self.prev.def_kind(id)).expect("valid def kind");
        let flags = self.prev.def_flags(id) & schema::DEF_FOREIGN;
        let mapped = cx.b.def_with_krate(hash, path, name, kind, krate, flags);
        if let Some(slot) = self.defs.get_mut(id as usize) {
            *slot = mapped;
        }
        let parent = self.prev.def_parent(id);
        if parent != NONE {
            let parent_mapped = self.copy_def(cx, parent);
            cx.b.set(S::DefParent, mapped, parent_mapped as u128);
        }
        mapped
    }

    fn copy_tagged(&mut self, cx: &mut Cx<'_>, item: u32) -> u32 {
        let (tag, id) = schema::untag(item);
        let mapped = match tag {
            schema::TAG_TY => self.copy_ty(cx, id),
            schema::TAG_REGION => self.copy_region(cx, id),
            schema::TAG_CONST => self.copy_const(cx, id),
            schema::TAG_PRED => self.copy_pred(cx, id),
            _ => id,
        };
        tagged(tag, mapped)
    }

    fn copy_list(&mut self, cx: &mut Cx<'_>, id: u32) -> u32 {
        if let Some(&mapped) = self.lists.get(id as usize)
            && mapped != NONE
        {
            return mapped;
        }
        let mut buf = [0u32; 8];
        let mut count = 0usize;
        let mut overflow: Vec<u32> = Vec::new();
        for item in self.prev.list(id) {
            let copied = self.copy_tagged(cx, item);
            if overflow.is_empty() && count < 8 {
                buf[count] = copied;
                count += 1;
            } else {
                if overflow.is_empty() {
                    overflow.reserve(16);
                    overflow.extend_from_slice(&buf[..count]);
                }
                overflow.push(copied);
            }
        }
        let mapped = if !overflow.is_empty() {
            cx.b.list(&overflow)
        } else if count == 0 {
            0
        } else {
            cx.b.list(&buf[..count])
        };
        if let Some(slot) = self.lists.get_mut(id as usize) {
            *slot = mapped;
        }
        mapped
    }

    fn copy_region(&mut self, cx: &mut Cx<'_>, id: u32) -> u32 {
        if let Some(&mapped) = self.regions.get(id as usize)
            && mapped != NONE
        {
            return mapped;
        }
        let row = id as usize;
        let kind = schema::Region::from_u8(self.prev.u8(S::RegKind, row)).expect("valid region kind");
        let a = self.prev.u32(S::RegA, row);
        let b = self.prev.u32(S::RegB, row);
        let b = if kind == schema::Region::EarlyParam {
            self.copy_str(cx, b)
        } else {
            b
        };
        let mapped = cx.b.region(kind, a, b);
        if let Some(slot) = self.regions.get_mut(id as usize) {
            *slot = mapped;
        }
        mapped
    }

    fn copy_const(&mut self, cx: &mut Cx<'_>, id: u32) -> u32 {
        if let Some(&mapped) = self.consts.get(id as usize)
            && mapped != NONE
        {
            return mapped;
        }
        let row = id as usize;
        let kind = schema::Const::from_u8(self.prev.u8(S::ConstKind, row)).expect("valid const kind");
        let a = self.prev.u32(S::ConstA, row);
        let b = self.prev.u32(S::ConstB, row);
        let list = self.prev.u32(S::ConstList, row);
        let value = self.prev.u128(S::ConstValue, row);
        let mapped = match kind {
            schema::Const::Param => {
                let name = self.copy_str(cx, b);
                cx.b.konst(kind, a, name, 0, 0)
            }
            schema::Const::Leaf => {
                let ty = self.copy_ty(cx, a);
                cx.b.konst(kind, ty, b, 0, value)
            }
            schema::Const::Branch => {
                let ty = self.copy_ty(cx, a);
                let list = self.copy_list(cx, list);
                cx.b.konst(kind, ty, 0, list, 0)
            }
            schema::Const::Unevaluated => {
                let def = self.copy_def(cx, a);
                let list = self.copy_list(cx, list);
                cx.b.konst(kind, def, 0, list, 0)
            }
            _ => cx.b.konst(kind, a, b, 0, 0),
        };
        if let Some(slot) = self.consts.get_mut(id as usize) {
            *slot = mapped;
        }
        mapped
    }

    fn copy_pred(&mut self, cx: &mut Cx<'_>, id: u32) -> u32 {
        if let Some(&mapped) = self.preds.get(id as usize)
            && mapped != NONE
        {
            return mapped;
        }
        let row = id as usize;
        let kind = schema::Pred::from_u8(self.prev.u8(S::PredKind, row)).expect("valid pred kind");
        let def = self.prev.u32(S::PredDef, row);
        let list = self.prev.u32(S::PredList, row);
        let term = self.prev.u32(S::PredTerm, row);
        let bound = self.prev.u32(S::PredBound, row);
        let mapped = match kind {
            schema::Pred::ExTrait => {
                let def = self.copy_def(cx, def);
                let list = self.copy_list(cx, list);
                cx.b.pred(kind, def, list, 0, bound)
            }
            schema::Pred::ExProjection => {
                let def = self.copy_def(cx, def);
                let list = self.copy_list(cx, list);
                let term = self.copy_tagged(cx, term);
                cx.b.pred(kind, def, list, term, bound)
            }
            schema::Pred::ExAuto => {
                let def = self.copy_def(cx, def);
                cx.b.pred(kind, def, 0, 0, bound)
            }
            schema::Pred::Trait => {
                let def = self.copy_def(cx, def);
                let list = self.copy_list(cx, list);
                cx.b.pred(kind, def, list, term, bound)
            }
            schema::Pred::Projection => {
                let def = self.copy_def(cx, def);
                let list = self.copy_list(cx, list);
                let term = self.copy_tagged(cx, term);
                cx.b.pred(kind, def, list, term, bound)
            }
            schema::Pred::TypeOutlives => {
                let ty = self.copy_ty(cx, def);
                let region = self.copy_region(cx, term);
                cx.b.pred(kind, ty, 0, region, bound)
            }
            schema::Pred::RegionOutlives => {
                let a = self.copy_region(cx, def);
                let b = self.copy_region(cx, term);
                cx.b.pred(kind, a, 0, b, bound)
            }
            schema::Pred::ConstArgHasType => {
                let c = self.copy_const(cx, def);
                let ty = self.copy_ty(cx, term);
                cx.b.pred(kind, c, 0, ty, bound)
            }
            _ => cx.b.pred(kind, def, list, term, bound),
        };
        if let Some(slot) = self.preds.get_mut(id as usize) {
            *slot = mapped;
        }
        mapped
    }

    fn copy_ty(&mut self, cx: &mut Cx<'_>, id: u32) -> u32 {
        if let Some(&mapped) = self.tys.get(id as usize)
            && mapped != NONE
        {
            return mapped;
        }
        use schema::Ty as K;
        let kind = self.prev.ty_kind(id);
        let [a, b, c] = self.prev.ty_ops(id);
        let list = self.prev.ty_list(id);
        let mapped = match kind {
            K::Bool
            | K::Char
            | K::Int
            | K::Uint
            | K::Float
            | K::Str
            | K::Never
            | K::UnsafeBinder
            | K::Placeholder
            | K::Error
            | K::Bound => cx.b.ty(kind, a, b, c, 0),
            K::Adt | K::FnDef | K::Closure | K::CoroutineClosure | K::Coroutine | K::CoroutineWitness => {
                let def = self.copy_def(cx, a);
                let list = self.copy_list(cx, list);
                cx.b.ty(kind, def, 0, 0, list)
            }
            K::Foreign => {
                let def = self.copy_def(cx, a);
                cx.b.ty(kind, def, 0, 0, 0)
            }
            K::Array => {
                let elem = self.copy_ty(cx, a);
                let len = self.copy_const(cx, b);
                cx.b.ty(kind, elem, len, 0, 0)
            }
            K::Pat | K::Slice => {
                let inner = self.copy_ty(cx, a);
                cx.b.ty(kind, inner, 0, 0, 0)
            }
            K::RawPtr => {
                let pointee = self.copy_ty(cx, a);
                cx.b.ty(kind, pointee, b, 0, 0)
            }
            K::Ref => {
                let pointee = self.copy_ty(cx, a);
                let region = self.copy_region(cx, c);
                cx.b.ty(kind, pointee, b, region, 0)
            }
            K::FnPtr => {
                let abi = self.copy_str(cx, c);
                let list = self.copy_list(cx, list);
                cx.b.ty(kind, a, b, abi, list)
            }
            K::Dynamic => {
                let list = self.copy_list(cx, list);
                let region = self.copy_region(cx, a);
                cx.b.ty(kind, region, 0, 0, list)
            }
            K::Tuple => {
                let list = self.copy_list(cx, list);
                cx.b.ty(kind, 0, 0, 0, list)
            }
            K::Alias => {
                let def = self.copy_def(cx, b);
                let list = self.copy_list(cx, list);
                cx.b.ty(kind, a, def, 0, list)
            }
            K::Param => {
                let name = self.copy_str(cx, b);
                cx.b.ty(kind, a, name, 0, 0)
            }
        };
        if let Some(slot) = self.tys.get_mut(id as usize) {
            *slot = mapped;
        }
        mapped
    }

    fn copy_mem(&mut self, cx: &mut Cx<'_>, id: u32) -> u32 {
        if let Some(&mapped) = self.mems.get(id as usize)
            && mapped != NONE
        {
            return mapped;
        }
        let row = id as usize;
        let align = self.prev.u8(S::AllocAlign, row);
        let flags = self.prev.u8(S::AllocFlags, row);
        let byte_range = self.prev.csr(S::AllocByteStart, row);
        let bytes = self.prev.section_bytes(S::AllocBytes)[byte_range].to_vec();
        let prov_range = self.prev.csr(S::AllocProvStart, row);
        let mut refs = Vec::with_capacity(prov_range.len());
        for at in prov_range {
            let offset = self.prev.u64(S::ProvOffset, at);
            let alloc = self.copy_ga(cx, self.prev.u32(S::ProvRef, at));
            refs.push((offset, alloc));
        }
        let key = (align, flags, bytes.into_boxed_slice(), refs.into_boxed_slice());
        let mapped = if let Some(&existing) = cx.mem_dedup.get(&key) {
            existing
        } else {
            let new_id = cx.b.rows(S::AllocAlign);
            cx.b.push_u8(S::AllocAlign, align);
            cx.b.push_u8(S::AllocFlags, flags);
            cx.b.open(S::AllocByteStart);
            cx.b.push_bytes(S::AllocBytes, &key.2);
            cx.b.open(S::AllocProvStart);
            for &(offset, alloc) in key.3.iter() {
                cx.b.push(S::ProvOffset, offset as u128);
                cx.b.push_u32(S::ProvRef, alloc);
            }
            cx.mem_dedup.insert(key, new_id);
            new_id
        };
        if let Some(slot) = self.mems.get_mut(id as usize) {
            *slot = mapped;
        }
        mapped
    }

    fn copy_ga(&mut self, cx: &mut Cx<'_>, id: u32) -> u32 {
        if let Some(&mapped) = self.gas.get(id as usize)
            && mapped != NONE
        {
            return mapped;
        }
        let row = id as usize;
        let kind = self.prev.u8(S::GaKind, row);
        let a = self.prev.u32(S::GaA, row);
        let b = self.prev.u32(S::GaB, row);
        let c = self.prev.u32(S::GaC, row);
        let (a, b) = match kind & 0x7 {
            schema::GA_FUNCTION => (self.copy_def(cx, a), self.copy_list(cx, b)),
            schema::GA_VTABLE => (self.copy_ty(cx, a), self.copy_list(cx, b)),
            schema::GA_STATIC => (self.copy_def(cx, a), 0),
            schema::GA_MEMORY => (self.copy_mem(cx, a), 0),
            schema::GA_TYPE_ID => (self.copy_ty(cx, a), 0),
            _ => (a, b),
        };
        let key = (kind, a, b, c);
        let mapped = if let Some(&existing) = cx.ga_dedup.get(&key) {
            existing
        } else {
            let new_id = cx.b.rows(S::GaKind);
            cx.b.push_u8(S::GaKind, kind);
            cx.b.push_u32(S::GaA, a);
            cx.b.push_u32(S::GaB, b);
            cx.b.push_u32(S::GaC, c);
            cx.ga_dedup.insert(key, new_id);
            new_id
        };
        if let Some(slot) = self.gas.get_mut(id as usize) {
            *slot = mapped;
        }
        mapped
    }

    fn copy_mc(&mut self, cx: &mut Cx<'_>, id: u32) -> u32 {
        if let Some(&mapped) = self.mcs.get(id as usize)
            && mapped != NONE
        {
            return mapped;
        }
        let row = id as usize;
        let kind = self.prev.u8(S::McKind, row);
        let ty = self.copy_ty(cx, self.prev.u32(S::McTy, row));
        let a = self.prev.u32(S::McA, row);
        let b = self.prev.u32(S::McB, row);
        let value = self.prev.u128(S::McValue, row);
        let (a, b) = match kind {
            schema::MC_TY => (self.copy_const(cx, a), 0),
            schema::MC_UNEVALUATED => (self.copy_def(cx, a), self.copy_list(cx, b)),
            schema::MC_PTR | schema::MC_SLICE | schema::MC_INDIRECT => (self.copy_ga(cx, a), b),
            _ => (a, b),
        };
        let key = (kind, ty, a, b, value);
        let mapped = if let Some(&existing) = cx.mir_consts.get(&key) {
            existing
        } else {
            let new_id = cx.b.rows(S::McKind);
            cx.b.push(S::McKind, kind as u128);
            cx.b.push(S::McTy, ty as u128);
            cx.b.push(S::McA, a as u128);
            cx.b.push(S::McB, b as u128);
            cx.b.push(S::McValue, value);
            cx.mir_consts.insert(key, new_id);
            new_id
        };
        if let Some(slot) = self.mcs.get_mut(id as usize) {
            *slot = mapped;
        }
        mapped
    }

    fn copy_place(&mut self, cx: &mut Cx<'_>, src: &[u32], at: &mut usize, dst: &mut Vec<u32>) {
        let local = src[*at];
        let count = src[*at + 1];
        *at += 2;
        dst.extend([local, count]);
        for _ in 0..count {
            let tag = src[*at];
            *at += 1;
            match tag {
                schema::PROJ_DEREF | schema::PROJ_PHANTOM_DEREF => dst.push(tag),
                schema::PROJ_FIELD => {
                    let field = src[*at];
                    let ty = self.copy_ty(cx, src[*at + 1]);
                    *at += 2;
                    dst.extend([tag, field, ty]);
                }
                schema::PROJ_INDEX | schema::PROJ_DOWNCAST => {
                    let v = src[*at];
                    *at += 1;
                    dst.extend([tag, v]);
                }
                schema::PROJ_CONSTANT_INDEX | schema::PROJ_SUBSLICE => {
                    dst.extend([tag, src[*at], src[*at + 1], src[*at + 2]]);
                    *at += 3;
                }
                schema::PROJ_OPAQUE_CAST | schema::PROJ_UNWRAP_BINDER => {
                    let ty = self.copy_ty(cx, src[*at]);
                    *at += 1;
                    dst.extend([tag, ty]);
                }
                _ => unreachable!("unknown MIR projection tag {tag}"),
            }
        }
    }

    fn copy_operand(&mut self, cx: &mut Cx<'_>, src: &[u32], at: &mut usize, dst: &mut Vec<u32>) {
        let tag = src[*at];
        *at += 1;
        match tag {
            schema::OPERAND_COPY | schema::OPERAND_MOVE => {
                dst.push(tag);
                self.copy_place(cx, src, at, dst);
            }
            schema::OPERAND_CONST => {
                let id = self.copy_mc(cx, src[*at]);
                *at += 1;
                dst.extend([tag, id]);
            }
            schema::OPERAND_RUNTIME_CHECKS => {
                let which = src[*at];
                *at += 1;
                dst.extend([tag, which]);
            }
            _ => unreachable!("unknown MIR operand tag {tag}"),
        }
    }

    fn copy_rvalue(&mut self, cx: &mut Cx<'_>, src: &[u32], at: &mut usize, dst: &mut Vec<u32>) {
        let tag = src[*at];
        *at += 1;
        match tag {
            schema::RV_USE => {
                dst.push(tag);
                self.copy_operand(cx, src, at, dst);
                dst.push(src[*at]);
                *at += 1;
            }
            schema::RV_REPEAT => {
                dst.push(tag);
                self.copy_operand(cx, src, at, dst);
                let count = self.copy_const(cx, src[*at]);
                *at += 1;
                dst.push(count);
            }
            schema::RV_REF => {
                let region = self.copy_region(cx, src[*at]);
                let kind = src[*at + 1];
                *at += 2;
                dst.extend([tag, region, kind]);
                self.copy_place(cx, src, at, dst);
            }
            schema::RV_THREAD_LOCAL_REF => {
                let def = self.copy_def(cx, src[*at]);
                *at += 1;
                dst.extend([tag, def]);
            }
            schema::RV_RAW_PTR => {
                let kind = src[*at];
                *at += 1;
                dst.extend([tag, kind]);
                self.copy_place(cx, src, at, dst);
            }
            schema::RV_CAST => {
                let kind = src[*at];
                let ty = self.copy_ty(cx, src[*at + 1]);
                *at += 2;
                dst.extend([tag, kind, ty]);
                self.copy_operand(cx, src, at, dst);
            }
            schema::RV_BINARY => {
                let op = src[*at];
                *at += 1;
                dst.extend([tag, op]);
                self.copy_operand(cx, src, at, dst);
                self.copy_operand(cx, src, at, dst);
            }
            schema::RV_UNARY => {
                let op = src[*at];
                *at += 1;
                dst.extend([tag, op]);
                self.copy_operand(cx, src, at, dst);
            }
            schema::RV_DISCRIMINANT | schema::RV_COPY_FOR_DEREF => {
                dst.push(tag);
                self.copy_place(cx, src, at, dst);
            }
            schema::RV_AGGREGATE => {
                let kind = src[*at];
                let a = src[*at + 1];
                let b = src[*at + 2];
                let list = src[*at + 3];
                let field = src[*at + 4];
                let count = src[*at + 5];
                *at += 6;
                let (a, list) = match kind {
                    schema::AGG_ARRAY | schema::AGG_RAW_PTR => (self.copy_ty(cx, a), 0),
                    schema::AGG_TUPLE => (0, 0),
                    schema::AGG_ADT | schema::AGG_CLOSURE | schema::AGG_COROUTINE | schema::AGG_COROUTINE_CLOSURE => {
                        (self.copy_def(cx, a), self.copy_list(cx, list))
                    }
                    _ => unreachable!("unknown MIR aggregate kind {kind}"),
                };
                dst.extend([tag, kind, a, b, list, field, count]);
                for _ in 0..count {
                    self.copy_operand(cx, src, at, dst);
                }
            }
            schema::RV_WRAP_BINDER => {
                let ty = self.copy_ty(cx, src[*at]);
                *at += 1;
                dst.extend([tag, ty]);
                self.copy_operand(cx, src, at, dst);
            }
            schema::RV_REBORROW => {
                let ty = self.copy_ty(cx, src[*at]);
                let mutability = src[*at + 1];
                *at += 2;
                dst.extend([tag, ty, mutability]);
                self.copy_place(cx, src, at, dst);
            }
            _ => unreachable!("unknown MIR rvalue tag {tag}"),
        }
    }

    fn copy_location(&mut self, cx: &mut Cx<'_>, loc: u32) -> u32 {
        if loc == schema::LOCATION_INCOMING {
            loc
        } else {
            self.copy_mc(cx, loc)
        }
    }

    fn copy_block(&mut self, cx: &mut Cx<'_>, src: &[u32], mut at: usize, end: usize, dst: &mut Vec<u32>) {
        while at < end {
            let tag = src[at];
            at += 1;
            match tag {
                schema::ST_ASSIGN => {
                    dst.push(tag);
                    self.copy_place(cx, src, &mut at, dst);
                    self.copy_rvalue(cx, src, &mut at, dst);
                }
                schema::ST_SET_DISCRIMINANT => {
                    dst.push(tag);
                    self.copy_place(cx, src, &mut at, dst);
                    dst.push(src[at]);
                    at += 1;
                }
                schema::ST_STORAGE_LIVE | schema::ST_STORAGE_DEAD => {
                    dst.extend([tag, src[at]]);
                    at += 1;
                }
                schema::ST_ASSUME => {
                    dst.push(tag);
                    self.copy_operand(cx, src, &mut at, dst);
                }
                schema::ST_COPY_NONOVERLAPPING => {
                    dst.push(tag);
                    self.copy_operand(cx, src, &mut at, dst);
                    self.copy_operand(cx, src, &mut at, dst);
                    self.copy_operand(cx, src, &mut at, dst);
                }
                schema::TM_GOTO | schema::TM_TERMINATE => {
                    dst.extend([tag, src[at]]);
                    at += 1;
                }
                schema::TM_SWITCH => {
                    dst.push(tag);
                    self.copy_operand(cx, src, &mut at, dst);
                    let count = src[at];
                    at += 1;
                    dst.push(count);
                    let words = count as usize * 5 + 1;
                    dst.extend_from_slice(&src[at..at + words]);
                    at += words;
                }
                schema::TM_RESUME | schema::TM_RETURN | schema::TM_UNREACHABLE | schema::TM_UNSUPPORTED => {
                    dst.push(tag);
                }
                schema::TM_DROP => {
                    let mut scan = at;
                    skip_place(src, &mut scan);
                    let loc = self.copy_location(cx, src[scan + 5]);
                    dst.push(tag);
                    self.copy_place(cx, src, &mut at, dst);
                    dst.extend([src[at], src[at + 1], src[at + 2], src[at + 3], src[at + 4], loc]);
                    at += 6;
                }
                schema::TM_CALL => {
                    let mut scan = at;
                    skip_operand(src, &mut scan);
                    let argc = src[scan];
                    scan += 1;
                    for _ in 0..argc {
                        skip_operand(src, &mut scan);
                    }
                    skip_place(src, &mut scan);
                    let loc = self.copy_location(cx, src[scan + 3]);
                    dst.push(tag);
                    self.copy_operand(cx, src, &mut at, dst);
                    let argc = src[at];
                    at += 1;
                    dst.push(argc);
                    for _ in 0..argc {
                        self.copy_operand(cx, src, &mut at, dst);
                    }
                    self.copy_place(cx, src, &mut at, dst);
                    dst.extend([src[at], src[at + 1], src[at + 2], loc]);
                    at += 4;
                }
                schema::TM_TAIL_CALL => {
                    let mut scan = at;
                    skip_operand(src, &mut scan);
                    let argc = src[scan];
                    scan += 1;
                    for _ in 0..argc {
                        skip_operand(src, &mut scan);
                    }
                    let loc = self.copy_location(cx, src[scan]);
                    dst.push(tag);
                    self.copy_operand(cx, src, &mut at, dst);
                    let argc = src[at];
                    at += 1;
                    dst.push(argc);
                    for _ in 0..argc {
                        self.copy_operand(cx, src, &mut at, dst);
                    }
                    dst.push(loc);
                    at += 1;
                }
                schema::TM_ASSERT => {
                    let mut scan = at;
                    skip_operand(src, &mut scan);
                    let msg = src[scan + 1];
                    scan += 2;
                    match msg {
                        schema::ASSERT_BOUNDS_CHECK | schema::ASSERT_MISALIGNED => {
                            skip_operand(src, &mut scan);
                            skip_operand(src, &mut scan);
                        }
                        schema::ASSERT_OVERFLOW => {
                            scan += 1;
                            skip_operand(src, &mut scan);
                            skip_operand(src, &mut scan);
                        }
                        schema::ASSERT_OVERFLOW_NEG
                        | schema::ASSERT_DIVISION_BY_ZERO
                        | schema::ASSERT_REMAINDER_BY_ZERO
                        | schema::ASSERT_INVALID_ENUM => {
                            skip_operand(src, &mut scan);
                        }
                        _ => {}
                    }
                    let loc = self.copy_location(cx, src[scan + 3]);
                    dst.push(tag);
                    self.copy_operand(cx, src, &mut at, dst);
                    let expected = src[at];
                    let msg = src[at + 1];
                    at += 2;
                    dst.extend([expected, msg]);
                    match msg {
                        schema::ASSERT_BOUNDS_CHECK | schema::ASSERT_MISALIGNED => {
                            self.copy_operand(cx, src, &mut at, dst);
                            self.copy_operand(cx, src, &mut at, dst);
                        }
                        schema::ASSERT_OVERFLOW => {
                            dst.push(src[at]);
                            at += 1;
                            self.copy_operand(cx, src, &mut at, dst);
                            self.copy_operand(cx, src, &mut at, dst);
                        }
                        schema::ASSERT_OVERFLOW_NEG
                        | schema::ASSERT_DIVISION_BY_ZERO
                        | schema::ASSERT_REMAINDER_BY_ZERO
                        | schema::ASSERT_INVALID_ENUM => {
                            self.copy_operand(cx, src, &mut at, dst);
                        }
                        _ => {}
                    }
                    dst.extend([src[at], src[at + 1], src[at + 2], loc]);
                    at += 4;
                }
                _ => unreachable!("unknown MIR opcode {tag}"),
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn copy_body_row(
        &mut self,
        cx: &mut Cx<'_>,
        def: u32,
        row: usize,
        mir_code: &[u32],
        locals: &mut Vec<(u32, u8)>,
        code: &mut Vec<u32>,
        blocks: &mut Vec<(u32, u8)>,
    ) {
        let flags = self.prev.u32(S::MirFlags, row);
        let arg_count = self.prev.u32(S::MirArgCount, row);
        let local_range = self.prev.csr(S::MirLocalStart, row);
        locals.clear();
        locals.reserve(local_range.len());
        for at in local_range {
            let ty = self.copy_ty(cx, self.prev.u32(S::LocalTy, at));
            let local_flags = self.prev.u8(S::LocalFlags, at);
            locals.push((ty, local_flags));
        }
        let block_range = self.prev.csr(S::MirBlockStart, row);
        let next_code_end = if row + 1 < self.prev.rows(S::MirDef) {
            let next_blocks = self.prev.csr(S::MirBlockStart, row + 1);
            if next_blocks.is_empty() {
                mir_code.len()
            } else {
                self.prev.u32(S::BlockCode, next_blocks.start) as usize
            }
        } else {
            mir_code.len()
        };
        code.clear();
        blocks.clear();
        blocks.reserve(block_range.len());
        for at in block_range.clone() {
            let start = self.prev.u32(S::BlockCode, at) as usize;
            let end = if at + 1 < block_range.end {
                self.prev.u32(S::BlockCode, at + 1) as usize
            } else {
                next_code_end
            };
            let block_flags = self.prev.u8(S::BlockFlags, at);
            blocks.push((code.len() as u32, block_flags));
            self.copy_block(cx, mir_code, start, end, code);
        }
        let base = cx.b.rows(S::MirCode);
        cx.b.push_u32_slice(S::MirCode, code);
        cx.b.push_u32(S::MirDef, def);
        cx.b.push_u32(S::MirFlags, flags);
        cx.b.push_u32(S::MirArgCount, arg_count);
        cx.b.open(S::MirLocalStart);
        for &(ty, local_flags) in locals.iter() {
            cx.b.push_u32(S::LocalTy, ty);
            cx.b.push_u8(S::LocalFlags, local_flags);
        }
        cx.b.open(S::MirBlockStart);
        for &(offset, block_flags) in blocks.iter() {
            cx.b.push_u32(S::BlockCode, base + offset);
            cx.b.push_u8(S::BlockFlags, block_flags);
        }
    }
}

fn skip_place(src: &[u32], at: &mut usize) {
    let count = src[*at + 1];
    *at += 2;
    for _ in 0..count {
        let tag = src[*at];
        *at += 1;
        *at += match tag {
            schema::PROJ_DEREF | schema::PROJ_PHANTOM_DEREF => 0,
            schema::PROJ_FIELD => 2,
            schema::PROJ_INDEX | schema::PROJ_DOWNCAST | schema::PROJ_OPAQUE_CAST | schema::PROJ_UNWRAP_BINDER => 1,
            schema::PROJ_CONSTANT_INDEX | schema::PROJ_SUBSLICE => 3,
            _ => unreachable!("unknown MIR projection tag {tag}"),
        };
    }
}

fn skip_operand(src: &[u32], at: &mut usize) {
    let tag = src[*at];
    *at += 1;
    match tag {
        schema::OPERAND_COPY | schema::OPERAND_MOVE => skip_place(src, at),
        schema::OPERAND_CONST | schema::OPERAND_RUNTIME_CHECKS => *at += 1,
        _ => unreachable!("unknown MIR operand tag {tag}"),
    }
}

fn mir_is_green(tcx: ty::TyCtxt<'_>, def: DefId) -> bool {
    let hash = tcx.def_path_hash(def);
    let opt = rustc_middle::dep_graph::DepNode::from_def_path_hash(tcx, hash, rustc_middle::dep_graph::DepKind::optimized_mir);
    let prom = rustc_middle::dep_graph::DepNode::from_def_path_hash(tcx, hash, rustc_middle::dep_graph::DepKind::promoted_mir);
    tcx.dep_graph.try_mark_green(tcx, &opt).is_some() && tcx.dep_graph.try_mark_green(tcx, &prom).is_some()
}

impl<'tcx> Cx<'tcx> {
    pub fn bodies(&mut self, defs: &[(DefId, rustc_hir::definitions::DefPathHash)], prev: Option<&nanorust_export::Record<'_>>) {
        let tcx = self.tcx;
        let timing = crate::env_flag("NANORUST_EXPORT_TIMING");
        let start = std::time::Instant::now();
        let mut wanted: Vec<(DefId, rustc_hir::definitions::DefPathHash)> = Vec::with_capacity(defs.len() / 2);
        for &(def, hash) in defs {
            if wants_mir(tcx, def) {
                wanted.push((def, hash));
            }
        }
        let filtered = start.elapsed();
        let incremental = tcx.dep_graph.is_fully_enabled();
        if !incremental {
            rustc_data_structures::sync::par_for_each_in(wanted.as_slice(), |&(def, _)| {
                let _ = tcx.optimized_mir(def);
                let _ = tcx.promoted_mir(def);
            });
        }
        let prev_cap = prev.filter(|_| incremental).map_or(0, |rec| rec.rows(S::MirDef));
        let mut prev_rows: rustc_data_structures::fx::FxHashMap<u128, Vec<usize>> =
            rustc_data_structures::fx::FxHashMap::with_capacity_and_hasher(prev_cap, Default::default());
        let mut copier = prev.filter(|_| incremental).map(|rec| {
            for row in 0..rec.rows(S::MirDef) {
                let hash = rec.def_hash(rec.u32(S::MirDef, row));
                prev_rows.entry(hash).or_default().push(row);
            }
            PrevCopier::new(rec)
        });
        let mir_code_words: Vec<u32> = prev
            .filter(|_| copier.is_some())
            .map(|rec| {
                let bytes = rec.section_bytes(S::MirCode);
                bytes.as_chunks::<4>().0.iter().map(|chunk| u32::from_le_bytes(*chunk)).collect()
            })
            .unwrap_or_default();
        let mut copied = 0usize;
        let mut fresh = 0usize;
        let mut locals = Vec::with_capacity(64);
        let mut code = Vec::with_capacity(256);
        let mut blocks = Vec::with_capacity(32);
        for &(def, def_hash) in &wanted {
            let id = self.def(def);
            self.flag(id, schema::DEF_MIR);
            if let Some(copier) = copier.as_mut() {
                let (hi, lo) = def_hash.0.split();
                let hash = ((hi.as_u64() as u128) << 64) | lo.as_u64() as u128;
                if let Some(rows) = prev_rows.get(&hash)
                    && mir_is_green(tcx, def)
                {
                    for &row in rows {
                        copier.copy_body_row(self, id, row, &mir_code_words, &mut locals, &mut code, &mut blocks);
                    }
                    copied += 1;
                    continue;
                }
            }
            fresh += 1;
            let body = tcx.optimized_mir(def);
            self.body(id, body, schema::MIR_NOT_PROMOTED, &mut locals, &mut code, &mut blocks);
            for (index, promoted) in tcx.promoted_mir(def).iter_enumerated() {
                self.body(id, promoted, index.as_u32() + 1, &mut locals, &mut code, &mut blocks);
            }
        }
        if timing {
            eprintln!(
                "nanorust-export: timing mir queries filter={:.1}ms total={:.1}ms bodies={} copied={copied} fresh={fresh}",
                filtered.as_secs_f64() * 1000.0,
                (start.elapsed() - filtered).as_secs_f64() * 1000.0,
                wanted.len()
            );
        }
    }

    fn body(
        &mut self,
        def: u32,
        body: &Body<'tcx>,
        promoted: u32,
        locals: &mut Vec<(u32, u8)>,
        code: &mut Vec<u32>,
        blocks: &mut Vec<(u32, u8)>,
    ) {
        locals.clear();
        locals.reserve(body.local_decls.len());
        for local in body.local_decls.iter() {
            let ty = self.ty(local.ty);
            locals.push((ty, if local.mutability.is_mut() { schema::LOCAL_MUT } else { 0 }));
        }
        code.clear();
        blocks.clear();
        blocks.reserve(body.basic_blocks.len());
        let mut supported = true;
        for block in body.basic_blocks.iter() {
            blocks.push((code.len() as u32, if block.is_cleanup { schema::BLOCK_CLEANUP } else { 0 }));
            for statement in &block.statements {
                self.statement(code, &statement.kind);
            }
            let terminator = block.terminator();
            supported &= self.terminator(code, body, terminator);
        }
        let base = self.b.rows(S::MirCode);
        self.b.push_u32_slice(S::MirCode, code);
        let flags = promoted | if supported { 0 } else { schema::MIR_UNSUPPORTED };
        self.b.push_u32(S::MirDef, def);
        self.b.push_u32(S::MirFlags, flags);
        self.b.push_u32(S::MirArgCount, body.arg_count as u32);
        self.b.open(S::MirLocalStart);
        for &(ty, local_flags) in locals.iter() {
            self.b.push_u32(S::LocalTy, ty);
            self.b.push_u8(S::LocalFlags, local_flags);
        }
        self.b.open(S::MirBlockStart);
        for &(offset, block_flags) in blocks.iter() {
            self.b.push_u32(S::BlockCode, base + offset);
            self.b.push_u8(S::BlockFlags, block_flags);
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
        let (kind, a, b, c) = match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Function { instance } => {
                let (code, extra_ty, extra) = instance_code(instance);
                let def = self.def(instance.def_id());
                let total = instance.args.len() + usize::from(extra_ty.is_some());
                let list = if total == 0 {
                    0
                } else if total <= 8 {
                    let mut buf = [0u32; 8];
                    for (i, arg) in instance.args.iter().enumerate() {
                        buf[i] = self.arg(arg);
                    }
                    if let Some(ty) = extra_ty {
                        buf[instance.args.len()] = tagged(TAG_TY, self.ty(ty));
                    }
                    self.b.list(&buf[..total])
                } else {
                    let mut items = Vec::with_capacity(total);
                    for arg in instance.args.iter() {
                        items.push(self.arg(arg));
                    }
                    if let Some(ty) = extra_ty {
                        items.push(tagged(TAG_TY, self.ty(ty)));
                    }
                    self.b.list(&items)
                };
                (schema::GA_FUNCTION | ((code as u8) << 3), def, list, extra)
            }
            GlobalAlloc::VTable(ty, preds) => {
                let ty = self.ty(ty);
                let list = if preds.is_empty() {
                    0
                } else if preds.len() <= 8 {
                    let mut buf = [0u32; 8];
                    for (i, pred) in preds.iter().enumerate() {
                        buf[i] = tagged(schema::TAG_PRED, self.existential(pred));
                    }
                    self.b.list(&buf[..preds.len()])
                } else {
                    let items: Vec<u32> = preds.iter().map(|pred| tagged(schema::TAG_PRED, self.existential(pred))).collect();
                    self.b.list(&items)
                };
                (schema::GA_VTABLE, ty, list, 0)
            }
            GlobalAlloc::Static(def) => (schema::GA_STATIC, self.def(def), 0, 0),
            GlobalAlloc::Memory(allocation) => (schema::GA_MEMORY, self.memory(allocation), 0, 0),
            GlobalAlloc::TypeId { ty } => (schema::GA_TYPE_ID, self.ty(ty), 0, 0),
        };
        let key = (kind, a, b, c);
        if let Some(&id) = self.ga_dedup.get(&key) {
            self.allocs.insert(alloc_id, id);
            return id;
        }
        let id = self.b.rows(S::GaKind);
        self.b.push_u8(S::GaKind, kind);
        self.b.push_u32(S::GaA, a);
        self.b.push_u32(S::GaB, b);
        self.b.push_u32(S::GaC, c);
        self.ga_dedup.insert(key, id);
        self.allocs.insert(alloc_id, id);
        id
    }

    fn memory(&mut self, allocation: mir::interpret::ConstAllocation<'tcx>) -> u32 {
        let inner = allocation.inner();
        let bytes = inner.inspect_with_uninit_and_ptr_outside_interpreter(0..inner.len()).to_vec();
        let ptrs = inner.provenance().ptrs();
        let mut refs = Vec::with_capacity(ptrs.len());
        for (offset, provenance) in ptrs.iter() {
            refs.push((offset.bytes(), self.global_alloc(provenance.alloc_id())));
        }
        let align = inner.align.bytes().trailing_zeros() as u8;
        let flags = if inner.mutability.is_mut() { schema::ALLOC_MUTABLE } else { 0 };
        let key = (align, flags, bytes.into_boxed_slice(), refs.into_boxed_slice());
        if let Some(&id) = self.mem_dedup.get(&key) {
            return id;
        }
        let id = self.b.rows(S::AllocAlign);
        self.b.push_u8(S::AllocAlign, align);
        self.b.push_u8(S::AllocFlags, flags);
        self.b.open(S::AllocByteStart);
        self.b.push_bytes(S::AllocBytes, &key.2);
        self.b.open(S::AllocProvStart);
        for &(offset, alloc) in key.3.iter() {
            self.b.push(S::ProvOffset, offset as u128);
            self.b.push_u32(S::ProvRef, alloc);
        }
        self.mem_dedup.insert(key, id);
        id
    }
}

fn narrow(value: u64) -> u32 {
    assert!(value < NONE as u64, "MIR offset {value} past u32");
    value as u32
}
