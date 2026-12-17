use crate::module::{LayoutCx, ModuleCx};
use crate::place::{CPlace, CValue, CValueInner};
use nanorust_ir::{BinaryOp, Block, FuncId, FunctionBuilder, IntCC, Type, UnaryOp, Value, Variable};
use rustc_abi::{BackendRepr, FieldIdx, Primitive, TagEncoding, VariantIdx, Variants};
use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fx::FxHashMap;
use rustc_index::{Idx, IndexVec};
use rustc_middle::mir::visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor};
use rustc_middle::mir::{self, *};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::layout::TyAndLayout;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypeFoldable};
use rustc_span::Span;
use rustc_target::callconv::FnAbi;
use rustc_type_ir::{Flags, TypeVisitableExt};

#[derive(Clone, Debug)]
pub struct Unsupported(pub String);

pub type R<T> = Result<T, Unsupported>;

pub fn unsupported<T>(what: impl Into<String>) -> R<T> {
    Err(Unsupported(what.into()))
}

pub struct FunctionCx<'m, 'tcx> {
    pub mcx: &'m mut ModuleCx<'tcx>,
    pub tcx: TyCtxt<'tcx>,
    pub lcx: LayoutCx<'tcx>,
    pub instance: Instance<'tcx>,
    pub func_id: FuncId,
    pub mir: &'tcx Body<'tcx>,
    pub fn_abi: &'tcx FnAbi<'tcx, Ty<'tcx>>,
    pub b: FunctionBuilder,
    pub blocks: IndexVec<BasicBlock, Option<Block>>,
    pub extra_trap_blocks: Vec<BasicBlock>,
    pub locals: IndexVec<Local, CPlace<'tcx>>,
    pub caller_location: Option<CValue<'tcx>>,
    pub exception: Option<Variable>,
    pub pads: Vec<Option<Block>>,
    pub terminate_pads: Vec<((u8, Option<Span>), Block)>,
    pub empty_cleanup: Vec<bool>,
    pub pending_unwind: Option<(UnwindAction, Span)>,
    pub const_locals: Vec<Option<&'tcx ConstOperand<'tcx>>>,
    pub ssa_args: Vec<Option<CValue<'tcx>>>,
    pub simd_defs: std::cell::OnceCell<crate::simd::LocalDefs<'tcx>>,
    pub mono_tys: FxHashMap<Ty<'tcx>, Ty<'tcx>>,
    pub call_args: Vec<Value>,
    pub call_values: Vec<(CValue<'tcx>, bool)>,
    pub switch_cases: Vec<(u128, Block)>,
    pub entry_params: Vec<Value>,
    pub call_results: Vec<Value>,
    pub shared_ptrs: Vec<Value>,
}

const MONO_FLAGS: ty::TypeFlags = ty::TypeFlags::HAS_PARAM
    .union(ty::TypeFlags::HAS_ALIAS)
    .union(ty::TypeFlags::HAS_FREE_REGIONS)
    .union(ty::TypeFlags::HAS_RE_BOUND)
    .union(ty::TypeFlags::HAS_RE_INFER)
    .union(ty::TypeFlags::HAS_RE_PLACEHOLDER)
    .union(ty::TypeFlags::HAS_RE_ERROR)
    .union(ty::TypeFlags::HAS_TY_INFER)
    .union(ty::TypeFlags::HAS_CT_INFER)
    .union(ty::TypeFlags::HAS_PLACEHOLDER)
    .union(ty::TypeFlags::HAS_ERROR);

const INSTANTIATE_FLAGS: ty::TypeFlags = ty::TypeFlags::HAS_PARAM
    .union(ty::TypeFlags::HAS_ALIAS)
    .union(ty::TypeFlags::HAS_TY_INFER)
    .union(ty::TypeFlags::HAS_CT_INFER)
    .union(ty::TypeFlags::HAS_PLACEHOLDER)
    .union(ty::TypeFlags::HAS_ERROR);

fn assert_ignores_unwind() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("NANORUST_CANARY").is_ok_and(|name| name == CANARY_ASSERT_IGNORES_UNWIND))
}

#[inline]
fn can_be_var<'tcx>(tcx: TyCtxt<'tcx>, layout: TyAndLayout<'tcx>) -> bool {
    !layout.is_zst()
        && (matches!(layout.backend_repr, BackendRepr::Scalar(_) | BackendRepr::ScalarPair { .. }) || crate::place::is_simd128(tcx, layout))
}

const CONST_LOCAL_BYTES_MIN: u64 = 32;

struct BodyScan<'a, 'tcx> {
    mir: &'tcx Body<'tcx>,
    arg_count: usize,
    reachable: &'a [bool],
    local_used: &'a mut [bool],
    needs_addr: IndexVec<Local, bool>,
    field_checks: &'a mut Vec<(Local, Option<VariantIdx>, FieldIdx)>,
    stores: IndexVec<Local, u32>,
    constants: IndexVec<Local, Option<&'tcx ConstOperand<'tcx>>>,
    disqualified: IndexVec<Local, bool>,
    ssa_arg_disq: &'a mut [bool],
}

impl<'tcx> BodyScan<'_, 'tcx> {
    #[inline]
    fn check_local_use(&mut self, place: &Place<'tcx>, context: PlaceContext) {
        let local = place.local;
        self.local_used[local.index()] = true;
        if self.needs_addr[local] {
            return;
        }
        if place.projection.first() == Some(&PlaceElem::Deref) {
            return;
        }
        let borrowed = matches!(
            context,
            PlaceContext::NonMutatingUse(
                NonMutatingUseContext::SharedBorrow | NonMutatingUseContext::FakeBorrow | NonMutatingUseContext::RawBorrow
            ) | PlaceContext::MutatingUse(MutatingUseContext::Borrow | MutatingUseContext::RawBorrow)
        );
        if borrowed {
            self.needs_addr[local] = true;
            return;
        }
        if matches!(context, PlaceContext::MutatingUse(MutatingUseContext::SetDiscriminant)) {
            if place.projection.is_empty() {
                self.field_checks.push((local, None, FieldIdx::MAX));
            } else {
                self.needs_addr[local] = true;
            }
            return;
        }
        if place.projection.is_empty() {
            return;
        }
        match place.projection.as_slice() {
            [PlaceElem::Field(field, _)] => {
                self.field_checks.push((local, None, *field));
            }
            [PlaceElem::Downcast(_, variant), PlaceElem::Field(field, _)]
                if !context.is_mutating_use()
                    || matches!(
                        context,
                        PlaceContext::MutatingUse(MutatingUseContext::Store | MutatingUseContext::Call)
                    ) =>
            {
                self.field_checks.push((local, Some(*variant), *field));
            }
            _ => {
                self.needs_addr[local] = true;
            }
        }
    }
}

fn is_noop_statement(kind: &StatementKind<'_>) -> bool {
    matches!(
        kind,
        StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::ConstEvalCounter
            | StatementKind::Nop
            | StatementKind::FakeRead(_)
            | StatementKind::PlaceMention(_)
            | StatementKind::BackwardIncompatibleDropHint { .. }
            | StatementKind::AscribeUserType(..)
            | StatementKind::Coverage(_)
    )
}

fn place_is_noop_drop<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, place: Place<'tcx>) -> bool {
    if place
        .projection
        .iter()
        .any(|elem| matches!(elem, PlaceElem::Deref | PlaceElem::Index(_)))
    {
        return false;
    }
    let raw_ty = if place.projection.is_empty() {
        fx.mir.local_decls[place.local].ty
    } else {
        place.ty(fx.mir, fx.tcx).ty
    };
    let mono_ty = fx.monomorphize_ty(raw_ty);
    !fx.mcx.type_needs_drop(mono_ty)
}

fn compute_empty_cleanup<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, state: &mut Vec<u8>, path: &mut Vec<usize>) {
    let mir = fx.mir;
    fx.empty_cleanup.clear();
    if !mir.basic_blocks.iter().any(|data| data.is_cleanup) {
        return;
    }
    let n = mir.basic_blocks.len();
    fx.empty_cleanup.resize(n, false);
    state.clear();
    state.resize(n, 0u8);
    for (bb, data) in mir.basic_blocks.iter_enumerated() {
        let start = bb.index();
        if !data.is_cleanup || state[start] != 0 {
            continue;
        }
        path.clear();
        let mut cur = bb;
        let result = loop {
            let ci = cur.index();
            let s = state[ci];
            if s != 0 {
                break s == 2;
            }
            state[ci] = 1;
            path.push(ci);
            let cur_data = &mir.basic_blocks[cur];
            if !cur_data.is_cleanup || !cur_data.statements.iter().all(|st| is_noop_statement(&st.kind)) {
                break false;
            }
            match cur_data.terminator().kind {
                TerminatorKind::UnwindResume => break true,
                TerminatorKind::Goto { target, .. } => {
                    cur = target;
                }
                TerminatorKind::Drop { place, target, .. } => {
                    if !place_is_noop_drop(fx, place) {
                        break false;
                    }
                    cur = target;
                }
                _ => break false,
            }
        };
        if result {
            for &idx in path.iter() {
                state[idx] = 2;
                fx.empty_cleanup[idx] = true;
            }
        }
    }
}

fn is_pure_zst_operand(operand: &Operand<'_>) -> bool {
    match operand {
        Operand::Copy(p) | Operand::Move(p) => p.projection.is_empty(),
        Operand::Constant(_) | Operand::RuntimeChecks(_) => true,
    }
}

fn is_pure_zst_rvalue(rvalue: &Rvalue<'_>) -> bool {
    match rvalue {
        Rvalue::Use(op, _) => is_pure_zst_operand(op),
        Rvalue::Aggregate(_, ops) => ops.iter().all(is_pure_zst_operand),
        Rvalue::Repeat(op, _) => is_pure_zst_operand(op),
        Rvalue::Cast(CastKind::Transmute | CastKind::BoxDerefTransmute | CastKind::Subtype, op, _) => is_pure_zst_operand(op),
        _ => false,
    }
}

fn compute_cold_blocks<'tcx>(mcx: &ModuleCx<'tcx>, mir: &Body<'tcx>, reachable: &[bool], cold: &mut Vec<bool>, fast_debug: bool) {
    let count = mir.basic_blocks.len();
    cold.clear();
    cold.resize(count, false);
    let mut any_cold = false;
    for (bb, data) in mir.basic_blocks.iter_enumerated() {
        let index = bb.index();
        if !reachable[index] || data.is_cleanup {
            cold[index] = true;
            any_cold = true;
            continue;
        }
        if !fast_debug {
            let is_cold_term = match &data.terminator().kind {
                TerminatorKind::Unreachable
                | TerminatorKind::UnwindResume
                | TerminatorKind::UnwindTerminate(_)
                | TerminatorKind::Call { target: None, .. } => true,
                TerminatorKind::Call {
                    func: Operand::Constant(constant),
                    ..
                } => {
                    if let ty::FnDef(def_id, _) = *constant.const_.ty().kind() {
                        mcx.fn_attr_summary(ty::InstanceKind::Item(def_id)).cold
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if is_cold_term && index != 0 {
                cold[index] = true;
                any_cold = true;
            }
        }
    }
    if fast_debug || count <= 1 || !any_cold {
        return;
    }
    for _ in 0..count {
        let mut changed = false;
        for index in (1..count).rev() {
            if cold[index] {
                continue;
            }
            let data = &mir.basic_blocks[BasicBlock::from_usize(index)];
            let (has_succ, all_cold) = match &data.terminator().kind {
                TerminatorKind::Goto { target, .. } => (true, cold[target.index()]),
                TerminatorKind::SwitchInt { targets, .. } => {
                    let mut all = true;
                    let mut any = false;
                    for target in targets.all_targets() {
                        if reachable[target.index()] {
                            any = true;
                            if !cold[target.index()] {
                                all = false;
                                break;
                            }
                        }
                    }
                    (any, all)
                }
                TerminatorKind::Drop { target, .. }
                | TerminatorKind::Assert { target, .. }
                | TerminatorKind::Call { target: Some(target), .. } => (true, cold[target.index()]),
                TerminatorKind::FalseEdge { real_target, .. } | TerminatorKind::FalseUnwind { real_target, .. } => {
                    (true, cold[real_target.index()])
                }
                _ => (false, false),
            };
            if has_succ && all_cold {
                cold[index] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn eval_const_bits<'tcx>(fx: &FunctionCx<'_, 'tcx>, constant: &ConstOperand<'tcx>) -> Option<u128> {
    let value = fx.monomorphize_const(constant.const_);
    let mir::ConstValue::Scalar(rustc_middle::mir::interpret::Scalar::Int(int)) = fx.mcx.eval_const(value, constant.span)? else {
        return None;
    };
    Some(int.to_bits(int.size()))
}

fn const_mono_switchint<'a, 'tcx>(fx: &FunctionCx<'_, 'tcx>, block: &'a BasicBlockData<'tcx>) -> Option<(u128, &'a SwitchTargets)> {
    let TerminatorKind::SwitchInt { discr, targets } = &block.terminator().kind else {
        return None;
    };
    let place = match discr {
        Operand::Constant(constant) => return Some((eval_const_bits(fx, constant)?, targets)),
        Operand::RuntimeChecks(check) => return Some((u128::from(check.value(fx.tcx.sess)), targets)),
        Operand::Move(place) | Operand::Copy(place) => place,
    };
    let last_stmt = block
        .statements
        .iter()
        .rev()
        .find(|stmt| !matches!(stmt.kind, StatementKind::StorageDead(_) | StatementKind::StorageLive(_)))?;
    let (lhs, rvalue) = last_stmt.kind.as_assign()?;
    if place != lhs {
        return None;
    }
    match rvalue {
        Rvalue::Use(Operand::Constant(constant), _) => Some((eval_const_bits(fx, constant)?, targets)),
        Rvalue::Use(Operand::RuntimeChecks(check), _) => Some((u128::from(check.value(fx.tcx.sess)), targets)),
        _ => None,
    }
}

fn assert_always_succeeds<'tcx>(fx: &FunctionCx<'_, 'tcx>, cond: &Operand<'tcx>, expected: bool) -> bool {
    match cond {
        Operand::Constant(constant) => eval_const_bits(fx, constant).is_some_and(|bits| (bits != 0) == expected),
        Operand::RuntimeChecks(check) => check.value(fx.tcx.sess) == expected,
        _ => false,
    }
}

fn assume_const_value<'tcx>(fx: &FunctionCx<'_, 'tcx>, op: &Operand<'tcx>) -> Option<bool> {
    match op {
        Operand::Constant(constant) => eval_const_bits(fx, constant).map(|bits| bits != 0),
        Operand::RuntimeChecks(check) => Some(check.value(fx.tcx.sess)),
        _ => None,
    }
}

fn block_has_const_assume_false<'tcx>(fx: &FunctionCx<'_, 'tcx>, data: &BasicBlockData<'tcx>) -> bool {
    data.statements.iter().any(|stmt| {
        matches!(
            &stmt.kind,
            StatementKind::Intrinsic(intrinsic)
                if matches!(&**intrinsic, NonDivergingIntrinsic::Assume(op) if assume_const_value(fx, op) == Some(false))
        )
    })
}

fn push_block_succs<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, bb: BasicBlock, succ_data: &mut Vec<BasicBlock>) {
    let mir = fx.mir;
    let unwind = fx.mcx.unwind;
    let data = &mir.basic_blocks[bb];
    if block_has_const_assume_false(fx, data) {
        return;
    }
    let term = data.terminator();
    match &term.kind {
        TerminatorKind::SwitchInt { .. } => {
            if let Some((bits, targets)) = const_mono_switchint(fx, data) {
                let succ = targets.target_for_value(bits);
                if unwind || !mir.basic_blocks[succ].is_cleanup {
                    succ_data.push(succ);
                }
                return;
            }
        }
        TerminatorKind::Drop {
            place,
            target,
            unwind: UnwindAction::Cleanup(_),
            ..
        } if unwind => {
            if place_is_noop_drop(fx, *place) {
                succ_data.push(*target);
                return;
            }
        }
        TerminatorKind::Assert {
            cond,
            expected,
            msg,
            target,
            unwind: UnwindAction::Cleanup(_),
            ..
        } if unwind
            && ((!fx.tcx.sess.overflow_checks() && msg.is_optional_overflow_check()) || assert_always_succeeds(fx, cond, *expected)) =>
        {
            succ_data.push(*target);
            return;
        }
        _ => {}
    }
    let elided_unwind = if unwind {
        match term.unwind() {
            Some(UnwindAction::Cleanup(target)) if fx.empty_cleanup.get(target.index()).copied().unwrap_or(false) => Some(*target),
            _ => None,
        }
    } else {
        None
    };
    for succ in term.successors() {
        if !unwind && mir.basic_blocks[succ].is_cleanup {
            continue;
        }
        if elided_unwind == Some(succ) && !data.is_cleanup {
            continue;
        }
        if elided_unwind == Some(succ) && data.is_cleanup {
            let is_normal_succ = match &term.kind {
                TerminatorKind::Call { target: Some(t), .. }
                | TerminatorKind::Drop { target: t, .. }
                | TerminatorKind::Assert { target: t, .. } => *t == succ,
                TerminatorKind::InlineAsm { targets, .. } => targets.contains(&succ),
                _ => false,
            };
            if !is_normal_succ {
                continue;
            }
        }
        succ_data.push(succ);
    }
}

fn compute_reachable_rpo<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    reachable: &mut Vec<bool>,
    rpo: &mut Vec<BasicBlock>,
    unsealed_preds: &mut Vec<u32>,
    succ_offsets: &mut Vec<u32>,
    succ_data: &mut Vec<BasicBlock>,
    dfs_stack: &mut Vec<(BasicBlock, usize)>,
) {
    let mir = fx.mir;
    let unwind = fx.mcx.unwind;
    let n = mir.basic_blocks.len();
    reachable.clear();
    reachable.resize(n, false);
    rpo.clear();
    unsealed_preds.clear();
    unsealed_preds.resize(n, 0);
    succ_offsets.clear();
    succ_offsets.resize(n * 2, 0);
    succ_data.clear();
    if n == 0 || (mir.basic_blocks[START_BLOCK].is_cleanup && !unwind) {
        return;
    }
    reachable[START_BLOCK.index()] = true;
    let s0 = succ_data.len();
    push_block_succs(fx, START_BLOCK, succ_data);
    let e0 = succ_data.len();
    succ_offsets[START_BLOCK.index() * 2] = s0 as u32;
    succ_offsets[START_BLOCK.index() * 2 + 1] = e0 as u32;
    for &succ in &succ_data[s0..e0] {
        unsealed_preds[succ.index()] += 1;
    }
    dfs_stack.clear();
    dfs_stack.push((START_BLOCK, s0));
    while let Some((bb, idx)) = dfs_stack.last_mut() {
        let end = succ_offsets[bb.index() * 2 + 1] as usize;
        if *idx < end {
            let succ = succ_data[*idx];
            *idx += 1;
            if !reachable[succ.index()] {
                reachable[succ.index()] = true;
                let ss = succ_data.len();
                push_block_succs(fx, succ, succ_data);
                let se = succ_data.len();
                succ_offsets[succ.index() * 2] = ss as u32;
                succ_offsets[succ.index() * 2 + 1] = se as u32;
                for &next in &succ_data[ss..se] {
                    unsealed_preds[next.index()] += 1;
                }
                dfs_stack.push((succ, ss));
            }
        } else {
            let done_bb = *bb;
            dfs_stack.pop();
            rpo.push(done_bb);
        }
    }
    rpo.reverse();
}

impl<'tcx> Visitor<'tcx> for BodyScan<'_, 'tcx> {
    fn visit_body(&mut self, body: &Body<'tcx>) {
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if self.reachable[bb.index()] {
                self.visit_basic_block_data(bb, data);
            }
        }
    }

    fn visit_statement(&mut self, statement: &Statement<'tcx>, location: Location) {
        if is_noop_statement(&statement.kind) {
            return;
        }
        self.super_statement(statement, location);
    }

    fn visit_source_info(&mut self, _source_info: &SourceInfo) {}

    fn visit_ty(&mut self, _ty: Ty<'tcx>, _context: rustc_middle::mir::visit::TyContext) {}

    fn visit_const_operand(&mut self, _constant: &ConstOperand<'tcx>, _location: Location) {}

    fn visit_ty_const(&mut self, _constant: ty::Const<'tcx>, _location: Location) {}

    fn visit_region(&mut self, _region: ty::Region<'tcx>, _location: Location) {}

    fn visit_span(&mut self, _span: Span) {}

    fn visit_assign(&mut self, place: &Place<'tcx>, rvalue: &Rvalue<'tcx>, location: Location) {
        if place.projection.is_empty()
            && matches!(rvalue, Rvalue::Use(Operand::Constant(_), _))
            && let StatementKind::Assign(assign) = &self.mir.basic_blocks[location.block].statements[location.statement_index].kind
            && let (_, Rvalue::Use(Operand::Constant(constant), _)) = &**assign
        {
            let idx = place.local.index();
            self.local_used[idx] = true;
            if idx <= self.arg_count {
                self.ssa_arg_disq[idx] = true;
            }
            self.stores[place.local] += 1;
            self.constants[place.local] = Some(&**constant);
            return;
        }
        self.super_assign(place, rvalue, location);
    }

    fn visit_operand(&mut self, operand: &Operand<'tcx>, location: Location) {
        if let Operand::Move(place) = operand {
            self.disqualified[place.local] = true;
        }
        self.super_operand(operand, location);
    }

    fn visit_local(&mut self, local: Local, context: PlaceContext, _location: Location) {
        let idx = local.index();
        if idx <= self.arg_count
            && !matches!(
                context,
                PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy | NonMutatingUseContext::Move) | PlaceContext::NonUse(_)
            )
        {
            self.ssa_arg_disq[idx] = true;
        }
    }

    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
        self.check_local_use(place, context);
        let idx = place.local.index();
        if idx <= self.arg_count {
            let allowed = place.projection.first() == Some(&PlaceElem::Deref)
                || (place.projection.is_empty()
                    && matches!(
                        context,
                        PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy | NonMutatingUseContext::Move)
                    ));
            if !allowed {
                self.ssa_arg_disq[idx] = true;
            }
        }
        let raw = matches!(
            context,
            PlaceContext::NonMutatingUse(NonMutatingUseContext::RawBorrow) | PlaceContext::MutatingUse(_)
        );
        if raw && place.projection.first() != Some(&PlaceElem::Deref) {
            self.disqualified[place.local] = true;
        }
        self.super_place(place, context, location);
    }
}

pub const CANARY_ASSERT_IGNORES_UNWIND: &str = "assert-ignores-unwind";

pub fn lower_fn<'tcx>(mcx: &mut ModuleCx<'tcx>, instance: Instance<'tcx>) -> R<()> {
    let tcx = mcx.tcx;
    let func = mcx.get_func(instance)?;
    if mcx.try_replay_cached_body(func, instance)? {
        if verify_ir_enabled()
            && let Err(error) = nanorust_ir::verify_function_scratch(&mcx.module, func, &mut mcx.verify)
        {
            let text = nanorust_ir::print_function(&mcx.module, func);
            mcx.tcx.dcx().fatal(format!(
                "nanorust: lowering produced invalid IR: {error}
{text}"
            ));
        }
        return Ok(());
    }
    let should_cache = mcx.should_cache_body(instance);
    if should_cache {
        mcx.mark_shared_func(func);
    }
    let precompiled_before = mcx.precompiled.len();
    if mcx.incremental && should_cache {
        let (res, dep_node) = tcx
            .dep_graph
            .with_anon_task(tcx, rustc_middle::dep_graph::DepKind::TraitSelect, || {
                lower_fn_uncached(mcx, func, instance)
            });
        res?;
        if mcx.precompiled.len() == precompiled_before {
            mcx.record_cached_body(func, instance, dep_node);
        }
        return Ok(());
    }
    lower_fn_uncached(mcx, func, instance)?;
    if should_cache && mcx.precompiled.len() == precompiled_before {
        mcx.record_cached_body(func, instance, rustc_middle::dep_graph::DepNodeIndex::ZERO);
    }
    Ok(())
}

fn lower_fn_uncached<'tcx>(mcx: &mut ModuleCx<'tcx>, func: FuncId, instance: Instance<'tcx>) -> R<()> {
    let tcx = mcx.tcx;
    if let Some(body) = crate::front::body(mcx, instance) {
        mcx_define(mcx, func, body)?;
        return Ok(());
    }
    let mir = mcx.instance_mir(instance.def);
    let fn_abi = mcx.fn_abi(instance);
    if fn_abi.c_variadic {
        return unsupported("definition of a C-variadic function");
    }
    let mut scratch = std::mem::take(&mut mcx.lower_scratch);
    let b = FunctionBuilder::new_with_scratch(&mcx.module.func(func).sig, scratch.builder);
    scratch.blocks.clear();
    scratch.blocks.resize(mir.basic_blocks.len(), None);
    scratch.extra_trap_blocks.clear();
    scratch.locals.clear();
    scratch.locals.reserve(mir.local_decls.len());
    scratch.pads.clear();
    scratch.pads.resize(mir.basic_blocks.len(), None);
    scratch.terminate_pads.clear();
    scratch.empty_cleanup.clear();
    scratch.worklist.clear();
    scratch.mono_tys.clear();
    scratch.call_args.clear();
    scratch.call_values.clear();
    scratch.switch_cases.clear();
    scratch.entry_params.clear();
    scratch.call_results.clear();
    scratch.shared_ptrs.clear();
    let fn_meta_saved = std::mem::take(&mut scratch.fn_meta);
    let naked_saved = std::mem::take(&mut scratch.naked);
    let mono_hit_mask_saved = std::mem::take(&mut scratch.mono_hit_mask);
    let mono_miss_keys_saved = std::mem::take(&mut scratch.mono_miss_keys);
    let mono_ir_deferred_saved = std::mem::take(&mut scratch.mono_ir_deferred);
    let mono_ir_misses_saved = std::mem::take(&mut scratch.mono_ir_misses);
    let mut layouts = std::mem::take(&mut scratch.layouts);
    let mut needs_addr = std::mem::take(&mut scratch.needs_addr);
    let mut const_stores = std::mem::take(&mut scratch.const_stores);
    let mut const_disqualified = std::mem::take(&mut scratch.const_disqualified);
    let mut ssa_arg_disq = std::mem::take(&mut scratch.ssa_arg_disq);
    let worklist = std::mem::take(&mut scratch.worklist);
    let mut rpo = std::mem::take(&mut scratch.rpo);
    let mut unsealed_preds = std::mem::take(&mut scratch.unsealed_preds);
    let mut succ_offsets = std::mem::take(&mut scratch.succ_offsets);
    let mut succ_data = std::mem::take(&mut scratch.succ_data);
    let mut dfs_stack = std::mem::take(&mut scratch.dfs_stack);
    let mut reachable = std::mem::take(&mut scratch.reachable);
    let mut cold = std::mem::take(&mut scratch.cold);
    let mut local_used = std::mem::take(&mut scratch.local_used);
    let mut field_checks = std::mem::take(&mut scratch.field_checks);
    let mut cleanup_state = std::mem::take(&mut scratch.cleanup_state);
    let mut cleanup_path = std::mem::take(&mut scratch.cleanup_path);
    let mut slot_plan_scratch = std::mem::take(&mut scratch.slot_plan);
    let lcx = mcx.lcx;
    let mut fx = FunctionCx {
        mcx,
        tcx,
        lcx,
        instance,
        func_id: func,
        mir,
        fn_abi,
        b,
        blocks: IndexVec::from_raw(scratch.blocks),
        extra_trap_blocks: scratch.extra_trap_blocks,
        locals: IndexVec::from_raw(scratch.locals),
        caller_location: None,
        exception: None,
        pads: scratch.pads,
        terminate_pads: scratch.terminate_pads,
        empty_cleanup: scratch.empty_cleanup,
        pending_unwind: None,
        const_locals: scratch.const_operands,
        ssa_args: scratch.ssa_args,
        simd_defs: std::cell::OnceCell::new(),
        mono_tys: scratch.mono_tys,
        call_args: scratch.call_args,
        call_values: scratch.call_values,
        switch_cases: scratch.switch_cases,
        entry_params: scratch.entry_params,
        call_results: scratch.call_results,
        shared_ptrs: scratch.shared_ptrs,
    };
    let result = fx.lower_body(
        &mut layouts,
        &mut needs_addr,
        &mut const_stores,
        &mut const_disqualified,
        &mut ssa_arg_disq,
        &mut reachable,
        &mut rpo,
        &mut unsealed_preds,
        &mut succ_offsets,
        &mut succ_data,
        &mut dfs_stack,
        &mut cold,
        &mut local_used,
        &mut field_checks,
        &mut cleanup_state,
        &mut cleanup_path,
        &mut slot_plan_scratch,
    );
    let FunctionCx {
        mcx,
        b,
        blocks,
        extra_trap_blocks,
        locals,
        pads,
        terminate_pads,
        empty_cleanup,
        const_locals,
        ssa_args,
        mono_tys,
        call_args,
        call_values,
        switch_cases,
        entry_params,
        call_results,
        shared_ptrs,
        ..
    } = fx;
    let (body, builder) = if result.is_ok() {
        let (body, builder) = b.finish_with_scratch();
        (Some(body), builder)
    } else {
        (None, b.into_scratch())
    };
    mcx.lower_scratch = crate::module::LowerScratch {
        builder,
        blocks: blocks.raw,
        extra_trap_blocks,
        reachable,
        cold,
        local_used,
        field_checks,
        locals: locals.raw,
        layouts,
        needs_addr,
        const_stores,
        const_operands: const_locals,
        const_disqualified,
        ssa_arg_disq,
        ssa_args,
        entry_params,
        call_results,
        pads,
        terminate_pads,
        empty_cleanup,
        worklist,
        rpo,
        unsealed_preds,
        succ_offsets,
        succ_data,
        dfs_stack,
        mono_tys,
        call_args,
        call_values,
        switch_cases,
        cleanup_state,
        cleanup_path,
        shared_ptrs,
        fn_meta: fn_meta_saved,
        naked: naked_saved,
        mono_hit_mask: mono_hit_mask_saved,
        mono_miss_keys: mono_miss_keys_saved,
        mono_ir_deferred: mono_ir_deferred_saved,
        mono_ir_misses: mono_ir_misses_saved,
        slot_plan: slot_plan_scratch,
    };
    result?;
    mcx_define(mcx, func, body.expect("ok result produced body"))?;
    Ok(())
}

pub(crate) fn verify_ir_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("NANORUST_VERIFY_IR").is_ok_and(|value| value == "1"))
}

fn mcx_define(mcx: &mut ModuleCx<'_>, func: nanorust_ir::FuncId, body: nanorust_ir::Body) -> R<()> {
    mcx.module.funcs[func.index()].body = Some(body);
    if verify_ir_enabled()
        && let Err(error) = nanorust_ir::verify_function_scratch(&mcx.module, func, &mut mcx.verify)
    {
        let text = nanorust_ir::print_function(&mcx.module, func);
        mcx.tcx
            .dcx()
            .fatal(format!("nanorust: lowering produced invalid IR: {error}\n{text}"));
    }
    Ok(())
}

impl<'m, 'tcx> FunctionCx<'m, 'tcx> {
    pub fn layout_of(&self, ty: Ty<'tcx>) -> TyAndLayout<'tcx> {
        self.mcx.layout_of(ty)
    }

    pub fn monomorphize<T>(&self, value: T) -> T
    where
        T: Copy + TypeFoldable<TyCtxt<'tcx>>,
    {
        if !value.has_type_flags(MONO_FLAGS) {
            return value;
        }
        crate::module::query(|| {
            if self.instance.args.is_empty() && !value.has_type_flags(ty::TypeFlags::HAS_PARAM | ty::TypeFlags::HAS_ALIAS) {
                self.tcx.erase_and_anonymize_regions(value)
            } else {
                self.instance.instantiate_mir_and_normalize_erasing_regions(
                    self.tcx,
                    ty::TypingEnv::fully_monomorphized(),
                    ty::EarlyBinder::bind(self.tcx, value),
                )
            }
        })
    }

    pub fn monomorphize_const(&self, value: mir::Const<'tcx>) -> mir::Const<'tcx> {
        if !value.has_type_flags(MONO_FLAGS) {
            return value;
        }
        if !value.has_type_flags(INSTANTIATE_FLAGS) {
            self.mcx.erase_const(value)
        } else {
            self.mcx.instantiate_const(self.instance, value)
        }
    }

    #[inline]
    pub fn monomorphize_ty(&mut self, ty: Ty<'tcx>) -> Ty<'tcx> {
        if !ty.flags().intersects(MONO_FLAGS) {
            return ty;
        }
        if let Some(&cached) = self.mono_tys.get(&ty) {
            return cached;
        }
        self.monomorphize_ty_slow(ty)
    }

    #[inline(never)]
    fn monomorphize_ty_slow(&mut self, ty: Ty<'tcx>) -> Ty<'tcx> {
        let mono = if !ty.flags().intersects(INSTANTIATE_FLAGS) {
            self.mcx.erase_ty(ty)
        } else {
            self.mcx.instantiate_ty(self.instance, ty)
        };
        self.mono_tys.insert(ty, mono);
        mono
    }

    pub fn has_metadata(&self, ty: Ty<'tcx>) -> bool {
        self.mcx.has_metadata(ty)
    }

    pub fn dangling(&mut self, align: u64) -> Value {
        self.b.iconst(Type::Ptr, u128::from(align.max(1)))
    }

    pub fn const_bits(&mut self, ty: Type, bits: u128) -> Value {
        if ty.is_float() {
            self.b.fconst(ty, bits as u64)
        } else {
            self.b.iconst(ty, bits & ty.mask())
        }
    }

    pub fn const_u64(&self, value: Value) -> Option<u64> {
        self.const_u64_depth(value, 4)
    }

    fn const_u64_depth(&self, value: Value, depth: u8) -> Option<u64> {
        let resolved = self.b.body.resolve(value);
        let nanorust_ir::ValueDef::Result(inst, 0) = self.b.body.values[resolved.index()].def else {
            return None;
        };
        match self.b.body.insts[inst.index()] {
            nanorust_ir::InstData::Iconst { imm, .. } => u64::try_from(imm).ok(),
            nanorust_ir::InstData::Cast {
                op: nanorust_ir::CastOp::Bitcast | nanorust_ir::CastOp::Zext | nanorust_ir::CastOp::Trunc,
                arg: inner,
                to,
            } if depth > 0 => {
                let inner_val = self.const_u64_depth(inner, depth - 1)?;
                let mask = u64::try_from(to.mask()).unwrap_or(u64::MAX);
                Some(inner_val & mask)
            }
            nanorust_ir::InstData::Binary {
                op: BinaryOp::Imul,
                args: [a, b],
            } if depth > 0 => self.const_u64_depth(a, depth - 1)?.checked_mul(self.const_u64_depth(b, depth - 1)?),
            nanorust_ir::InstData::Binary {
                op: BinaryOp::Ishl,
                args: [a, b],
            } if depth > 0 => {
                let shift = self.const_u64_depth(b, depth - 1)?;
                if shift < 64 {
                    self.const_u64_depth(a, depth - 1)?.checked_shl(shift as u32)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub fn ptr_offset(&mut self, ptr: Value, offset: i64) -> Value {
        if offset == 0 {
            return ptr;
        }
        let amount = self.b.iconst(Type::Ptr, offset as u64 as u128);
        self.b.binary(BinaryOp::Iadd, ptr, amount)
    }

    pub fn stack_slot(&mut self, size: u64, align: u64) -> R<Value> {
        if size > u64::from(nanorust_ir::STACK_SLOT_BYTES_MAX) {
            return unsupported(format!("stack slot of {size} bytes"));
        }
        let align = align.max(1);
        if align > u64::from(nanorust_ir::ALIGN_BYTES_MAX) || !align.is_power_of_two() {
            return unsupported(format!("stack slot alignment of {align} bytes"));
        }
        let slot = self.b.create_slot(size as u32, align as u32);
        Ok(self.b.stack_addr(slot, 0))
    }

    pub fn block(&mut self, bb: BasicBlock) -> Block {
        if let Some(block) = self.blocks[bb] {
            return block;
        }
        let block = self.b.create_block();
        self.blocks[bb] = Some(block);
        self.extra_trap_blocks.push(bb);
        block
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_body(
        &mut self,
        layouts_buf: &mut Vec<TyAndLayout<'tcx>>,
        needs_addr_buf: &mut Vec<bool>,
        const_stores_buf: &mut Vec<u32>,
        const_disqualified_buf: &mut Vec<bool>,
        ssa_arg_disq: &mut Vec<bool>,
        reachable: &mut Vec<bool>,
        rpo: &mut Vec<BasicBlock>,
        unsealed_preds: &mut Vec<u32>,
        succ_offsets: &mut Vec<u32>,
        succ_data: &mut Vec<BasicBlock>,
        dfs_stack: &mut Vec<(BasicBlock, usize)>,
        cold: &mut Vec<bool>,
        local_used: &mut Vec<bool>,
        field_checks: &mut Vec<(Local, Option<VariantIdx>, FieldIdx)>,
        cleanup_state: &mut Vec<u8>,
        cleanup_path: &mut Vec<usize>,
        slot_plan_scratch: &mut SlotPlanScratch,
    ) -> R<()> {
        let mir = self.mir;
        let direct_args = mir.spread_arg.is_none() && matches!(self.instance.def, ty::InstanceKind::Item(_));
        let abi_arg_limit = if direct_args {
            mir.arg_count.min(self.fn_abi.args.len())
        } else {
            0
        };
        for local in mir.args_iter() {
            let layout = if local.as_usize() <= abi_arg_limit {
                self.fn_abi.args[local.as_usize() - 1].layout
            } else {
                let ty = self.monomorphize_ty(mir.local_decls[local].ty);
                self.layout_of(ty)
            };
            if layout.is_uninhabited() {
                self.b.trap();
                return Ok(());
            }
        }
        let bb_count = mir.basic_blocks.len();
        if bb_count > 1 && self.mcx.unwind {
            compute_empty_cleanup(self, cleanup_state, cleanup_path);
        }
        compute_reachable_rpo(self, reachable, rpo, unsealed_preds, succ_offsets, succ_data, dfs_stack);
        self.b.reserve_blocks(rpo.len() + 1);
        for &bb in rpo.iter() {
            self.blocks[bb] = Some(self.b.create_block());
        }
        let local_count = mir.local_decls.len();
        local_used.clear();
        local_used.resize(local_count, false);
        local_used[RETURN_PLACE.index()] = true;
        for local in mir.args_iter() {
            local_used[local.index()] = true;
        }
        if let Some(spread) = mir.spread_arg {
            local_used[spread.index()] = true;
        }
        needs_addr_buf.clear();
        needs_addr_buf.resize(local_count, false);
        field_checks.clear();
        const_stores_buf.clear();
        const_stores_buf.resize(local_count, 0);
        self.const_locals.clear();
        self.const_locals.resize(local_count, None);
        const_disqualified_buf.clear();
        const_disqualified_buf.resize(local_count, false);
        ssa_arg_disq.clear();
        ssa_arg_disq.resize(mir.arg_count + 1, false);
        ssa_arg_disq[0] = true;
        self.ssa_args.clear();
        self.ssa_args.resize(mir.arg_count + 1, None);
        let mut scan = BodyScan {
            mir,
            arg_count: mir.arg_count,
            reachable: reachable.as_slice(),
            local_used: local_used.as_mut_slice(),
            needs_addr: IndexVec::from_raw(std::mem::take(needs_addr_buf)),
            field_checks,
            stores: IndexVec::from_raw(std::mem::take(const_stores_buf)),
            constants: IndexVec::from_raw(std::mem::take(&mut self.const_locals)),
            disqualified: IndexVec::from_raw(std::mem::take(const_disqualified_buf)),
            ssa_arg_disq: ssa_arg_disq.as_mut_slice(),
        };
        scan.visit_body(mir);
        let BodyScan {
            mut needs_addr,
            stores,
            mut constants,
            disqualified,
            ..
        } = scan;
        layouts_buf.clear();
        layouts_buf.reserve(local_count);
        let ret_layout = self.fn_abi.ret.layout;
        let mut has_const_candidate = false;
        for (local, decl) in mir.local_decls.iter_enumerated() {
            if !local_used[local.index()] {
                layouts_buf.push(ret_layout);
                continue;
            }
            let layout = if local == RETURN_PLACE {
                ret_layout
            } else if local.as_usize() <= abi_arg_limit {
                self.fn_abi.args[local.as_usize() - 1].layout
            } else {
                let ty = self.monomorphize_ty(decl.ty);
                self.layout_of(ty)
            };
            if matches!(layout.backend_repr, BackendRepr::Memory { .. }) && layout.size.bytes() >= CONST_LOCAL_BYTES_MIN {
                has_const_candidate = true;
            }
            if !can_be_var(self.tcx, layout) {
                needs_addr[local] = true;
            }
            layouts_buf.push(layout);
        }
        let layouts = IndexVec::from_raw(std::mem::take(layouts_buf));
        for &(local, variant, field) in field_checks.iter() {
            if needs_addr[local] {
                continue;
            }
            let layout = layouts[local];
            let (container, field) = if field == FieldIdx::MAX {
                match layout.variants {
                    Variants::Single { .. } => continue,
                    Variants::Multiple { tag_field, .. } => (layout, tag_field),
                    Variants::Empty => {
                        needs_addr[local] = true;
                        continue;
                    }
                }
            } else {
                let container = match variant {
                    Some(variant) => self.mcx.variant_layout(layout, variant),
                    None => layout,
                };
                (container, field)
            };
            let field_layout = self.mcx.field_layout(container, field.index());
            let offset = container.fields.offset(field.index());
            let allowed = field_layout.is_zst()
                || match (layout.backend_repr, field_layout.backend_repr) {
                    (BackendRepr::Scalar(_), BackendRepr::Scalar(_)) => offset.bytes() == 0 && field_layout.size == layout.size,
                    (BackendRepr::ScalarPair { a, b, b_offset }, BackendRepr::Scalar(field_scalar)) => {
                        (offset.bytes() == 0 && field_scalar.size(&self.lcx) == a.size(&self.lcx))
                            || (offset == b_offset && field_scalar.size(&self.lcx) == b.size(&self.lcx))
                    }
                    (
                        BackendRepr::ScalarPair { a, b, b_offset },
                        BackendRepr::ScalarPair {
                            a: fa,
                            b: fb,
                            b_offset: fb_off,
                        },
                    ) => {
                        offset.bytes() == 0
                            && fa.size(&self.lcx) == a.size(&self.lcx)
                            && fb.size(&self.lcx) == b.size(&self.lcx)
                            && fb_off == b_offset
                    }
                    _ => false,
                };
            if !allowed {
                needs_addr[local] = true;
            }
        }
        if has_const_candidate {
            constants[RETURN_PLACE] = None;
            for local in mir.args_iter() {
                constants[local] = None;
            }
            for local in mir.vars_and_temps_iter() {
                if constants[local].is_none() {
                    continue;
                }
                let layout = layouts[local];
                let keep = local_used[local.index()]
                    && stores[local] == 1
                    && !disqualified[local]
                    && matches!(layout.backend_repr, BackendRepr::Memory { .. })
                    && layout.size.bytes() >= CONST_LOCAL_BYTES_MIN
                    && self.mcx.type_const_flags(layout.ty) == 1;
                if !keep {
                    constants[local] = None;
                }
            }
            self.const_locals = constants.raw;
        } else {
            constants.raw.clear();
            self.const_locals = constants.raw;
        }
        *const_stores_buf = stores.raw;
        *const_disqualified_buf = disqualified.raw;
        plan_stack_slots(
            self,
            &layouts,
            &needs_addr,
            local_used.as_slice(),
            reachable,
            rpo.as_slice(),
            slot_plan_scratch,
        );
        let prelude_res = crate::abi::prelude(
            self,
            &layouts,
            &needs_addr,
            local_used.as_slice(),
            ssa_arg_disq.as_slice(),
            &slot_plan_scratch.plan,
        );
        *layouts_buf = layouts.raw;
        *needs_addr_buf = needs_addr.raw;
        prelude_res?;
        if let Some(entry_block) = self.b.current_block() {
            self.b.seal_block(entry_block);
        }
        let start = self.block(START_BLOCK);
        if START_BLOCK.index() < unsealed_preds.len() {
            unsealed_preds[START_BLOCK.index()] += 1;
        }
        self.b.jump(start, &[]);
        if START_BLOCK.index() < unsealed_preds.len() {
            unsealed_preds[START_BLOCK.index()] -= 1;
            if unsealed_preds[START_BLOCK.index()] == 0 {
                self.b.seal_block(start);
            }
        }
        compute_cold_blocks(self.mcx, mir, reachable, cold, self.mcx.fast_debug);
        for &bb in rpo.iter() {
            let data = &mir.basic_blocks[bb];
            let block = self.blocks[bb].expect("reachable block created");
            self.b.switch_to_block(block);
            if cold[bb.index()] {
                self.b.set_cold(block);
            }
            let mut terminated = false;
            for statement in &data.statements {
                if self.lower_statement(statement, cold[bb.index()])? {
                    terminated = true;
                    break;
                }
            }
            if !terminated {
                self.lower_terminator(data)?;
            }
            let start_edge = succ_offsets[bb.index() * 2] as usize;
            let end_edge = succ_offsets[bb.index() * 2 + 1] as usize;
            for &succ in &succ_data[start_edge..end_edge] {
                let rem = &mut unsealed_preds[succ.index()];
                *rem -= 1;
                if *rem == 0
                    && let Some(sb) = self.blocks[succ]
                {
                    self.b.seal_block(sb);
                }
            }
        }
        let mut idx = 0;
        while idx < self.extra_trap_blocks.len() {
            let bb = self.extra_trap_blocks[idx];
            let block = self.blocks[bb].expect("lazy trap block created");
            self.b.switch_to_block(block);
            self.b.set_cold(block);
            self.b.trap();
            idx += 1;
        }
        Ok(())
    }

    pub fn make_local(&mut self, layout: TyAndLayout<'tcx>, needs_addr: bool) -> R<CPlace<'tcx>> {
        if layout.is_unsized() {
            return unsupported(format!("unsized local of {}", layout.ty));
        }
        if !needs_addr
            && !layout.is_zst()
            && (matches!(layout.backend_repr, BackendRepr::Scalar(_) | BackendRepr::ScalarPair { .. })
                || crate::place::is_simd128(self.tcx, layout))
        {
            return CPlace::new_vars(self, layout);
        }
        CPlace::new_stack_slot(self, layout)
    }

    pub fn local_place(&self, local: Local) -> CPlace<'tcx> {
        self.locals[local]
    }

    pub fn emit_assume_nonnull(&mut self, ptr: Value) {
        if self.const_u64(ptr).is_some() {
            return;
        }
        let is_cold = self.b.current_block().is_some_and(|b| self.b.is_cold(b));
        let zero = self.b.iconst(Type::Ptr, 0);
        let cond = self.b.icmp(IntCC::Ne, ptr, zero);
        let cont_bb = self.b.create_block();
        let unreach_bb = self.b.create_block();
        self.b.set_cold(unreach_bb);
        self.b.brif(cond, cont_bb, &[], unreach_bb, &[]);
        self.b.seal_block(unreach_bb);
        self.b.switch_to_block(unreach_bb);
        self.b.unreachable();
        self.b.seal_block(cont_bb);
        self.b.switch_to_block(cont_bb);
        if is_cold {
            self.b.set_cold(cont_bb);
        }
    }

    fn lower_statement(&mut self, statement: &Statement<'tcx>, is_cold: bool) -> R<bool> {
        match &statement.kind {
            StatementKind::Assign(assign) => {
                let (place, rvalue) = &**assign;
                if place.projection.is_empty() {
                    if self.const_locals.get(place.local.index()).copied().flatten().is_some() {
                        return Ok(false);
                    }
                    if let Rvalue::Use(Operand::Copy(src) | Operand::Move(src), _) = rvalue
                        && *src == *place
                    {
                        return Ok(false);
                    }
                }
                let dest = self.lower_place(*place)?;
                if dest.layout.is_zst() && is_pure_zst_rvalue(rvalue) {
                    return Ok(false);
                }
                self.lower_rvalue(dest, rvalue)?;
                Ok(false)
            }
            StatementKind::SetDiscriminant { place, variant_index } => {
                let place = self.lower_place(**place)?;
                self.set_discriminant(place, *variant_index)?;
                Ok(false)
            }
            StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
                NonDivergingIntrinsic::Assume(op) => {
                    match assume_const_value(self, op) {
                        Some(false) => {
                            self.b.unreachable();
                            return Ok(true);
                        }
                        Some(true) => return Ok(false),
                        None => {}
                    }
                    if self.mcx.fast_debug {
                        return Ok(false);
                    }
                    let cond = self.lower_operand(op)?.load_scalar(self)?;
                    if let Some(bits) = self.const_u64(cond) {
                        if bits == 0 {
                            self.b.unreachable();
                            return Ok(true);
                        }
                        return Ok(false);
                    }
                    let cont_bb = self.b.create_block();
                    let unreach_bb = self.b.create_block();
                    self.b.set_cold(unreach_bb);
                    self.b.brif(cond, cont_bb, &[], unreach_bb, &[]);
                    self.b.seal_block(unreach_bb);
                    self.b.switch_to_block(unreach_bb);
                    self.b.unreachable();
                    self.b.seal_block(cont_bb);
                    self.b.switch_to_block(cont_bb);
                    if is_cold {
                        self.b.set_cold(cont_bb);
                    }
                    Ok(false)
                }
                NonDivergingIntrinsic::CopyNonOverlapping(mir::CopyNonOverlapping { src, dst, count }) => {
                    let dst = self.lower_operand(dst)?;
                    let Some(pointee) = dst.layout.ty.builtin_deref(true) else {
                        return unsupported("copy_nonoverlapping through a non-pointer");
                    };
                    let elem_layout = self.layout_of(pointee);
                    let elem_size = elem_layout.size.bytes();
                    let dst = dst.load_scalar(self)?;
                    let src = self.lower_operand(src)?.load_scalar(self)?;
                    let count = self.lower_operand(count)?.load_scalar(self)?;
                    if elem_size == 0 {
                        return Ok(false);
                    }
                    let count = self.convert_int(count, Type::Ptr, false)?;
                    if let Some(c) = self.const_u64(count)
                        && let Some(total) = c.checked_mul(elem_size)
                        && crate::intrinsics::emit_inline_copy(self, src, dst, total)
                    {
                        return Ok(false);
                    }
                    let bytes = if elem_size == 1 {
                        count
                    } else if elem_size.is_power_of_two() {
                        let shift = self.b.iconst(Type::Ptr, u128::from(elem_size.trailing_zeros()));
                        self.b.binary(BinaryOp::Ishl, count, shift)
                    } else {
                        let size = self.b.iconst(Type::Ptr, u128::from(elem_size));
                        self.b.binary(BinaryOp::Imul, count, size)
                    };
                    self.b.memcpy(dst, src, bytes);
                    Ok(false)
                }
            },
            StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::ConstEvalCounter
            | StatementKind::Nop
            | StatementKind::FakeRead(..)
            | StatementKind::PlaceMention(..)
            | StatementKind::BackwardIncompatibleDropHint { .. }
            | StatementKind::AscribeUserType(..)
            | StatementKind::Coverage(..) => Ok(false),
        }
    }

    pub fn lower_place(&mut self, place: Place<'tcx>) -> R<CPlace<'tcx>> {
        let (mut current, proj_slice) = if place.projection.first() == Some(&PlaceElem::Deref)
            && let Some(val) = self.ssa_args.get(place.local.index()).copied().flatten()
        {
            let Some(pointee) = val.layout.ty.builtin_deref(true) else {
                return unsupported(format!("deref of {}", val.layout.ty));
            };
            let pointee_layout = self.layout_of(pointee);
            let derefed = if self.has_metadata(pointee) {
                let (ptr, meta) = val.load_scalar_pair(self)?;
                CPlace::for_ptr_with_meta(ptr, meta, pointee_layout)
            } else {
                let ptr = val.load_scalar(self)?;
                CPlace::for_ptr(ptr, pointee_layout)
            };
            (derefed, &place.projection.as_slice()[1..])
        } else {
            (self.local_place(place.local), place.projection.as_slice())
        };
        for &elem in proj_slice {
            current = match elem {
                PlaceElem::Deref => current.place_deref(self)?,
                PlaceElem::Field(field, _) => current.place_field(self, field)?,
                PlaceElem::Index(local) => {
                    let index = if let Some(val) = self.ssa_args.get(local.index()).copied().flatten() {
                        val.load_scalar(self)?
                    } else {
                        self.local_place(local).to_cvalue(self)?.load_scalar(self)?
                    };
                    current.place_index(self, index)?
                }
                PlaceElem::ConstantIndex {
                    offset, from_end: false, ..
                } => current.place_constant_index(self, offset)?,
                PlaceElem::ConstantIndex {
                    offset, from_end: true, ..
                } => {
                    let len = self.array_len(current)?;
                    let back = self.b.iconst(Type::I64, u128::from(offset));
                    let index = self.b.binary(BinaryOp::Isub, len, back);
                    current.place_index(self, index)?
                }
                PlaceElem::Subslice { from, to, from_end } => match current.layout.ty.kind() {
                    ty::Array(elem, _) => {
                        let elem_layout = self.layout_of(*elem);
                        let (ptr, _) = current.addr()?;
                        let addr = self.ptr_offset(ptr, (elem_layout.size.bytes() * from) as i64);
                        let layout = self.layout_of(Ty::new_array(self.tcx, *elem, to - from));
                        CPlace::for_ptr(addr, layout)
                    }
                    ty::Slice(elem) if from_end => {
                        let elem_layout = self.layout_of(*elem);
                        let (ptr, Some(len)) = current.addr()? else {
                            return unsupported("subslice of a slice without length");
                        };
                        let addr = self.ptr_offset(ptr, (elem_layout.size.bytes() * from) as i64);
                        let cut = self.b.iconst(Type::I64, u128::from(from + to));
                        let len = self.b.binary(BinaryOp::Isub, len, cut);
                        CPlace::for_ptr_with_meta(addr, len, current.layout)
                    }
                    _ => return unsupported(format!("subslice of {}", current.layout.ty)),
                },
                PlaceElem::Downcast(_, variant) => current.downcast_variant(self, variant),
                PlaceElem::UnwrapUnsafeBinder(ty) => {
                    let ty = self.monomorphize_ty(ty);
                    current.transmute_type(self, ty)
                }
                PlaceElem::OpaqueCast(_) | PlaceElem::PhantomDeref => return unsupported(format!("place projection {elem:?}")),
            };
        }
        Ok(current)
    }

    fn array_len(&mut self, place: CPlace<'tcx>) -> R<Value> {
        match *place.layout.ty.kind() {
            ty::Array(_, len) => {
                let Some(len) = self.monomorphize(len).try_to_target_usize(self.tcx) else {
                    return unsupported("array length not known after monomorphization");
                };
                Ok(self.b.iconst(Type::I64, u128::from(len)))
            }
            ty::Slice(_) | ty::Str => match place.addr()? {
                (_, Some(len)) => Ok(len),
                _ => unsupported("slice place without length"),
            },
            _ => unsupported(format!("length of {}", place.layout.ty)),
        }
    }

    pub fn lower_operand(&mut self, operand: &Operand<'tcx>) -> R<CValue<'tcx>> {
        match operand {
            Operand::Move(place) | Operand::Copy(place) => {
                if place.projection.is_empty()
                    && let Some(val) = self.ssa_args.get(place.local.index()).copied().flatten()
                {
                    return Ok(val);
                }
                let place = self.lower_place(*place)?;
                place.to_cvalue(self)
            }
            Operand::Constant(constant) => crate::constant::lower_constant(self, constant),
            Operand::RuntimeChecks(checks) => {
                let value = checks.value(self.tcx.sess);
                let layout = self.layout_of(self.tcx.types.bool);
                CValue::const_val(self, layout, u128::from(value))
            }
        }
    }

    fn lower_rvalue(&mut self, dest: CPlace<'tcx>, rvalue: &Rvalue<'tcx>) -> R<()> {
        let dest_layout = dest.layout;
        match *rvalue {
            Rvalue::Use(ref operand, _) => {
                if let Operand::Constant(constant) = operand
                    && crate::constant::is_uninit_constant(self, constant)
                {
                    return Ok(());
                }
                let value = self.lower_operand(operand)?;
                dest.write_cvalue(self, value)
            }
            Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => {
                let place = self.lower_place(place)?;
                let value = place.place_ref(self, dest_layout)?;
                dest.write_cvalue(self, value)
            }
            Rvalue::Reborrow(_, _, place) => {
                let value = self.lower_place(place)?.to_cvalue(self)?;
                dest.write_cvalue(self, value.transmute_layout(dest_layout))
            }
            Rvalue::ThreadLocalRef(def_id) => {
                let value = crate::constant::thread_local_ref(self, def_id, dest_layout)?;
                dest.write_cvalue(self, value)
            }
            Rvalue::BinaryOp(op, ref operands) => {
                let lhs = self.lower_operand(&operands.0)?;
                let rhs = self.lower_operand(&operands.1)?;
                let result = crate::num::binary(self, op, lhs, rhs, dest_layout)?;
                dest.write_cvalue(self, result)
            }
            Rvalue::UnaryOp(op, ref operand) => {
                let operand = self.lower_operand(operand)?;
                let result = crate::num::unary(self, op, operand, dest_layout)?;
                dest.write_cvalue(self, result)
            }
            Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _), ref operand, _) => {
                let from_ty = self.monomorphize_ty(operand.ty(&self.mir.local_decls, self.tcx));
                let ty::FnDef(def_id, args) = *from_ty.kind() else {
                    return unsupported(format!("reify of {from_ty}"));
                };
                let Some(args) = args.no_bound_vars() else {
                    return unsupported(format!("reify of {from_ty} with bound variables"));
                };
                let Some(instance) = self.mcx.resolve_for_fn_ptr(def_id, args) else {
                    return unsupported(format!("unresolvable function {from_ty}"));
                };
                let func = self.mcx.get_func(instance)?;
                let addr = self.b.func_addr(func);
                dest.write_cvalue(self, CValue::by_val(addr, dest_layout))
            }
            Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_), _), ref operand, _) => {
                let operand = self.lower_operand(operand)?;
                let ty::Closure(def_id, args) = *operand.layout.ty.kind() else {
                    return unsupported(format!("closure pointer of {}", operand.layout.ty));
                };
                let instance = self.mcx.resolve_closure(def_id, args);
                let func = self.mcx.get_func(instance)?;
                let addr = self.b.func_addr(func);
                dest.write_cvalue(self, CValue::by_val(addr, dest_layout))
            }
            Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::UnsafeFnPointer, _), ref operand, _) => {
                let operand = self.lower_operand(operand)?;
                dest.write_cvalue(self, operand.transmute_layout(dest_layout))
            }
            Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize, _), ref operand, _) => {
                let operand = self.lower_operand(operand)?;
                self.coerce_unsized_into(operand, dest)
            }
            Rvalue::Cast(CastKind::PointerCoercion(kind, _), ..) => unsupported(format!("pointer coercion {kind:?}")),
            Rvalue::Cast(
                CastKind::IntToInt
                | CastKind::FloatToFloat
                | CastKind::FloatToInt
                | CastKind::IntToFloat
                | CastKind::FnPtrToPtr
                | CastKind::PtrToPtr
                | CastKind::PointerExposeProvenance
                | CastKind::PointerWithExposedProvenance,
                ref operand,
                _,
            ) => {
                let operand = self.lower_operand(operand)?;
                let result = crate::num::cast(self, operand, dest_layout)?;
                dest.write_cvalue(self, result)
            }
            Rvalue::Cast(CastKind::Transmute | CastKind::BoxDerefTransmute | CastKind::Subtype, ref operand, _) => {
                let operand = self.lower_operand(operand)?;
                self.write_transmute(dest, operand)
            }
            Rvalue::Discriminant(place) => {
                let place = self.lower_place(place)?;
                let value = place.to_cvalue(self)?;
                let discriminant = self.get_discriminant(value, dest_layout)?;
                dest.write_cvalue(self, discriminant)
            }
            Rvalue::Repeat(ref operand, times) => {
                let Some(times) = self.monomorphize(times).try_to_target_usize(self.tcx) else {
                    return unsupported("repeat count not known after monomorphization");
                };
                if dest.layout.is_zst() || times == 0 {
                    return Ok(());
                }
                if times > 1
                    && let Operand::Constant(constant) = operand
                    && let Some(fill_byte) = self.repeat_fill_byte(constant)
                {
                    let (ptr, _) = dest.addr()?;
                    let bytes = dest.layout.size.bytes();
                    let inline_limit = if self.mcx.fast_debug { 16 } else { 32 };
                    if bytes <= inline_limit {
                        let align = dest.layout.align.bytes();
                        let fill64 = u64::from_ne_bytes([fill_byte; 8]);
                        let mut off = 0u64;
                        while off < bytes {
                            let rem = bytes - off;
                            let (ty, step, val_bits) = if rem >= 8 {
                                (Type::I64, 8, u128::from(fill64))
                            } else if rem >= 4 {
                                (Type::I32, 4, u128::from(fill64 as u32))
                            } else if rem >= 2 {
                                (Type::I16, 2, u128::from(fill64 as u16))
                            } else {
                                (Type::I8, 1, u128::from(fill_byte))
                            };
                            let val = self.b.iconst(ty, val_bits);
                            let chunk_align = if off == 0 { align } else { align.min(1u64 << off.trailing_zeros()) };
                            self.b
                                .store(nanorust_ir::MemFlags::aligned(chunk_align.min(8) as u32), val, ptr, off as i32);
                            off += step;
                        }
                        return Ok(());
                    }
                    let byte = self.b.iconst(Type::I8, u128::from(fill_byte));
                    let len = self.b.iconst(Type::Ptr, u128::from(bytes));
                    self.b.memset(ptr, byte, len);
                    return Ok(());
                }
                let operand = self.lower_operand(operand)?;
                self.lower_repeat(dest, operand, times)
            }
            Rvalue::Aggregate(ref kind, ref operands) if matches!(**kind, AggregateKind::RawPtr(..)) => {
                let [data, meta] = &*operands.raw else {
                    return unsupported("raw pointer aggregate shape");
                };
                let data = self.lower_operand(data)?;
                let meta = self.lower_operand(meta)?;
                let value = if meta.layout.is_zst() {
                    data.transmute_layout(dest_layout)
                } else {
                    let pointer = data.load_scalar(self)?;
                    let meta = meta.load_scalar(self)?;
                    CValue::by_val_pair(pointer, meta, dest_layout)
                };
                dest.write_cvalue(self, value)
            }
            Rvalue::Aggregate(_, _) if dest.is_vars() && crate::place::is_simd128(self.tcx, dest_layout) => {
                let temp = CPlace::new_stack_slot(self, dest_layout)?;
                self.lower_rvalue(temp, rvalue)?;
                let value = temp.to_cvalue(self)?;
                dest.write_cvalue(self, value)
            }
            Rvalue::Aggregate(ref kind, ref operands) => {
                let (variant, variant_dest, active_field) = match **kind {
                    AggregateKind::Adt(_, variant, _, _, active_field) => (variant, dest.downcast_variant(self, variant), active_field),
                    _ => (rustc_abi::FIRST_VARIANT, dest, None),
                };
                let is_array = matches!(**kind, AggregateKind::Array(_));
                for (index, operand) in operands.iter_enumerated() {
                    let field = active_field.unwrap_or(index);
                    let value = self.lower_operand(operand)?;
                    if value.layout.is_zst() {
                        continue;
                    }
                    let target = if is_array {
                        variant_dest.place_constant_index(self, u64::from(field.as_u32()))?
                    } else {
                        variant_dest.place_field(self, field)?
                    };
                    target.write_cvalue(self, value)?;
                }
                self.set_discriminant(dest, variant)
            }
            Rvalue::WrapUnsafeBinder(ref operand, _) => {
                let operand = self.lower_operand(operand)?;
                self.write_transmute(dest, operand)
            }
            Rvalue::CopyForDeref(_) => unsupported("CopyForDeref after MIR lowering"),
        }
    }

    pub fn write_transmute(&mut self, dest: CPlace<'tcx>, value: CValue<'tcx>) -> R<()> {
        if dest.layout.size != value.layout.size {
            if dest.layout.is_uninhabited() || value.layout.is_uninhabited() {
                self.b.trap();
                let next = self.b.create_block();
                self.b.switch_to_block(next);
                return Ok(());
            }
            return unsupported(format!("transmute between sizes {} -> {}", value.layout.ty, dest.layout.ty));
        }
        if let CValueInner::Val(scalar) = value.inner
            && crate::place::is_simd128(self.tcx, dest.layout)
            && self.b.body.value_type(scalar).bytes() == 16
        {
            let converted = self.convert(scalar, Type::V128)?;
            return dest.write_cvalue(self, CValue::by_val(converted, dest.layout));
        }
        match (value.inner, dest.layout.backend_repr) {
            (CValueInner::Val(scalar), BackendRepr::Scalar(dest_scalar)) => {
                let ty = crate::module::scalar_type(self.tcx, dest_scalar)?;
                let converted = self.convert(scalar, ty)?;
                dest.write_cvalue(self, CValue::by_val(converted, dest.layout))
            }
            (
                CValueInner::Pair(a, b),
                BackendRepr::ScalarPair {
                    a: dest_a,
                    b: dest_b,
                    b_offset,
                },
            ) if matches!(value.layout.backend_repr, BackendRepr::ScalarPair { b_offset: from_offset, .. } if from_offset == b_offset) => {
                let a_ty = crate::module::scalar_type(self.tcx, dest_a)?;
                let b_ty = crate::module::scalar_type(self.tcx, dest_b)?;
                if self.b.body.value_type(a).bytes() == a_ty.bytes() && self.b.body.value_type(b).bytes() == b_ty.bytes() {
                    let a = self.convert(a, a_ty)?;
                    let b = self.convert(b, b_ty)?;
                    return dest.write_cvalue(self, CValue::by_val_pair(a, b, dest.layout));
                }
                let (ptr, _) = value.force_stack(self)?;
                dest.write_cvalue(self, CValue::by_ref(ptr, dest.layout))
            }
            (CValueInner::Ref(ptr, None), _) => dest.write_cvalue(self, CValue::by_ref(ptr, dest.layout)),
            _ => {
                let (ptr, _) = value.force_stack(self)?;
                dest.write_cvalue(self, CValue::by_ref(ptr, dest.layout))
            }
        }
    }

    fn lower_repeat(&mut self, dest: CPlace<'tcx>, operand: CValue<'tcx>, times: u64) -> R<()> {
        if dest.layout.is_zst() || times == 0 {
            return Ok(());
        }
        if operand.layout.size.bytes() == 1 && matches!(operand.layout.backend_repr, BackendRepr::Scalar(_)) {
            let byte = operand.load_scalar(self)?;
            let byte = self.convert(byte, Type::I8)?;
            let (ptr, _) = dest.addr()?;
            let len = self.b.iconst(Type::Ptr, u128::from(times));
            self.b.memset(ptr, byte, len);
            return Ok(());
        }
        if times <= 8 {
            for index in 0..times {
                let target = dest.place_constant_index(self, index)?;
                target.write_cvalue(self, operand)?;
            }
            return Ok(());
        }
        let header = self.b.create_block();
        let body = self.b.create_block();
        let done = self.b.create_block();
        let index = self.b.append_block_param(header, Type::Ptr);
        let zero = self.b.iconst(Type::Ptr, 0);
        self.b.jump(header, &[zero]);
        self.b.switch_to_block(header);
        let limit = self.b.iconst(Type::Ptr, u128::from(times));
        let finished = self.b.icmp(IntCC::Eq, index, limit);
        self.b.brif(finished, done, &[], body, &[]);
        self.b.switch_to_block(body);
        let target = dest.place_index(self, index)?;
        target.write_cvalue(self, operand)?;
        let one = self.b.iconst(Type::Ptr, 1);
        let next = self.b.binary(BinaryOp::Iadd, index, one);
        self.b.jump(header, &[next]);
        self.b.switch_to_block(done);
        Ok(())
    }

    fn repeat_fill_byte(&mut self, constant: &ConstOperand<'tcx>) -> Option<u8> {
        let value = self.monomorphize_const(constant.const_);
        let ty = value.ty();
        let layout = self.layout_of(ty);
        if layout.is_unsized() || layout.is_zst() {
            return None;
        }
        let evaluated = self.mcx.eval_const(value, constant.span)?;
        match evaluated {
            mir::ConstValue::Scalar(rustc_middle::mir::interpret::Scalar::Int(int)) => {
                if int.size() != layout.size {
                    return None;
                }
                let bits = int.to_bits(int.size());
                if bits == 0 {
                    return Some(0);
                }
                let byte = (bits & 0xff) as u8;
                let mut acc = 0u128;
                for _ in 0..int.size().bytes() {
                    acc = (acc << 8) | u128::from(byte);
                }
                (bits == acc).then_some(byte)
            }
            mir::ConstValue::Indirect { alloc_id, offset } => {
                let rustc_middle::mir::interpret::GlobalAlloc::Memory(alloc) = self.mcx.global_alloc(alloc_id) else {
                    return None;
                };
                let inner = alloc.inner();
                if !inner.provenance().ptrs().is_empty() {
                    return None;
                }
                let start = usize::try_from(offset.bytes()).ok()?;
                let len = usize::try_from(layout.size.bytes()).ok()?;
                let end = start.checked_add(len)?;
                if end > inner.len() {
                    return None;
                }
                let bytes = inner.inspect_with_uninit_and_ptr_outside_interpreter(start..end);
                let first = *bytes.first()?;
                bytes.iter().all(|&b| b == first).then_some(first)
            }
            _ => None,
        }
    }

    pub fn set_discriminant(&mut self, place: CPlace<'tcx>, variant: VariantIdx) -> R<()> {
        let layout = place.layout;
        if matches!(layout.variants, Variants::Single { .. }) {
            return Ok(());
        }
        if self.mcx.variant_layout(layout, variant).is_uninhabited() {
            return Ok(());
        }
        match layout.variants {
            Variants::Empty => unsupported("discriminant of an empty enum"),
            Variants::Single { .. } => Ok(()),
            Variants::Multiple {
                tag_field,
                tag_encoding: TagEncoding::Direct,
                ..
            } => {
                let tag = place.place_field(self, tag_field)?;
                let Some(discr) = self.mcx.discriminant_for_variant(layout.ty, variant) else {
                    return unsupported("discriminant of a type without discriminants");
                };
                let bits = tag.layout.size.truncate(discr);
                let value = CValue::const_val(self, tag.layout, bits)?;
                tag.write_cvalue(self, value)
            }
            Variants::Multiple {
                tag_field,
                tag_encoding:
                    TagEncoding::Niche {
                        untagged_variant,
                        ref niche_variants,
                        niche_start,
                    },
                ..
            } => {
                if variant == untagged_variant {
                    return Ok(());
                }
                let niche = place.place_field(self, tag_field)?;
                let relative = u128::from(variant.as_u32() - niche_variants.start.as_u32());
                let bits = niche.layout.size.truncate(relative.wrapping_add(niche_start));
                let value = CValue::const_val(self, niche.layout, bits)?;
                niche.write_cvalue(self, value)
            }
        }
    }

    pub fn get_discriminant(&mut self, value: CValue<'tcx>, dest_layout: TyAndLayout<'tcx>) -> R<CValue<'tcx>> {
        let layout = value.layout;
        let BackendRepr::Scalar(dest_scalar) = dest_layout.backend_repr else {
            return unsupported("non-scalar discriminant destination");
        };
        let cast_to = crate::module::scalar_type(self.tcx, dest_scalar)?;
        if layout.is_uninhabited() {
            let zero = self.b.iconst(cast_to, 0);
            return Ok(CValue::by_val(zero, dest_layout));
        }
        let (tag_scalar, tag_field, tag_encoding) = match &layout.variants {
            Variants::Empty => return unsupported("discriminant of an empty enum"),
            Variants::Single { index } => {
                let bits = self
                    .mcx
                    .discriminant_for_variant(layout.ty, *index)
                    .unwrap_or_else(|| u128::from(index.as_u32()));
                let constant = self.b.iconst(cast_to, dest_layout.size.truncate(bits));
                return Ok(CValue::by_val(constant, dest_layout));
            }
            Variants::Multiple {
                tag,
                tag_field,
                tag_encoding,
                ..
            } => (*tag, *tag_field, *tag_encoding),
        };
        let tag = value.value_field(self, tag_field)?.load_scalar(self)?;
        let tag_ty = self.b.body.value_type(tag);
        let tag = if tag_ty.is_float() {
            let int = Type::int_of_bytes(tag_ty.bytes()).expect("float sizes are integer sizes");
            self.convert(tag, int)?
        } else {
            tag
        };
        let tag_ty = self.b.body.value_type(tag);
        match tag_encoding {
            TagEncoding::Direct => {
                let signed = matches!(tag_scalar.primitive(), Primitive::Int(_, true));
                let result = self.convert_int(tag, cast_to, signed)?;
                Ok(CValue::by_val(result, dest_layout))
            }
            TagEncoding::Niche {
                untagged_variant,
                niche_variants,
                niche_start,
            } => {
                let tag = if tag_ty == Type::Ptr { self.convert(tag, Type::I64)? } else { tag };
                let tag_ty = self.b.body.value_type(tag);
                let niche_start_masked = niche_start & tag_ty.mask();
                let relative_max = u128::from(niche_variants.last.as_u32() - niche_variants.start.as_u32());
                let niche_first = u128::from(niche_variants.start.as_u32());
                let untagged_idx = u128::from(untagged_variant.as_u32());
                if relative_max == 0 {
                    let start = self.b.iconst(tag_ty, niche_start_masked);
                    let result = if niche_first == 0 && untagged_idx == 1 {
                        let is_untagged = self.b.icmp(IntCC::Ne, tag, start);
                        self.convert_int(is_untagged, cast_to, false)?
                    } else if niche_first == 1 && untagged_idx == 0 {
                        let is_niche = self.b.icmp(IntCC::Eq, tag, start);
                        self.convert_int(is_niche, cast_to, false)?
                    } else {
                        let is_niche = self.b.icmp(IntCC::Eq, tag, start);
                        let tagged = self.b.iconst(cast_to, niche_first);
                        let untagged = self.b.iconst(cast_to, untagged_idx);
                        self.b.select(is_niche, tagged, untagged)
                    };
                    return Ok(CValue::by_val(result, dest_layout));
                }
                let relative = if niche_start_masked == 0 {
                    tag
                } else {
                    let start = self.b.iconst(tag_ty, niche_start_masked);
                    self.b.binary(BinaryOp::Isub, tag, start)
                };
                let max = self.b.iconst(tag_ty, relative_max & tag_ty.mask());
                let is_niche = self.b.icmp(IntCC::Ule, relative, max);
                let relative_cast = self.convert_int(relative, cast_to, false)?;
                let tagged = if niche_first == 0 {
                    relative_cast
                } else {
                    let first = self.b.iconst(cast_to, niche_first);
                    self.b.binary(BinaryOp::Iadd, relative_cast, first)
                };
                let untagged = self.b.iconst(cast_to, untagged_idx);
                let result = self.b.select(is_niche, tagged, untagged);
                Ok(CValue::by_val(result, dest_layout))
            }
        }
    }

    pub fn vtable_usize(&mut self, vtable: Value, index: usize) -> Value {
        self.b
            .load(Type::I64, nanorust_ir::MemFlags::aligned(8), vtable, (index * 8) as i32)
    }

    pub fn vtable_entry(&mut self, vtable: Value, index: usize) -> Value {
        self.b
            .load(Type::Ptr, nanorust_ir::MemFlags::aligned(8), vtable, (index * 8) as i32)
    }

    pub fn size_and_align_of(&mut self, layout: TyAndLayout<'tcx>, meta: Option<Value>) -> R<(Value, Value)> {
        if layout.is_sized() {
            let size = self.b.iconst(Type::I64, u128::from(layout.size.bytes()));
            let align = self.b.iconst(Type::I64, u128::from(layout.align.bytes()));
            return Ok((size, align));
        }
        let Some(meta) = meta else {
            return unsupported(format!("size of unsized {} without metadata", layout.ty));
        };
        match layout.ty.kind() {
            ty::Dynamic(..) => {
                let size = self.vtable_usize(meta, ty::COMMON_VTABLE_ENTRIES_SIZE);
                let align = self.vtable_usize(meta, ty::COMMON_VTABLE_ENTRIES_ALIGN);
                Ok((size, align))
            }
            ty::Slice(_) | ty::Str => {
                let unit = self.mcx.field_layout(layout, 0);
                let unit_bytes = unit.size.bytes();
                let size = if unit_bytes == 0 {
                    self.b.iconst(Type::I64, 0)
                } else if unit_bytes == 1 {
                    meta
                } else if let Some(count) = self.const_u64(meta)
                    && let Some(total) = count.checked_mul(unit_bytes)
                {
                    self.b.iconst(Type::I64, u128::from(total))
                } else if unit_bytes.is_power_of_two() {
                    let shift = self.b.iconst(Type::I64, u128::from(unit_bytes.trailing_zeros()));
                    self.b.binary(BinaryOp::Ishl, meta, shift)
                } else {
                    let unit_size = self.b.iconst(Type::I64, u128::from(unit_bytes));
                    self.b.binary(BinaryOp::Imul, meta, unit_size)
                };
                let align = self.b.iconst(Type::I64, u128::from(unit.align.bytes()));
                Ok((size, align))
            }
            ty::Adt(..) | ty::Tuple(..) => {
                let last = layout.fields.count() - 1;
                let offset = self.b.iconst(Type::I64, u128::from(layout.fields.offset(last).bytes()));
                let sized_align = self.b.iconst(Type::I64, u128::from(layout.align.bytes()));
                let field = self.mcx.field_layout(layout, last);
                let (unsized_size, mut unsized_align) = self.size_and_align_of(field, Some(meta))?;
                if let ty::Adt(def, _) = layout.ty.kind()
                    && let Some(packed) = def.repr().pack
                {
                    let packed = self.b.iconst(Type::I64, u128::from(packed.bytes()));
                    let smaller = self.b.icmp(IntCC::Ult, unsized_align, packed);
                    unsized_align = self.b.select(smaller, unsized_align, packed);
                }
                let bigger = self.b.icmp(IntCC::Ugt, sized_align, unsized_align);
                let align = self.b.select(bigger, sized_align, unsized_align);
                let size = self.b.binary(BinaryOp::Iadd, offset, unsized_size);
                let one = self.b.iconst(Type::I64, 1);
                let mask = self.b.binary(BinaryOp::Isub, align, one);
                let bumped = self.b.binary(BinaryOp::Iadd, size, mask);
                let negated = self.b.unary(UnaryOp::Ineg, align);
                let size = self.b.binary(BinaryOp::Band, bumped, negated);
                Ok((size, align))
            }
            _ => unsupported(format!("size_of_val of {}", layout.ty)),
        }
    }

    fn unsized_info(&mut self, source: Ty<'tcx>, target: Ty<'tcx>, old_info: Option<Value>) -> R<Value> {
        let (source, target) = self.mcx.struct_lockstep_tails(source, target);
        match (source.kind(), target.kind()) {
            (ty::Array(_, len), ty::Slice(_)) => {
                let Some(len) = len.try_to_target_usize(self.tcx) else {
                    return unsupported("array length not known after monomorphization");
                };
                Ok(self.b.iconst(Type::I64, u128::from(len)))
            }
            (ty::Dynamic(data_a, _), ty::Dynamic(data_b, _)) => {
                let Some(old_info) = old_info else {
                    return unsupported("trait upcast without a vtable");
                };
                let b_principal = data_b.principal_def_id();
                if data_a.principal_def_id() == b_principal || b_principal.is_none() {
                    return Ok(old_info);
                }
                match self.mcx.supertrait_vtable_slot(source, target) {
                    Some(index) => Ok(self.vtable_entry(old_info, index)),
                    None => Ok(old_info),
                }
            }
            (_, ty::Dynamic(data, ..)) => {
                let trait_ref = data
                    .principal()
                    .map(|principal| self.tcx.instantiate_bound_regions_with_erased(principal));
                crate::constant::vtable_addr(self, source, trait_ref)
            }
            _ => unsupported(format!("unsizing {source} to {target}")),
        }
    }

    fn unsize_ptr(
        &mut self,
        src: Value,
        src_layout: TyAndLayout<'tcx>,
        dst_layout: TyAndLayout<'tcx>,
        old_info: Option<Value>,
    ) -> R<(Value, Value)> {
        match (src_layout.ty.kind(), dst_layout.ty.kind()) {
            (ty::Ref(_, a, _), ty::Ref(_, b, _)) | (ty::Ref(_, a, _), ty::RawPtr(b, _)) | (ty::RawPtr(a, _), ty::RawPtr(b, _)) => {
                let info = self.unsized_info(*a, *b, old_info)?;
                Ok((src, info))
            }
            (ty::Adt(def_a, _), ty::Adt(def_b, _)) if def_a == def_b => {
                if src_layout == dst_layout {
                    let Some(old_info) = old_info else {
                        return unsupported("unsize of identical layouts without metadata");
                    };
                    return Ok((src, old_info));
                }
                let mut result = None;
                for index in 0..src_layout.fields.count() {
                    let src_field = self.mcx.field_layout(src_layout, index);
                    if src_field.is_1zst() {
                        continue;
                    }
                    let dst_field = self.mcx.field_layout(dst_layout, index);
                    result = Some(self.unsize_ptr(src, src_field, dst_field, old_info)?);
                }
                match result {
                    Some(result) => Ok(result),
                    None => unsupported("unsize of a struct without a pointer field"),
                }
            }
            _ => unsupported(format!("unsize_ptr {} -> {}", src_layout.ty, dst_layout.ty)),
        }
    }

    pub fn coerce_unsized_into(&mut self, src: CValue<'tcx>, dst: CPlace<'tcx>) -> R<()> {
        let src_ty = src.layout.ty;
        let dst_ty = dst.layout.ty;
        match (src_ty.kind(), dst_ty.kind()) {
            (ty::Pat(a, _), ty::Pat(b, _)) => {
                let inner = src.transmute_layout(self.layout_of(*a));
                let target = dst.transmute_type(self, *b);
                self.coerce_unsized_into(inner, target)
            }
            (ty::Ref(..), ty::Ref(..)) | (ty::Ref(..), ty::RawPtr(..)) | (ty::RawPtr(..), ty::RawPtr(..)) => {
                let Some(pointee) = src_ty.builtin_deref(true) else {
                    return unsupported("unsize of non-pointer");
                };
                let (base, info) = if self.has_metadata(pointee) {
                    let (old_base, old_info) = src.load_scalar_pair(self)?;
                    self.unsize_ptr(old_base, src.layout, dst.layout, Some(old_info))?
                } else {
                    let base = src.load_scalar(self)?;
                    self.unsize_ptr(base, src.layout, dst.layout, None)?
                };
                dst.write_cvalue(self, CValue::by_val_pair(base, info, dst.layout))
            }
            (ty::Adt(def_a, _), ty::Adt(def_b, _)) if def_a == def_b => {
                for index in 0..def_a.variant(rustc_abi::FIRST_VARIANT).fields.len() {
                    let field = FieldIdx::new(index);
                    let src_field = src.value_field(self, field)?;
                    let dst_field = dst.place_field(self, field)?;
                    if dst_field.layout.is_zst() {
                        continue;
                    }
                    if src_field.layout.ty == dst_field.layout.ty {
                        dst_field.write_cvalue(self, src_field)?;
                    } else {
                        self.coerce_unsized_into(src_field, dst_field)?;
                    }
                }
                Ok(())
            }
            _ => unsupported(format!("unsize coercion {src_ty} -> {dst_ty}")),
        }
    }

    pub fn caller_location(&mut self, source_info: SourceInfo) -> R<CValue<'tcx>> {
        let mir = self.mir;
        let tcx = self.tcx;
        let incoming = self.caller_location.map(Ok);
        mir.caller_location_span(source_info, incoming, tcx, |span| {
            let location = self.mcx.caller_location_const(span);
            let loc_ty = self.mcx.caller_location_ty();
            crate::constant::lower_const_value(self, location, loc_ty)
        })
    }

    pub fn invoke_into_exclusive(
        &mut self,
        callee: nanorust_ir::Callee,
        args: &[Value],
        returns: &[Type],
        pad: Block,
        out: &mut Vec<Value>,
    ) {
        let normal = self.b.create_block();
        assert_ne!(normal, pad);
        self.b.invoke_into(callee, args, returns, (normal, &[]), (pad, &[]), out);
        self.b.switch_to_block(normal);
    }

    pub fn invoke_exclusive(&mut self, callee: nanorust_ir::Callee, args: &[Value], returns: &[Type], pad: Block, cold_normal: bool) {
        let normal = self.b.create_block();
        assert_ne!(normal, pad);
        if cold_normal {
            self.b.set_cold(normal);
        }
        self.b.invoke(callee, args, returns, (normal, &[]), (pad, &[]));
        self.b.switch_to_block(normal);
    }

    pub fn panic_lang_item(&mut self, item: LangItem, args: &[Value], span: Span) -> R<()> {
        self.panic_lang_item_unwind(item, args, span, None)
    }

    pub fn panic_lang_item_unwind(&mut self, item: LangItem, args: &[Value], span: Span, pad: Option<Block>) -> R<()> {
        let current = self.b.current_block().expect("panic inside a block");
        self.b.set_cold(current);
        let def_id = self.mcx.require_lang_item(item, span);
        let instance = Instance::mono(self.tcx, def_id);
        let func = self.mcx.get_func(instance)?;
        let param_len = self.mcx.module.func(func).sig.params.len();
        if param_len != args.len() {
            return unsupported(format!("panic lang item {item:?} with {param_len} parameters"));
        }
        if param_len <= 4 {
            let mut param_tys = [Type::I64; 4];
            for (index, param) in self.mcx.module.func(func).sig.params.iter().enumerate() {
                param_tys[index] = param.ty;
            }
            let mut converted = [Value::new(0); 4];
            for (index, &arg) in args.iter().enumerate() {
                converted[index] = self.convert_int_or_bits(arg, param_tys[index])?;
            }
            let ret_empty = self.mcx.module.func(func).sig.returns.is_empty();
            let returns_heap = if ret_empty {
                None
            } else {
                Some(self.mcx.module.func(func).sig.return_types())
            };
            let returns: &[Type] = returns_heap.as_deref().unwrap_or(&[]);
            match pad {
                Some(pad) => {
                    self.invoke_exclusive(nanorust_ir::Callee::Direct(func), &converted[..param_len], returns, pad, true);
                }
                None => {
                    self.b.call(func, &converted[..param_len], returns);
                }
            }
        } else if param_len <= 16 {
            let mut param_tys = [Type::I64; 16];
            for (index, param) in self.mcx.module.func(func).sig.params.iter().enumerate() {
                param_tys[index] = param.ty;
            }
            let mut converted = [Value::new(0); 16];
            for (index, &arg) in args.iter().enumerate() {
                converted[index] = self.convert_int_or_bits(arg, param_tys[index])?;
            }
            let ret_empty = self.mcx.module.func(func).sig.returns.is_empty();
            let returns_heap = if ret_empty {
                None
            } else {
                Some(self.mcx.module.func(func).sig.return_types())
            };
            let returns: &[Type] = returns_heap.as_deref().unwrap_or(&[]);
            match pad {
                Some(pad) => {
                    self.invoke_exclusive(nanorust_ir::Callee::Direct(func), &converted[..param_len], returns, pad, true);
                }
                None => {
                    self.b.call(func, &converted[..param_len], returns);
                }
            }
        } else {
            let mut converted = std::mem::take(&mut self.call_args);
            converted.clear();
            converted.reserve(param_len);
            for (index, &arg) in args.iter().enumerate() {
                let ty = self.mcx.module.func(func).sig.params[index].ty;
                match self.convert_int_or_bits(arg, ty) {
                    Ok(v) => converted.push(v),
                    Err(e) => {
                        self.call_args = converted;
                        return Err(e);
                    }
                }
            }
            let ret_empty = self.mcx.module.func(func).sig.returns.is_empty();
            let returns_heap = if ret_empty {
                None
            } else {
                Some(self.mcx.module.func(func).sig.return_types())
            };
            let returns: &[Type] = returns_heap.as_deref().unwrap_or(&[]);
            match pad {
                Some(pad) => {
                    self.invoke_exclusive(nanorust_ir::Callee::Direct(func), &converted, returns, pad, true);
                }
                None => {
                    self.b.call(func, &converted, returns);
                }
            }
            self.call_args = converted;
        }
        self.b.trap();
        Ok(())
    }

    pub fn panic_nounwind(&mut self, message: &str, span: Span) -> R<()> {
        let alloc_id = self
            .tcx
            .allocate_bytes_dedup(message.as_bytes(), rustc_const_eval::interpret::CTFE_ALLOC_SALT);
        let data = crate::constant::data_for_alloc(self.mcx, alloc_id, rustc_hir::Mutability::Not)?;
        let pointer = self.b.data_addr(data, 0);
        let len = self.b.iconst(Type::I64, message.len() as u128);
        self.panic_lang_item(LangItem::PanicNounwind, &[pointer, len], span)
    }

    pub fn convert_int_or_bits(&mut self, value: Value, ty: Type) -> R<Value> {
        let from = self.b.body.value_type(value);
        if from.is_int() && ty.is_int() {
            self.convert_int(value, ty, false)
        } else {
            self.convert(value, ty)
        }
    }

    pub fn resolve_unwind_pad(&mut self) -> R<Option<Block>> {
        let Some((action, span)) = self.pending_unwind else {
            return Ok(None);
        };
        self.unwind_pad(action, span)
    }

    pub fn unwind_pad(&mut self, action: UnwindAction, span: Span) -> R<Option<Block>> {
        if !self.mcx.unwind {
            return Ok(None);
        }
        match action {
            UnwindAction::Continue | UnwindAction::Unreachable => Ok(None),
            UnwindAction::Cleanup(bb) => {
                if self.empty_cleanup.get(bb.index()).copied().unwrap_or(false) {
                    return Ok(None);
                }
                if let Some(pad) = self.pads[bb.index()] {
                    return Ok(Some(pad));
                }
                let saved = self.b.current_block();
                let pad = self.b.create_block();
                let exception = self.b.append_block_param(pad, Type::Ptr);
                self.b.set_cold(pad);
                self.b.switch_to_block(pad);
                let var = self.exception_var();
                self.b.def_var(var, exception);
                let target = self.block(bb);
                self.b.jump(target, &[]);
                self.pads[bb.index()] = Some(pad);
                if let Some(saved) = saved {
                    self.b.switch_to_block(saved);
                }
                Ok(Some(pad))
            }
            UnwindAction::Terminate(reason) => {
                let def_id = self.mcx.require_lang_item(reason.lang_item(), span);
                let needs_span = self.mcx.requires_caller_location(ty::InstanceKind::Item(def_id));
                let tag = match reason {
                    UnwindTerminateReason::Abi => 0u8,
                    UnwindTerminateReason::InCleanup => 1u8,
                };
                let key = (tag, needs_span.then_some(span));
                if let Some(&(_, pad)) = self.terminate_pads.iter().find(|&&(k, _)| k == key) {
                    return Ok(Some(pad));
                }
                let saved = self.b.current_block();
                let pad = self.b.create_block();
                self.b.append_block_param(pad, Type::Ptr);
                self.b.set_cold(pad);
                self.b.switch_to_block(pad);
                self.panic_lang_item(reason.lang_item(), &[], span)?;
                self.terminate_pads.push((key, pad));
                if let Some(saved) = saved {
                    self.b.switch_to_block(saved);
                }
                Ok(Some(pad))
            }
        }
    }

    fn exception_var(&mut self) -> Variable {
        if let Some(var) = self.exception {
            return var;
        }
        let var = self.b.declare_var(Type::Ptr);
        self.exception = Some(var);
        var
    }

    fn lower_terminator(&mut self, data: &'tcx BasicBlockData<'tcx>) -> R<()> {
        let terminator = data.terminator();
        let source_info = terminator.source_info;
        self.pending_unwind = match &terminator.kind {
            TerminatorKind::Call { unwind, .. } | TerminatorKind::Drop { unwind, .. } => Some((*unwind, source_info.span)),
            _ => None,
        };
        let result = self.lower_terminator_kind(data, terminator, source_info);
        self.pending_unwind = None;
        result
    }

    fn lower_terminator_kind(
        &mut self,
        data: &'tcx BasicBlockData<'tcx>,
        terminator: &'tcx Terminator<'tcx>,
        source_info: SourceInfo,
    ) -> R<()> {
        match &terminator.kind {
            TerminatorKind::Goto { target, .. } => {
                let block = self.block(*target);
                self.b.jump(block, &[]);
                Ok(())
            }
            TerminatorKind::Return => crate::abi::lower_return(self),
            TerminatorKind::Assert {
                cond,
                expected,
                msg,
                target,
                unwind,
            } => {
                let target = self.block(*target);
                if (!self.tcx.sess.overflow_checks() && msg.is_optional_overflow_check()) || assert_always_succeeds(self, cond, *expected) {
                    self.b.jump(target, &[]);
                    return Ok(());
                }
                let cond = self.lower_operand(cond)?.load_scalar(self)?;
                if self.const_u64(cond) == Some(u64::from(*expected)) {
                    self.b.jump(target, &[]);
                    return Ok(());
                }
                let failure = self.b.create_block();
                self.b.set_cold(failure);
                if *expected {
                    self.b.brif(cond, target, &[], failure, &[]);
                } else {
                    self.b.brif(cond, failure, &[], target, &[]);
                }
                let span = source_info.span;
                let ignores_unwind = assert_ignores_unwind();
                self.b.switch_to_block(failure);
                match &**msg {
                    AssertKind::BoundsCheck { len, index } => {
                        let pad = if ignores_unwind { None } else { self.unwind_pad(*unwind, span)? };
                        let len = self.lower_operand(len)?.load_scalar(self)?;
                        let index = self.lower_operand(index)?.load_scalar(self)?;
                        let location = self.caller_location(source_info)?.load_scalar(self)?;
                        self.panic_lang_item_unwind(LangItem::PanicBoundsCheck, &[index, len, location], span, pad)
                    }
                    AssertKind::MisalignedPointerDereference { required, found } => {
                        let required = self.lower_operand(required)?.load_scalar(self)?;
                        let found = self.lower_operand(found)?.load_scalar(self)?;
                        let location = self.caller_location(source_info)?.load_scalar(self)?;
                        self.panic_lang_item(LangItem::PanicMisalignedPointerDereference, &[required, found, location], span)
                    }
                    AssertKind::NullPointerDereference => {
                        let location = self.caller_location(source_info)?.load_scalar(self)?;
                        self.panic_lang_item(LangItem::PanicNullPointerDereference, &[location], span)
                    }
                    AssertKind::InvalidEnumConstruction(source) => {
                        let pad = if ignores_unwind { None } else { self.unwind_pad(*unwind, span)? };
                        let source = self.lower_operand(source)?.load_scalar(self)?;
                        let location = self.caller_location(source_info)?.load_scalar(self)?;
                        self.panic_lang_item_unwind(LangItem::PanicInvalidEnumConstruction, &[source, location], span, pad)
                    }
                    other => {
                        let pad = if ignores_unwind { None } else { self.unwind_pad(*unwind, span)? };
                        let location = self.caller_location(source_info)?.load_scalar(self)?;
                        self.panic_lang_item_unwind(other.panic_function(), &[location], span, pad)
                    }
                }
            }
            TerminatorKind::SwitchInt { discr, targets } => {
                if let Some((bits, targets)) = const_mono_switchint(self, data) {
                    let target = self.block(targets.target_for_value(bits));
                    self.b.jump(target, &[]);
                    return Ok(());
                }
                let discr_value = self.lower_operand(discr)?;
                let is_bool = discr_value.layout.ty == self.tcx.types.bool;
                let discr = discr_value.load_scalar(self)?;
                let discr = if self.b.body.value_type(discr) == Type::Ptr {
                    self.convert(discr, Type::I64)?
                } else {
                    discr
                };
                let ty = self.b.body.value_type(discr);
                if ty != Type::I128
                    && let Some(bits) = self.const_u64(discr)
                {
                    let target = self.block(targets.target_for_value(u128::from(bits) & ty.mask()));
                    self.b.jump(target, &[]);
                    return Ok(());
                }
                let otherwise = self.block(targets.otherwise());
                let mut iter = targets.iter();
                if let Some((value, bb)) = iter.next() {
                    if let Some((second_value, second_bb)) = iter.next() {
                        let mut cases = std::mem::take(&mut self.switch_cases);
                        cases.clear();
                        let mask = ty.mask();
                        cases.push((value & mask, self.block(bb)));
                        cases.push((second_value & mask, self.block(second_bb)));
                        for (val, target_bb) in iter {
                            cases.push((val & mask, self.block(target_bb)));
                        }
                        if ty == Type::I128 {
                            for &(val, block) in &cases {
                                let constant = self.b.iconst(ty, val);
                                let equal = self.b.icmp(IntCC::Eq, discr, constant);
                                let next = self.b.create_block();
                                self.b.brif(equal, block, &[], next, &[]);
                                self.b.switch_to_block(next);
                            }
                            self.b.jump(otherwise, &[]);
                        } else {
                            self.b.switch(discr, &cases, otherwise);
                        }
                        self.switch_cases = cases;
                        return Ok(());
                    }
                    let block = self.block(bb);
                    if value == 0 {
                        self.b.brif(discr, otherwise, &[], block, &[]);
                    } else if value == 1 && is_bool {
                        self.b.brif(discr, block, &[], otherwise, &[]);
                    } else {
                        let constant = self.b.iconst(ty, value & ty.mask());
                        let equal = self.b.icmp(IntCC::Eq, discr, constant);
                        self.b.brif(equal, block, &[], otherwise, &[]);
                    }
                    return Ok(());
                }
                self.b.jump(otherwise, &[]);
                Ok(())
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                fn_span,
                ..
            } => {
                let info = SourceInfo {
                    span: *fn_span,
                    ..source_info
                };
                let target = target.map(|bb| self.block(bb));
                let fn_ty = self.monomorphize(func.ty(self.mir, self.tcx));
                if let ty::FnDef(def_id, _) = *fn_ty.kind() {
                    let item = self.tcx.item_name(def_id);
                    let name = item.as_str();
                    if (name == "simd_imax" || name == "simd_imin")
                        && self.tcx.crate_name(def_id.krate).as_str() == "core"
                        && crate::simd::lower_simd_imax_imin(self, name == "simd_imax", args, *destination)?
                    {
                        match target {
                            Some(block) => self.b.jump(block, &[]),
                            None => self.b.unreachable(),
                        }
                        return Ok(());
                    }
                }
                crate::abi::lower_call(self, info, func, args, *destination, target)
            }
            TerminatorKind::TailCall { func, args, fn_span } => {
                let info = SourceInfo {
                    span: *fn_span,
                    ..source_info
                };
                crate::abi::lower_tail_call(self, info, func, args)
            }
            TerminatorKind::Drop { place, target, .. } => {
                let noop = if place.projection.is_empty() {
                    !self.mcx.type_needs_drop(self.locals[place.local].layout.ty)
                } else {
                    place_is_noop_drop(self, *place)
                };
                if noop {
                    let target = self.block(*target);
                    self.b.jump(target, &[]);
                    return Ok(());
                }
                let place = self.lower_place(*place)?;
                let target = self.block(*target);
                crate::abi::lower_drop(self, source_info, place, target)
            }
            TerminatorKind::Unreachable => {
                let current = self.b.current_block().expect("terminator inside a block");
                self.b.set_cold(current);
                self.b.unreachable();
                Ok(())
            }
            TerminatorKind::UnwindResume => {
                let current = self.b.current_block().expect("terminator inside a block");
                self.b.set_cold(current);
                if !self.mcx.unwind {
                    self.b.trap();
                    return Ok(());
                }
                let var = self.exception_var();
                let exception = self.b.use_var(var);
                let resume = self.mcx.lib_func("_Unwind_Resume", &[Type::Ptr], &[])?;
                self.b.call(resume, &[exception], &[]);
                self.b.trap();
                Ok(())
            }
            TerminatorKind::UnwindTerminate(reason) => self.panic_lang_item(reason.lang_item(), &[], source_info.span),
            TerminatorKind::InlineAsm {
                template,
                operands,
                options,
                targets,
                ..
            } => crate::asm::lower_inline_asm(self, template, operands, *options, targets),
            other => unsupported(format!("terminator {other:?}")),
        }
    }

    pub fn fn_abi_of_instance(&self, instance: Instance<'tcx>, extra: &'tcx ty::List<Ty<'tcx>>) -> &'tcx FnAbi<'tcx, Ty<'tcx>> {
        self.mcx.fn_abi_extra(instance, extra)
    }

    pub fn fn_abi_of_fn_ptr(&self, sig: ty::PolyFnSig<'tcx>, extra: &'tcx ty::List<Ty<'tcx>>) -> &'tcx FnAbi<'tcx, Ty<'tcx>> {
        self.mcx.fn_abi_of_fn_ptr(sig, extra)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SlotKind {
    Default,
    AliasReturn,
    Shared(usize),
}

#[derive(Default)]
pub struct StackSlotPlan {
    pub locals: Vec<SlotKind>,
    pub shared: Vec<(u64, u64)>,
}

const SLOT_COALESCE_MIN_BYTES: u64 = 16;
const SLOT_COLOR_MIN_BYTES: u64 = 16;
const SLOT_CANDIDATES_MAX: usize = 256;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct BitSet256([u64; 4]);

impl BitSet256 {
    #[inline]
    fn set(&mut self, idx: usize) {
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    fn clear(&mut self, idx: usize) {
        self.0[idx >> 6] &= !(1u64 << (idx & 63));
    }

    #[inline]
    fn get(&self, idx: usize) -> bool {
        (self.0[idx >> 6] & (1u64 << (idx & 63))) != 0
    }

    #[inline]
    fn or_assign(&mut self, other: BitSet256) -> bool {
        let mut changed = false;
        for i in 0..4 {
            let next = self.0[i] | other.0[i];
            if next != self.0[i] {
                self.0[i] = next;
                changed = true;
            }
        }
        changed
    }

    #[inline]
    fn intersects(&self, other: BitSet256) -> bool {
        ((self.0[0] & other.0[0]) | (self.0[1] & other.0[1]) | (self.0[2] & other.0[2]) | (self.0[3] & other.0[3])) != 0
    }

    #[inline]
    fn union(self, other: BitSet256) -> BitSet256 {
        BitSet256([
            self.0[0] | other.0[0],
            self.0[1] | other.0[1],
            self.0[2] | other.0[2],
            self.0[3] | other.0[3],
        ])
    }

    #[inline]
    fn and_not(self, other: BitSet256) -> BitSet256 {
        BitSet256([
            self.0[0] & !other.0[0],
            self.0[1] & !other.0[1],
            self.0[2] & !other.0[2],
            self.0[3] & !other.0[3],
        ])
    }

    #[inline]
    fn is_empty(&self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline]
    fn for_each_bit(self, mut f: impl FnMut(usize)) {
        for (w, &word) in self.0.iter().enumerate() {
            let mut mask = word;
            while mask != 0 {
                let bit = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                f((w << 6) + bit);
            }
        }
    }
}

#[inline]
fn place_is_deref(place: Place<'_>) -> bool {
    place.projection.first() == Some(&PlaceElem::Deref)
}

fn add_place_index_reads(place: Place<'_>, cand_of: &[u16], bits: &mut BitSet256) {
    for elem in place.projection {
        if let PlaceElem::Index(idx_local) = elem {
            let ic = cand_of[idx_local.index()];
            if ic != u16::MAX {
                bits.set(usize::from(ic));
            }
        }
    }
}

fn add_place_reads(place: Place<'_>, cand_of: &[u16], bits: &mut BitSet256) {
    let c = cand_of[place.local.index()];
    if c != u16::MAX {
        bits.set(usize::from(c));
    }
    add_place_index_reads(place, cand_of, bits);
}

fn add_operand_reads(operand: &Operand<'_>, cand_of: &[u16], bits: &mut BitSet256) {
    if let Operand::Copy(place) | Operand::Move(place) = operand {
        add_place_reads(*place, cand_of, bits);
    }
}

fn add_rvalue_reads(rvalue: &Rvalue<'_>, cand_of: &[u16], bits: &mut BitSet256) {
    match rvalue {
        Rvalue::Use(op, _) | Rvalue::Repeat(op, _) | Rvalue::Cast(_, op, _) | Rvalue::UnaryOp(_, op) | Rvalue::WrapUnsafeBinder(op, _) => {
            add_operand_reads(op, cand_of, bits)
        }
        Rvalue::Ref(_, _, p) | Rvalue::RawPtr(_, p) | Rvalue::Reborrow(_, _, p) | Rvalue::Discriminant(p) | Rvalue::CopyForDeref(p) => {
            add_place_reads(*p, cand_of, bits)
        }
        Rvalue::BinaryOp(_, ops) => {
            add_operand_reads(&ops.0, cand_of, bits);
            add_operand_reads(&ops.1, cand_of, bits);
        }
        Rvalue::Aggregate(_, ops) => {
            for op in ops {
                add_operand_reads(op, cand_of, bits);
            }
        }
        Rvalue::ThreadLocalRef(_) => {}
    }
}

fn classify_whole_copy(place: Place<'_>, rvalue: &Rvalue<'_>, cand_of: &[u16]) -> Option<(usize, usize)> {
    if !place.projection.is_empty() {
        return None;
    }
    let dc = cand_of[place.local.index()];
    if dc == u16::MAX {
        return None;
    }
    let op = match rvalue {
        Rvalue::Use(op, _) => op,
        Rvalue::Cast(CastKind::Transmute | CastKind::Subtype, op, _) => op,
        _ => return None,
    };
    let (Operand::Copy(src) | Operand::Move(src)) = op else {
        return None;
    };
    if !src.projection.is_empty() || place.local == src.local {
        return None;
    }
    let sc = cand_of[src.local.index()];
    if sc == u16::MAX {
        return None;
    }
    Some((usize::from(dc), usize::from(sc)))
}

struct TermEffects {
    reads: BitSet256,
    defs: BitSet256,
    call_norm_kill: Option<usize>,
    is_noop_cfg: bool,
}

fn term_effects(term: &Terminator<'_>, cand_of: &[u16]) -> TermEffects {
    let mut reads = BitSet256::default();
    let mut defs = BitSet256::default();
    let mut call_norm_kill = None;
    let mut is_noop_cfg = false;
    match &term.kind {
        TerminatorKind::Goto { .. }
        | TerminatorKind::Unreachable
        | TerminatorKind::UnwindResume
        | TerminatorKind::UnwindTerminate(_)
        | TerminatorKind::FalseEdge { .. }
        | TerminatorKind::FalseUnwind { .. } => {
            is_noop_cfg = true;
        }
        TerminatorKind::Return => {
            let c = cand_of[RETURN_PLACE.index()];
            if c != u16::MAX {
                reads.set(usize::from(c));
            }
        }
        TerminatorKind::SwitchInt { discr, .. } => {
            add_operand_reads(discr, cand_of, &mut reads);
        }
        TerminatorKind::Drop { place, .. } => {
            add_place_reads(*place, cand_of, &mut reads);
            if !place_is_deref(*place) {
                let c = cand_of[place.local.index()];
                if c != u16::MAX {
                    defs.set(usize::from(c));
                }
            }
        }
        TerminatorKind::Call {
            func, args, destination, ..
        } => {
            add_operand_reads(func, cand_of, &mut reads);
            for arg in args {
                add_operand_reads(&arg.node, cand_of, &mut reads);
                if let Operand::Move(p) = &arg.node
                    && !place_is_deref(*p)
                {
                    let c = cand_of[p.local.index()];
                    if c != u16::MAX {
                        defs.set(usize::from(c));
                    }
                }
            }
            add_place_index_reads(*destination, cand_of, &mut reads);
            if destination.projection.is_empty() {
                let dc = cand_of[destination.local.index()];
                if dc != u16::MAX {
                    let d = usize::from(dc);
                    defs.set(d);
                    call_norm_kill = Some(d);
                }
            } else if place_is_deref(*destination) {
                add_place_reads(*destination, cand_of, &mut reads);
            } else {
                add_place_reads(*destination, cand_of, &mut reads);
                let dc = cand_of[destination.local.index()];
                if dc != u16::MAX {
                    defs.set(usize::from(dc));
                }
            }
        }
        TerminatorKind::TailCall { func, args, .. } => {
            add_operand_reads(func, cand_of, &mut reads);
            for arg in args {
                add_operand_reads(&arg.node, cand_of, &mut reads);
                if let Operand::Move(p) = &arg.node
                    && !place_is_deref(*p)
                {
                    let c = cand_of[p.local.index()];
                    if c != u16::MAX {
                        defs.set(usize::from(c));
                    }
                }
            }
            let rc = cand_of[RETURN_PLACE.index()];
            if rc != u16::MAX {
                defs.set(usize::from(rc));
            }
        }
        TerminatorKind::Assert { cond, .. } => {
            add_operand_reads(cond, cand_of, &mut reads);
        }
        TerminatorKind::InlineAsm { operands, .. } => {
            for op in operands {
                match op {
                    mir::InlineAsmOperand::In { value, .. } => {
                        add_operand_reads(value, cand_of, &mut reads);
                    }
                    mir::InlineAsmOperand::Out { place: Some(place), .. } => {
                        add_place_reads(*place, cand_of, &mut reads);
                        if !place_is_deref(*place) {
                            let c = cand_of[place.local.index()];
                            if c != u16::MAX {
                                defs.set(usize::from(c));
                            }
                        }
                    }
                    mir::InlineAsmOperand::InOut { in_value, out_place, .. } => {
                        add_operand_reads(in_value, cand_of, &mut reads);
                        if let Some(place) = out_place {
                            add_place_reads(*place, cand_of, &mut reads);
                            if !place_is_deref(*place) {
                                let c = cand_of[place.local.index()];
                                if c != u16::MAX {
                                    defs.set(usize::from(c));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        TerminatorKind::Yield { value, resume_arg, .. } => {
            add_operand_reads(value, cand_of, &mut reads);
            add_place_reads(*resume_arg, cand_of, &mut reads);
            if !place_is_deref(*resume_arg) {
                let c = cand_of[resume_arg.local.index()];
                if c != u16::MAX {
                    defs.set(usize::from(c));
                }
            }
        }
        TerminatorKind::CoroutineDrop => {}
    }
    TermEffects {
        reads,
        defs,
        call_norm_kill,
        is_noop_cfg,
    }
}

fn stmt_effects(stmt: &Statement<'_>, cand_of: &[u16]) -> (BitSet256, BitSet256, Option<usize>, Option<(usize, usize)>, bool) {
    let mut reads = BitSet256::default();
    let mut defs = BitSet256::default();
    match &stmt.kind {
        StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
            let c = cand_of[l.index()];
            let kill = if c != u16::MAX { Some(usize::from(c)) } else { None };
            (reads, defs, kill, None, true)
        }
        StatementKind::ConstEvalCounter
        | StatementKind::Nop
        | StatementKind::FakeRead(..)
        | StatementKind::PlaceMention(..)
        | StatementKind::BackwardIncompatibleDropHint { .. }
        | StatementKind::AscribeUserType(..)
        | StatementKind::Coverage(..) => (reads, defs, None, None, true),
        StatementKind::Assign(assign) => {
            let (place, rvalue) = &**assign;
            if let Some((dc, sc)) = classify_whole_copy(*place, rvalue, cand_of) {
                reads.set(sc);
                defs.set(dc);
                return (reads, defs, Some(dc), Some((dc, sc)), false);
            }
            add_rvalue_reads(rvalue, cand_of, &mut reads);
            add_place_index_reads(*place, cand_of, &mut reads);
            let mut full_def = None;
            if place.projection.is_empty() {
                let dc = cand_of[place.local.index()];
                if dc != u16::MAX {
                    let d = usize::from(dc);
                    defs.set(d);
                    full_def = Some(d);
                }
            } else if place_is_deref(*place) {
                add_place_reads(*place, cand_of, &mut reads);
            } else {
                add_place_reads(*place, cand_of, &mut reads);
                let dc = cand_of[place.local.index()];
                if dc != u16::MAX {
                    defs.set(usize::from(dc));
                }
            }
            (reads, defs, full_def, None, false)
        }
        StatementKind::SetDiscriminant { place, .. } => {
            add_place_reads(**place, cand_of, &mut reads);
            if !place_is_deref(**place) {
                let c = cand_of[place.local.index()];
                if c != u16::MAX {
                    defs.set(usize::from(c));
                }
            }
            (reads, defs, None, None, false)
        }
        StatementKind::Intrinsic(intr) => {
            if let NonDivergingIntrinsic::CopyNonOverlapping(mir::CopyNonOverlapping { src, dst, count }) = &**intr {
                add_operand_reads(src, cand_of, &mut reads);
                add_operand_reads(dst, cand_of, &mut reads);
                add_operand_reads(count, cand_of, &mut reads);
            }
            (reads, defs, None, None, false)
        }
    }
}

fn stmt_borrow_change(stmt: &Statement<'_>, cand_of: &[u16], has_storage_live: &[bool]) -> (Option<usize>, Option<usize>) {
    match &stmt.kind {
        StatementKind::StorageDead(l) => {
            let c = cand_of[l.index()];
            if c != u16::MAX && has_storage_live[usize::from(c)] {
                (None, Some(usize::from(c)))
            } else {
                (None, None)
            }
        }
        StatementKind::Assign(assign) => match &assign.1 {
            Rvalue::Ref(_, _, p) | Rvalue::RawPtr(_, p) | Rvalue::Reborrow(_, _, p) if !place_is_deref(*p) => {
                let c = cand_of[p.local.index()];
                if c != u16::MAX {
                    (Some(usize::from(c)), None)
                } else {
                    (None, None)
                }
            }
            _ => (None, None),
        },
        _ => (None, None),
    }
}

fn add_interference_edges(interfere: &mut [BitSet256], u: usize, mut mask: BitSet256) {
    mask.clear(u);
    let new_bits = mask.and_not(interfere[u]);
    if new_bits.is_empty() {
        return;
    }
    interfere[u].or_assign(new_bits);
    new_bits.for_each_bit(|v| {
        interfere[v].set(u);
    });
}

fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

#[derive(Default)]
pub struct SlotPlanScratch {
    pub plan: StackSlotPlan,
    cands: Vec<Local>,
    cand_of: Vec<u16>,
    bb_uses: Vec<BitSet256>,
    has_storage_live: Vec<bool>,
    copies: Vec<(usize, usize)>,
    succ_offsets: Vec<u32>,
    succ_data: Vec<usize>,
    parent: Vec<usize>,
    class_count: Vec<u16>,
    class_size: Vec<u64>,
    class_align: Vec<u64>,
    class_is_ret: Vec<bool>,
    class_members_bits: Vec<BitSet256>,
    borrow_gen: Vec<BitSet256>,
    borrow_kill: Vec<BitSet256>,
    borrow_in: Vec<BitSet256>,
    borrow_out: Vec<BitSet256>,
    val_use: Vec<BitSet256>,
    val_kill: Vec<BitSet256>,
    term_reads: Vec<BitSet256>,
    term_call_norm: Vec<(u16, u32, u32)>,
    val_live_in: Vec<BitSet256>,
    val_live_out: Vec<BitSet256>,
    copy_interfere: Vec<BitSet256>,
    borrow_before: Vec<BitSet256>,
    borrow_after: Vec<BitSet256>,
    block_gen: Vec<BitSet256>,
    block_kill: Vec<BitSet256>,
    live_in: Vec<BitSet256>,
    live_out: Vec<BitSet256>,
    cand_root: Vec<usize>,
    colorable: Vec<usize>,
    root_slot: Vec<SlotKind>,
    color_idx: Vec<usize>,
    cand_to_color: Vec<u16>,
    interfere: Vec<BitSet256>,
    order: Vec<usize>,
    color_members: Vec<BitSet256>,
    color_group: Vec<usize>,
    pred_offsets: Vec<u32>,
    pred_data: Vec<usize>,
    dirty: Vec<u8>,
    bb_has_storage: Vec<u8>,
}

fn plan_stack_slots<'tcx>(
    fx: &FunctionCx<'_, 'tcx>,
    layouts: &IndexVec<Local, TyAndLayout<'tcx>>,
    needs_addr: &IndexVec<Local, bool>,
    local_used: &[bool],
    reachable: &[bool],
    rpo: &[BasicBlock],
    s: &mut SlotPlanScratch,
) {
    s.plan.locals.clear();
    s.plan.shared.clear();
    let local_count = fx.mir.local_decls.len();
    s.cands.clear();
    let mut total_cand_bytes = 0u64;
    if matches!(fx.fn_abi.ret.mode, rustc_target::callconv::PassMode::Indirect { .. }) {
        let layout = layouts[RETURN_PLACE];
        if !layout.is_unsized() && layout.size.bytes() >= SLOT_COALESCE_MIN_BYTES {
            total_cand_bytes = total_cand_bytes.saturating_add(layout.size.bytes());
            s.cands.push(RETURN_PLACE);
        }
    }
    for local in fx.mir.vars_and_temps_iter() {
        if !local_used[local.index()] || !needs_addr[local] {
            continue;
        }
        if fx.const_locals.get(local.index()).copied().flatten().is_some() {
            continue;
        }
        let layout = layouts[local];
        if layout.is_zst() || layout.is_unsized() || layout.size.bytes() < SLOT_COALESCE_MIN_BYTES {
            continue;
        }
        total_cand_bytes = total_cand_bytes.saturating_add(layout.size.bytes());
        s.cands.push(local);
    }
    if s.cands.len() < 2 || (fx.mcx.fast_debug && total_cand_bytes < 8192) {
        return;
    }
    if s.cands.len() > SLOT_CANDIDATES_MAX {
        s.cands.sort_by(|&a, &b| {
            layouts[b]
                .size
                .bytes()
                .cmp(&layouts[a].size.bytes())
                .then_with(|| a.index().cmp(&b.index()))
        });
        s.cands.truncate(SLOT_CANDIDATES_MAX);
        s.cands.sort_by_key(|l| l.index());
    }
    let n = s.cands.len();
    s.cand_of.clear();
    s.cand_of.resize(local_count, u16::MAX);
    for (idx, &local) in s.cands.iter().enumerate() {
        s.cand_of[local.index()] = idx as u16;
    }
    let block_count = fx.mir.basic_blocks.len();
    s.bb_uses.clear();
    s.bb_uses.resize(block_count, BitSet256::default());
    s.bb_has_storage.clear();
    s.bb_has_storage.resize(block_count, 0);
    s.has_storage_live.clear();
    s.has_storage_live.resize(n, false);
    s.copies.clear();
    for (bb, data) in fx.mir.basic_blocks.iter_enumerated() {
        let bi = bb.index();
        if !reachable[bi] {
            continue;
        }
        for stmt in &data.statements {
            match stmt.kind {
                StatementKind::StorageLive(local) => {
                    let c = s.cand_of[local.index()];
                    if c != u16::MAX {
                        s.has_storage_live[usize::from(c)] = true;
                        s.bb_has_storage[bi] = 1;
                    }
                    continue;
                }
                StatementKind::StorageDead(local) => {
                    if s.cand_of[local.index()] != u16::MAX {
                        s.bb_has_storage[bi] = 1;
                    }
                    continue;
                }
                _ => {}
            }
            let (reads, defs, _, copy_pair, is_noop) = stmt_effects(stmt, &s.cand_of);
            if !is_noop {
                s.bb_uses[bi].or_assign(reads);
                s.bb_uses[bi].or_assign(defs);
            }
            if let Some((dc, sc)) = copy_pair {
                s.copies.push((dc, sc));
            }
        }
        let term = data.terminator();
        let te = term_effects(term, &s.cand_of);
        s.bb_uses[bi].or_assign(te.reads);
        s.bb_uses[bi].or_assign(te.defs);
    }
    let mut color_cand_count = 0usize;
    if fx.mcx.fast_debug {
        for (i, &l) in s.cands.iter().enumerate() {
            if s.has_storage_live[i] && l != RETURN_PLACE && layouts[l].size.bytes() >= SLOT_COLOR_MIN_BYTES {
                color_cand_count += 1;
            }
        }
    }
    if s.copies.is_empty() && color_cand_count < 2 {
        return;
    }
    s.succ_offsets.clear();
    s.succ_offsets.reserve(block_count + 1);
    s.succ_data.clear();
    s.succ_offsets.push(0);
    for (bb, data) in fx.mir.basic_blocks.iter_enumerated() {
        let bi = bb.index();
        if reachable[bi] {
            for succ in data.terminator().successors() {
                let si_bb = succ.index();
                if reachable[si_bb] {
                    s.succ_data.push(si_bb);
                }
            }
        }
        s.succ_offsets.push(s.succ_data.len() as u32);
    }
    s.parent.clear();
    s.parent.extend(0..n);
    s.class_count.clear();
    s.class_count.resize(n, 1);
    s.class_size.clear();
    s.class_size.extend(s.cands.iter().map(|&l| layouts[l].size.bytes()));
    s.class_align.clear();
    s.class_align.extend(s.cands.iter().map(|&l| layouts[l].align.bytes()));
    s.class_is_ret.clear();
    s.class_is_ret.extend(s.cands.iter().map(|&l| l == RETURN_PLACE));
    s.class_members_bits.clear();
    s.class_members_bits.reserve(n);
    for i in 0..n {
        let mut bits = BitSet256::default();
        bits.set(i);
        s.class_members_bits.push(bits);
    }
    if !s.copies.is_empty() {
        s.borrow_gen.clear();
        s.borrow_gen.resize(block_count, BitSet256::default());
        s.borrow_kill.clear();
        s.borrow_kill.resize(block_count, BitSet256::default());
        s.val_use.clear();
        s.val_use.resize(block_count, BitSet256::default());
        s.val_kill.clear();
        s.val_kill.resize(block_count, BitSet256::default());
        s.term_reads.clear();
        s.term_reads.resize(block_count, BitSet256::default());
        s.term_call_norm.clear();
        s.term_call_norm.resize(block_count, (u16::MAX, u32::MAX, u32::MAX));
        let mut any_borrow = false;
        let use_sparse = rpo.len() >= 64;
        if use_sparse {
            s.dirty.clear();
            s.dirty.resize(block_count, 0);
        }
        for &bb in rpo {
            let bi = bb.index();
            let data = &fx.mir.basic_blocks[bb];
            let mut bgen = BitSet256::default();
            let mut bkill = BitSet256::default();
            if !s.bb_uses[bi].is_empty() || s.bb_has_storage[bi] != 0 {
                for stmt in &data.statements {
                    let (gen_c, kill_c) = stmt_borrow_change(stmt, &s.cand_of, &s.has_storage_live);
                    if let Some(c) = gen_c {
                        bgen.set(c);
                        bkill.clear(c);
                        any_borrow = true;
                    }
                    if let Some(c) = kill_c {
                        bgen.clear(c);
                        bkill.set(c);
                    }
                }
            }
            let term = data.terminator();
            if let TerminatorKind::InlineAsm { operands, .. } = &term.kind {
                for op in operands {
                    let place = match op {
                        mir::InlineAsmOperand::Out { place: Some(p), .. } | mir::InlineAsmOperand::InOut { out_place: Some(p), .. } => {
                            Some(*p)
                        }
                        _ => None,
                    };
                    if let Some(p) = place
                        && !place_is_deref(p)
                    {
                        let c = s.cand_of[p.local.index()];
                        if c != u16::MAX {
                            bgen.set(usize::from(c));
                            bkill.clear(usize::from(c));
                            any_borrow = true;
                        }
                    }
                }
            }
            s.borrow_gen[bi] = bgen;
            s.borrow_kill[bi] = bkill;
            if use_sparse && !bgen.is_empty() {
                s.dirty[bi] = 1;
            }
            if !s.bb_uses[bi].is_empty() {
                let te = term_effects(term, &s.cand_of);
                s.term_reads[bi] = te.reads;
                if let (Some(kill_d), TerminatorKind::Call { target, unwind, .. }) = (te.call_norm_kill, &term.kind) {
                    let nb = target.filter(|b| reachable[b.index()]).map_or(u32::MAX, |b| b.index() as u32);
                    let cb = match unwind {
                        UnwindAction::Cleanup(cb) if reachable[cb.index()] => cb.index() as u32,
                        _ => u32::MAX,
                    };
                    s.term_call_norm[bi] = (kill_d as u16, nb, cb);
                }
                let mut blk_use = BitSet256::default();
                let mut blk_kill = BitSet256::default();
                for stmt in data.statements.iter().rev() {
                    let (reads, _, full_kill, _, _) = stmt_effects(stmt, &s.cand_of);
                    if let Some(d) = full_kill {
                        blk_use.clear(d);
                        blk_kill.set(d);
                    }
                    blk_use.or_assign(reads);
                }
                s.val_use[bi] = blk_use;
                s.val_kill[bi] = blk_kill;
            }
        }
        s.borrow_in.clear();
        s.borrow_in.resize(block_count, BitSet256::default());
        s.borrow_out.clear();
        s.borrow_out.resize(block_count, BitSet256::default());
        if any_borrow {
            let mut changed = true;
            while changed {
                changed = false;
                for &bb in rpo {
                    let bi = bb.index();
                    if use_sparse {
                        if s.dirty[bi] == 0 {
                            continue;
                        }
                        s.dirty[bi] = 0;
                    }
                    let bin = s.borrow_in[bi];
                    let bgen = s.borrow_gen[bi];
                    let bkill = s.borrow_kill[bi];
                    let cur = BitSet256([
                        (bin.0[0] & !bkill.0[0]) | bgen.0[0],
                        (bin.0[1] & !bkill.0[1]) | bgen.0[1],
                        (bin.0[2] & !bkill.0[2]) | bgen.0[2],
                        (bin.0[3] & !bkill.0[3]) | bgen.0[3],
                    ]);
                    if cur != s.borrow_out[bi] {
                        s.borrow_out[bi] = cur;
                        let start = s.succ_offsets[bi] as usize;
                        let end = s.succ_offsets[bi + 1] as usize;
                        for idx in start..end {
                            let succ = s.succ_data[idx];
                            if s.borrow_in[succ].or_assign(cur) {
                                if use_sparse {
                                    s.dirty[succ] = 1;
                                }
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        s.val_live_in.clear();
        s.val_live_in.resize(block_count, BitSet256::default());
        s.val_live_out.clear();
        s.val_live_out.resize(block_count, BitSet256::default());
        if use_sparse {
            s.pred_offsets.clear();
            s.pred_offsets.resize(block_count + 1, 0);
            for &succ in &s.succ_data {
                s.pred_offsets[succ + 1] += 1;
            }
            for i in 1..=block_count {
                s.pred_offsets[i] += s.pred_offsets[i - 1];
            }
            s.pred_data.clear();
            s.pred_data.resize(s.succ_data.len(), 0);
            for &bb in rpo {
                let bi = bb.index();
                let start = s.succ_offsets[bi] as usize;
                let end = s.succ_offsets[bi + 1] as usize;
                for idx in start..end {
                    let succ = s.succ_data[idx];
                    let pos = s.pred_offsets[succ] as usize;
                    s.pred_data[pos] = bi;
                    s.pred_offsets[succ] += 1;
                }
            }
            for i in (1..=block_count).rev() {
                s.pred_offsets[i] = s.pred_offsets[i - 1];
            }
            s.pred_offsets[0] = 0;
            s.dirty.fill(0);
            let mut val_changed = false;
            for &bb in rpo {
                let bi = bb.index();
                if !s.val_use[bi].is_empty() || !s.term_reads[bi].is_empty() {
                    s.dirty[bi] = 1;
                    val_changed = true;
                }
            }
            while val_changed {
                val_changed = false;
                for &bb in rpo.iter().rev() {
                    let bi = bb.index();
                    if s.dirty[bi] == 0 {
                        continue;
                    }
                    s.dirty[bi] = 0;
                    let mut out = BitSet256::default();
                    let start = s.succ_offsets[bi] as usize;
                    let end = s.succ_offsets[bi + 1] as usize;
                    for idx in start..end {
                        out.or_assign(s.val_live_in[s.succ_data[idx]]);
                    }
                    s.val_live_out[bi] = out;
                    let (kill_d, nb, cb) = s.term_call_norm[bi];
                    let after_term = if kill_d != u16::MAX {
                        let mut live_before = BitSet256::default();
                        if nb != u32::MAX {
                            let mut norm = s.val_live_in[nb as usize];
                            norm.clear(usize::from(kill_d));
                            live_before.or_assign(norm);
                        }
                        if cb != u32::MAX {
                            live_before.or_assign(s.val_live_in[cb as usize]);
                        }
                        live_before
                    } else {
                        out
                    };
                    let cur = s.val_use[bi].union(after_term.union(s.term_reads[bi]).and_not(s.val_kill[bi]));
                    if cur != s.val_live_in[bi] {
                        s.val_live_in[bi] = cur;
                        let ps = s.pred_offsets[bi] as usize;
                        let pe = s.pred_offsets[bi + 1] as usize;
                        for pi in ps..pe {
                            s.dirty[s.pred_data[pi]] = 1;
                        }
                        val_changed = true;
                    }
                }
            }
        } else {
            let mut val_changed = true;
            while val_changed {
                val_changed = false;
                for &bb in rpo.iter().rev() {
                    let bi = bb.index();
                    let mut out = BitSet256::default();
                    let start = s.succ_offsets[bi] as usize;
                    let end = s.succ_offsets[bi + 1] as usize;
                    for idx in start..end {
                        out.or_assign(s.val_live_in[s.succ_data[idx]]);
                    }
                    s.val_live_out[bi] = out;
                    let (kill_d, nb, cb) = s.term_call_norm[bi];
                    let after_term = if kill_d != u16::MAX {
                        let mut live_before = BitSet256::default();
                        if nb != u32::MAX {
                            let mut norm = s.val_live_in[nb as usize];
                            norm.clear(usize::from(kill_d));
                            live_before.or_assign(norm);
                        }
                        if cb != u32::MAX {
                            live_before.or_assign(s.val_live_in[cb as usize]);
                        }
                        live_before
                    } else {
                        out
                    };
                    let cur = s.val_use[bi].union(after_term.union(s.term_reads[bi]).and_not(s.val_kill[bi]));
                    if cur != s.val_live_in[bi] {
                        s.val_live_in[bi] = cur;
                        val_changed = true;
                    }
                }
            }
        }
        s.copy_interfere.clear();
        s.copy_interfere.resize(n, BitSet256::default());
        for &bb in rpo {
            let bi = bb.index();
            let block_has_borrow = any_borrow && (!s.borrow_in[bi].is_empty() || !s.borrow_gen[bi].is_empty());
            if s.bb_uses[bi].is_empty() && !block_has_borrow {
                continue;
            }
            let data = &fx.mir.basic_blocks[bb];
            let stmt_count = data.statements.len();
            let borrow_at_term = if block_has_borrow {
                s.borrow_before.clear();
                s.borrow_after.clear();
                s.borrow_before.reserve(stmt_count);
                s.borrow_after.reserve(stmt_count);
                let mut cur_borrow = s.borrow_in[bi];
                for stmt in &data.statements {
                    s.borrow_before.push(cur_borrow);
                    let (gen_c, kill_c) = stmt_borrow_change(stmt, &s.cand_of, &s.has_storage_live);
                    if let Some(c) = gen_c {
                        cur_borrow.set(c);
                    }
                    if let Some(c) = kill_c {
                        cur_borrow.clear(c);
                    }
                    s.borrow_after.push(cur_borrow);
                }
                cur_borrow
            } else {
                BitSet256::default()
            };
            let term = data.terminator();
            let te = term_effects(term, &s.cand_of);
            let t_reads = te.reads;
            let out = s.val_live_out[bi];
            if !te.is_noop_cfg {
                let all_live = out.union(te.reads).union(te.defs).union(borrow_at_term);
                te.defs.for_each_bit(|d| add_interference_edges(&mut s.copy_interfere, d, all_live));
                borrow_at_term.for_each_bit(|b| add_interference_edges(&mut s.copy_interfere, b, all_live));
            }
            let (kill_d, nb, cb) = s.term_call_norm[bi];
            let mut cur_val = if kill_d != u16::MAX {
                let mut live_before = BitSet256::default();
                if nb != u32::MAX {
                    let mut norm = s.val_live_in[nb as usize];
                    norm.clear(usize::from(kill_d));
                    live_before.or_assign(norm);
                }
                if cb != u32::MAX {
                    live_before.or_assign(s.val_live_in[cb as usize]);
                }
                live_before
            } else {
                out
            };
            cur_val.or_assign(t_reads);
            for (si, stmt) in data.statements.iter().enumerate().rev() {
                let (reads, defs, full_kill, copy_pair, is_noop) = stmt_effects(stmt, &s.cand_of);
                if !is_noop {
                    if let Some((dc, sc)) = copy_pair {
                        let ba = if block_has_borrow {
                            s.borrow_after[si]
                        } else {
                            BitSet256::default()
                        };
                        let mut other_live = cur_val.union(ba);
                        other_live.clear(dc);
                        other_live.clear(sc);
                        add_interference_edges(&mut s.copy_interfere, dc, other_live);
                    } else {
                        let all_borrow = if block_has_borrow {
                            s.borrow_before[si].union(s.borrow_after[si])
                        } else {
                            BitSet256::default()
                        };
                        let all_live = cur_val.union(reads).union(defs).union(all_borrow);
                        defs.for_each_bit(|d| add_interference_edges(&mut s.copy_interfere, d, all_live));
                        all_borrow.for_each_bit(|b| add_interference_edges(&mut s.copy_interfere, b, all_live));
                    }
                }
                if let Some(d) = full_kill {
                    cur_val.clear(d);
                }
                cur_val.or_assign(reads);
            }
        }
        for i in 0..s.copies.len() {
            let (dc, sc) = s.copies[i];
            let rd = uf_find(&mut s.parent, dc);
            let rs = uf_find(&mut s.parent, sc);
            if rd == rs || s.class_size[rd] != s.class_size[rs] {
                continue;
            }
            if s.class_is_ret[rs] || (s.class_is_ret[rd] && s.class_align[rs] > s.class_align[rd]) {
                continue;
            }
            if s.copy_interfere[rd].intersects(s.class_members_bits[rs]) {
                continue;
            }
            s.class_count[rd] = s.class_count[rd].saturating_add(s.class_count[rs]);
            s.class_count[rs] = 0;
            let src_bits = s.class_members_bits[rs];
            let src_interfere = s.copy_interfere[rs];
            s.class_members_bits[rd].or_assign(src_bits);
            s.copy_interfere[rd].or_assign(src_interfere);
            s.class_align[rd] = s.class_align[rd].max(s.class_align[rs]);
            s.parent[rs] = rd;
        }
    }
    let mut always_live = BitSet256::default();
    for (i, &has_live) in s.has_storage_live.iter().enumerate() {
        if !has_live {
            always_live.set(i);
        }
    }
    s.cand_root.clear();
    s.cand_root.resize(n, 0);
    for i in 0..n {
        s.cand_root[i] = uf_find(&mut s.parent, i);
    }
    s.colorable.clear();
    let mut colorable_bits = BitSet256::default();
    if fx.mcx.fast_debug {
        for root in 0..n {
            if s.cand_root[root] != root || s.class_is_ret[root] || s.class_size[root] < SLOT_COLOR_MIN_BYTES {
                continue;
            }
            if s.class_members_bits[root].intersects(always_live) {
                continue;
            }
            colorable_bits.set(root);
            s.colorable.push(root);
        }
    }
    s.root_slot.clear();
    s.root_slot.resize(n, SlotKind::Default);
    for root in 0..n {
        if s.cand_root[root] != root {
            continue;
        }
        if s.class_is_ret[root] {
            if s.class_count[root] >= 2 {
                s.root_slot[root] = SlotKind::AliasReturn;
            }
            continue;
        }
        if s.class_count[root] >= 2 && !colorable_bits.get(root) {
            let group = s.plan.shared.len();
            s.plan.shared.push((s.class_size[root], s.class_align[root]));
            s.root_slot[root] = SlotKind::Shared(group);
        }
    }
    if s.colorable.len() >= 2 {
        s.color_idx.clear();
        s.color_idx.resize(n, usize::MAX);
        for (idx, &root) in s.colorable.iter().enumerate() {
            s.color_idx[root] = idx;
        }
        s.cand_to_color.clear();
        s.cand_to_color.resize(n, u16::MAX);
        for c in 0..n {
            let ci = s.color_idx[s.cand_root[c]];
            if ci != usize::MAX {
                s.cand_to_color[c] = ci as u16;
            }
        }
        s.block_gen.clear();
        s.block_gen.resize(block_count, BitSet256::default());
        s.block_kill.clear();
        s.block_kill.resize(block_count, BitSet256::default());
        s.dirty.clear();
        s.dirty.resize(block_count, 0);
        let mut changed = false;
        for &bb in rpo {
            let bi = bb.index();
            if s.bb_has_storage[bi] == 0 {
                continue;
            }
            let data = &fx.mir.basic_blocks[bb];
            let mut bgen = BitSet256::default();
            let mut kill = BitSet256::default();
            if s.bb_has_storage[bi] == 0 {
                continue;
            }
            for stmt in &data.statements {
                match stmt.kind {
                    StatementKind::StorageLive(l) => {
                        let c = s.cand_of[l.index()];
                        if c != u16::MAX && s.cand_to_color[usize::from(c)] != u16::MAX {
                            let ci = usize::from(c);
                            bgen.set(ci);
                            kill.clear(ci);
                        }
                    }
                    StatementKind::StorageDead(l) => {
                        let c = s.cand_of[l.index()];
                        if c != u16::MAX && s.cand_to_color[usize::from(c)] != u16::MAX {
                            let ci = usize::from(c);
                            bgen.clear(ci);
                            kill.set(ci);
                        }
                    }
                    _ => {}
                }
            }
            s.block_gen[bi] = bgen;
            s.block_kill[bi] = kill;
            if !bgen.is_empty() {
                s.dirty[bi] = 1;
                changed = true;
            }
        }
        s.live_in.clear();
        s.live_in.resize(block_count, BitSet256::default());
        s.live_out.clear();
        s.live_out.resize(block_count, BitSet256::default());
        while changed {
            changed = false;
            for &bb in rpo {
                let bi = bb.index();
                if s.dirty[bi] == 0 {
                    continue;
                }
                s.dirty[bi] = 0;
                let lin = s.live_in[bi];
                let bgen = s.block_gen[bi];
                let kill = s.block_kill[bi];
                let cur = BitSet256([
                    (lin.0[0] & !kill.0[0]) | bgen.0[0],
                    (lin.0[1] & !kill.0[1]) | bgen.0[1],
                    (lin.0[2] & !kill.0[2]) | bgen.0[2],
                    (lin.0[3] & !kill.0[3]) | bgen.0[3],
                ]);
                if cur != s.live_out[bi] {
                    s.live_out[bi] = cur;
                    let start = s.succ_offsets[bi] as usize;
                    let end = s.succ_offsets[bi + 1] as usize;
                    for idx in start..end {
                        let succ = s.succ_data[idx];
                        if s.live_in[succ].or_assign(cur) {
                            s.dirty[succ] = 1;
                            changed = true;
                        }
                    }
                }
            }
        }
        let k = s.colorable.len();
        s.interfere.clear();
        s.interfere.resize(k, BitSet256::default());
        let cand_to_color = &s.cand_to_color;
        let cand_root = &s.cand_root;
        let class_members_bits = &s.class_members_bits;
        let interfere = &mut s.interfere;
        for &bb in rpo {
            let bi = bb.index();
            let data = &fx.mir.basic_blocks[bb];
            let mut cur = s.live_in[bi];
            let mut active = BitSet256::default();
            cur.for_each_bit(|c| {
                let ci = cand_to_color[c];
                if ci != u16::MAX {
                    active.set(usize::from(ci));
                }
            });
            if !active.is_empty() {
                active.for_each_bit(|ci| {
                    interfere[ci].or_assign(active);
                });
            }
            for stmt in &data.statements {
                match stmt.kind {
                    StatementKind::StorageLive(l) => {
                        let c = s.cand_of[l.index()];
                        if c != u16::MAX {
                            let c = usize::from(c);
                            let ci = cand_to_color[c];
                            if ci != u16::MAX {
                                cur.set(c);
                                let ci = usize::from(ci);
                                if !active.get(ci) {
                                    active.set(ci);
                                    interfere[ci].or_assign(active);
                                    active.for_each_bit(|b| interfere[b].set(ci));
                                }
                            }
                        }
                    }
                    StatementKind::StorageDead(l) => {
                        let c = s.cand_of[l.index()];
                        if c != u16::MAX {
                            let c = usize::from(c);
                            let ci = cand_to_color[c];
                            if ci != u16::MAX {
                                cur.clear(c);
                                if !cur.intersects(class_members_bits[cand_root[c]]) {
                                    active.clear(usize::from(ci));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            let uses = s.bb_uses[bi];
            if !uses.is_empty() {
                let mut with_uses = active;
                uses.for_each_bit(|c| {
                    let ci = cand_to_color[c];
                    if ci != u16::MAX {
                        with_uses.set(usize::from(ci));
                    }
                });
                if with_uses != active {
                    with_uses.for_each_bit(|ci| {
                        interfere[ci].or_assign(with_uses);
                    });
                }
            }
        }
        s.order.clear();
        s.order.extend(0..k);
        let class_size = &s.class_size;
        let colorable = &s.colorable;
        s.order.sort_by(|&a, &b| {
            class_size[colorable[b]]
                .cmp(&class_size[colorable[a]])
                .then_with(|| colorable[a].cmp(&colorable[b]))
        });
        s.color_members.clear();
        s.color_group.clear();
        for i in 0..s.order.len() {
            let ci = s.order[i];
            let root = s.colorable[ci];
            let mut chosen = None;
            for (color, members_bits) in s.color_members.iter_mut().enumerate() {
                if !s.interfere[ci].intersects(*members_bits) {
                    members_bits.set(ci);
                    let group = s.color_group[color];
                    s.plan.shared[group].0 = s.plan.shared[group].0.max(s.class_size[root]);
                    s.plan.shared[group].1 = s.plan.shared[group].1.max(s.class_align[root]);
                    chosen = Some(group);
                    break;
                }
            }
            let group = match chosen {
                Some(group) => group,
                None => {
                    let group = s.plan.shared.len();
                    s.plan.shared.push((s.class_size[root], s.class_align[root]));
                    let mut bits = BitSet256::default();
                    bits.set(ci);
                    s.color_members.push(bits);
                    s.color_group.push(group);
                    group
                }
            };
            s.root_slot[root] = SlotKind::Shared(group);
        }
    } else if s.colorable.len() == 1 {
        let root = s.colorable[0];
        if s.class_count[root] >= 2 {
            let group = s.plan.shared.len();
            s.plan.shared.push((s.class_size[root], s.class_align[root]));
            s.root_slot[root] = SlotKind::Shared(group);
        }
    }
    s.plan.locals.resize(local_count, SlotKind::Default);
    for (idx, &local) in s.cands.iter().enumerate() {
        let kind = s.root_slot[s.cand_root[idx]];
        if kind != SlotKind::Default && local != RETURN_PLACE {
            s.plan.locals[local.index()] = kind;
        }
    }
}
