use crate::lower::{FunctionCx, R};
use crate::place::{CPlace, CValue};
use nanorust_ir::{Block, KERNEL_CRATE, Kernel, Lowering, MemFlags, Type};
use rustc_abi::ExternAbi;
use rustc_hir::def::DefKind;
use rustc_middle::mir::Operand;
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_middle::util::Providers;
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::{Spanned, Symbol};
use std::sync::OnceLock;

pub const LIMB_BYTES: u64 = 8;

type CrossCrateInlinable = for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> bool;

static RUSTC_CROSS_CRATE_INLINABLE: OnceLock<CrossCrateInlinable> = OnceLock::new();

pub fn provide(providers: &mut Providers) {
    let _ = RUSTC_CROSS_CRATE_INLINABLE.set(providers.queries.cross_crate_inlinable);
    providers.queries.cross_crate_inlinable = cross_crate_inlinable;
}

fn cross_crate_inlinable(tcx: TyCtxt<'_>, def_id: LocalDefId) -> bool {
    if kernel_of(tcx, def_id.to_def_id()).is_some() {
        return false;
    }
    let rustc = RUSTC_CROSS_CRATE_INLINABLE.get().expect("kernels::provide ran");
    rustc(tcx, def_id)
}

pub fn kernel_of(tcx: TyCtxt<'_>, def_id: DefId) -> Option<Kernel> {
    if tcx.sess.target.arch != rustc_target::spec::Arch::AArch64 || tcx.crate_name(def_id.krate).as_str() != KERNEL_CRATE {
        return None;
    }
    if tcx.def_kind(def_id) != DefKind::Fn {
        return None;
    }
    let path = tcx.def_path(def_id).to_string_no_crate_verbose();
    let kernel = Kernel::from_path(path.strip_prefix("::")?)?;
    let info = kernel.info();
    if let Lowering::Expand(expansion) = info.aarch64?
        && !expansion
            .features
            .iter()
            .all(|feature| tcx.sess.internal_target_features.contains(&Symbol::intern(feature)))
    {
        return None;
    }
    let raw = tcx.fn_sig(def_id).instantiate_identity();
    let poly = tcx.try_normalize_erasing_regions(ty::TypingEnv::fully_monomorphized(), raw).ok()?;
    let sig = tcx.instantiate_bound_regions_with_erased(poly);
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() {
        return None;
    }
    let mut operands = Vec::with_capacity(info.operands.len());
    for input in sig.inputs() {
        operands.extend(parts(tcx, *input)?);
    }
    (operands == info.operands && parts(tcx, sig.output())? == info.results).then_some(kernel)
}

fn limbs<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<usize> {
    let ty::Array(elem, len) = ty.kind() else {
        return None;
    };
    if *elem != tcx.types.u64 {
        return None;
    }
    usize::try_from(len.try_to_target_usize(tcx)?).ok()
}

fn parts<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Vec<Type>> {
    if let Some(count) = limbs(tcx, ty) {
        return Some(vec![Type::I64; count]);
    }
    if ty == tcx.types.u64 || (ty == tcx.types.usize && tcx.data_layout.pointer_size().bits() == 64) {
        return Some(vec![Type::I64]);
    }
    (ty == tcx.types.bool).then(|| vec![Type::I8])
}

pub fn lower_call<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    kernel: Kernel,
    args: &[Spanned<Operand<'tcx>>],
    dest: CPlace<'tcx>,
    target: Option<Block>,
) -> R<()> {
    let info = kernel.info();
    let flags = MemFlags::aligned(LIMB_BYTES as u32);
    let mut operands = Vec::with_capacity(info.operands.len());
    for arg in args {
        let value = fx.lower_operand(&arg.node)?;
        let Some(count) = limbs(fx.tcx, value.layout.ty) else {
            operands.push(value.load_scalar(fx)?);
            continue;
        };
        let (base, _) = value.force_stack(fx)?;
        for index in 0..count {
            let offset = i32::try_from(index as u64 * LIMB_BYTES).expect("kernel operands are small");
            operands.push(fx.b.load(Type::I64, flags, base, offset));
        }
    }
    assert_eq!(operands.len(), info.operands.len(), "kernel {kernel} operand limbs");
    let results = fx.b.kernel(kernel, &operands);
    if limbs(fx.tcx, dest.layout.ty).is_none() {
        assert_eq!(results.len(), 1, "kernel {kernel} returns one scalar");
        let layout = dest.layout;
        dest.write_cvalue(fx, CValue::by_val(results[0], layout))?;
    } else {
        let (base, _) = dest.addr()?;
        for (index, result) in results.into_iter().enumerate() {
            let offset = i32::try_from(index as u64 * LIMB_BYTES).expect("kernel results are small");
            fx.b.store(flags, result, base, offset);
        }
    }
    match target {
        Some(block) => fx.b.jump(block, &[]),
        None => fx.b.trap(),
    }
    Ok(())
}
