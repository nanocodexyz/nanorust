use crate::lower::{FunctionCx, R};
use crate::place::{CPlace, CValue};
use nanorust_ir::{Block, KERNEL_SOURCE, Kernel, Lowering, MemFlags, Type};
use nanorust_sim_core::{Canary, armed};
use rustc_abi::ExternAbi;
use rustc_attr_ir::AttrArgs;
use rustc_hir::def::DefKind;
use rustc_middle::mir::Operand;
use rustc_middle::ty::print::with_no_trimmed_paths;
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_middle::util::Providers;
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::{SourceFileHash, Spanned, Symbol};
use std::cell::RefCell;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};

pub const LIMB_BYTES: u64 = 8;
pub const KERNEL_ATTRIBUTE: [&str; 2] = ["nanorust", "kernel"];

type CrossCrateInlinable = for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> bool;

static RUSTC_CROSS_CRATE_INLINABLE: OnceLock<CrossCrateInlinable> = OnceLock::new();
static FOREIGN_KERNEL_WARNED: AtomicBool = AtomicBool::new(false);

thread_local! {
    static REFERENCE_HASHES: RefCell<Vec<SourceFileHash>> = const { RefCell::new(Vec::new()) };
}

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
    if tcx.sess.target.arch != rustc_target::spec::Arch::AArch64 || tcx.def_kind(def_id) != DefKind::Fn {
        return None;
    }
    let kernel = declared_kernel(tcx, def_id)?;
    if !armed(Canary::KernelSkipsSourceCheck) && !from_reference_source(tcx, def_id, kernel) {
        return None;
    }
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

fn declared_kernel(tcx: TyCtxt<'_>, def_id: DefId) -> Option<Kernel> {
    let path = KERNEL_ATTRIBUTE.map(Symbol::intern);
    let attribute = tcx.tool_attrs(def_id, &path).next()?;
    let AttrArgs::Eq { expr, .. } = &attribute.args else {
        return None;
    };
    Kernel::from_name(expr.value_as_str()?.as_str())
}

fn from_reference_source(tcx: TyCtxt<'_>, def_id: DefId, kernel: Kernel) -> bool {
    let hash = tcx.sess.source_map().lookup_source_file(tcx.def_span(def_id).lo()).src_hash;
    let reference = REFERENCE_HASHES.with_borrow_mut(|known| {
        if known.contains(&hash) {
            return true;
        }
        let matches = hash.matches(KERNEL_SOURCE);
        if matches {
            known.push(hash);
        }
        matches
    });
    if !reference && !FOREIGN_KERNEL_WARNED.swap(true, Ordering::Relaxed) {
        tcx.dcx().warn(format!(
            "nanorust: `{}` declares kernel {kernel}, but its source is not the kernel crate this backend was built with; compiling it as ordinary code",
            with_no_trimmed_paths!(tcx.def_path_str(def_id))
        ));
    }
    reference
}
