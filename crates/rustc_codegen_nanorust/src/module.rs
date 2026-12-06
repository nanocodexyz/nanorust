use crate::lower::{R, Unsupported, unsupported};
use nanorust_ir::{AbiParam, CallConv, Data, DataId, FuncId, Linkage, Module, ParamKind, Signature, SymbolRef, Type, Visibility};
use rustc_abi::{HasDataLayout, TargetDataLayout};
use rustc_attr_ir::Linkage as RLinkage;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir::interpret::AllocId;
use rustc_middle::mono::{MonoItem, MonoItemData, Visibility as RVisibility};
use rustc_middle::ty::layout::{FnAbiError, FnAbiOf, FnAbiOfHelpers, FnAbiRequest, HasTyCtxt, HasTypingEnv, LayoutError, LayoutOfHelpers};
use rustc_middle::ty::{self, Instance, Ty, TyCtxt};
use rustc_span::Span;
use rustc_target::callconv::FnAbi;
use rustc_target::spec::{HasTargetSpec, Target};

#[derive(Copy, Clone)]
pub struct LayoutCx<'tcx>(pub TyCtxt<'tcx>);

impl<'tcx> LayoutOfHelpers<'tcx> for LayoutCx<'tcx> {
    fn handle_layout_err(&self, err: LayoutError<'tcx>, span: Span, ty: Ty<'tcx>) -> ! {
        self.0.dcx().span_fatal(span, format!("nanorust: layout of {ty}: {err}"))
    }
}

impl<'tcx> FnAbiOfHelpers<'tcx> for LayoutCx<'tcx> {
    fn handle_fn_abi_err(&self, err: FnAbiError<'tcx>, span: Span, req: FnAbiRequest<'tcx>) -> ! {
        self.0.dcx().span_fatal(span, format!("nanorust: fn abi of {req:?}: {err:?}"))
    }
}

impl<'tcx> HasTyCtxt<'tcx> for LayoutCx<'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.0
    }
}

impl<'tcx> HasDataLayout for LayoutCx<'tcx> {
    fn data_layout(&self) -> &TargetDataLayout {
        &self.0.data_layout
    }
}

impl<'tcx> HasTypingEnv<'tcx> for LayoutCx<'tcx> {
    fn typing_env(&self) -> ty::TypingEnv<'tcx> {
        ty::TypingEnv::fully_monomorphized()
    }
}

impl<'tcx> HasTargetSpec for LayoutCx<'tcx> {
    fn target_spec(&self) -> &Target {
        &self.0.sess.target
    }
}

thread_local! {
    static QUERY_NANOS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

pub fn query<T>(run: impl FnOnce() -> T) -> T {
    if !crate::driver::components() {
        return run();
    }
    let start = std::time::Instant::now();
    let value = run();
    let spent = start.elapsed().as_nanos() as u64;
    QUERY_NANOS.with(|nanos| nanos.set(nanos.get() + spent));
    value
}

pub fn query_nanos() -> u64 {
    QUERY_NANOS.with(std::cell::Cell::get)
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum TodoItem {
    Alloc(AllocId),
    Static(DefId),
}

pub struct ModuleCx<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub lcx: LayoutCx<'tcx>,
    pub module: Module,
    pub instances: FxHashMap<Instance<'tcx>, FuncId>,
    pub names: FxHashMap<String, SymbolRef>,
    pub statics: FxHashMap<DefId, (DataId, bool)>,
    pub allocs: FxHashMap<AllocId, DataId>,
    pub todo: Vec<TodoItem>,
    pub done: FxHashSet<TodoItem>,
    pub unwind: bool,
    pub precompiled: std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
    pub local_prefix: String,
    pub verify: nanorust_ir::VerifyScratch,
    pub layouts: std::cell::RefCell<FxHashMap<Ty<'tcx>, rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>>,
    pub fn_abis: std::cell::RefCell<FxHashMap<Instance<'tcx>, &'tcx FnAbi<'tcx, Ty<'tcx>>>>,
    pub fields: std::cell::RefCell<FieldLayouts<'tcx>>,
}

pub type FieldLayouts<'tcx> = FxHashMap<(Ty<'tcx>, rustc_abi::Layout<'tcx>, usize), rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>;

pub fn map_linkage(linkage: RLinkage, visibility: RVisibility) -> R<(Linkage, Visibility)> {
    let visibility = match visibility {
        RVisibility::Default => Visibility::Default,
        RVisibility::Hidden => Visibility::Hidden,
        RVisibility::Protected => Visibility::Protected,
    };
    match linkage {
        RLinkage::External => Ok((Linkage::Export, visibility)),
        RLinkage::Internal => Ok((Linkage::Local, Visibility::Default)),
        RLinkage::WeakAny | RLinkage::WeakODR | RLinkage::LinkOnceAny | RLinkage::LinkOnceODR => Ok((Linkage::Weak, visibility)),
        other => unsupported(format!("linkage {other:?}")),
    }
}

pub fn scalar_type(tcx: TyCtxt<'_>, scalar: rustc_abi::Scalar) -> R<Type> {
    use rustc_abi::{Float, Integer, Primitive};
    match scalar.primitive() {
        Primitive::Int(integer, _) => Ok(match integer {
            Integer::I8 => Type::I8,
            Integer::I16 => Type::I16,
            Integer::I32 => Type::I32,
            Integer::I64 => Type::I64,
            Integer::I128 => Type::I128,
        }),
        Primitive::Float(Float::F32) => Ok(Type::F32),
        Primitive::Float(Float::F64) => Ok(Type::F64),
        Primitive::Float(other) => unsupported(format!("float type {other:?}")),
        Primitive::Pointer(_) => {
            if tcx.data_layout.pointer_size().bytes() != 8 {
                return unsupported("pointer width other than 64 bits");
            }
            Ok(Type::Ptr)
        }
    }
}

impl<'tcx> ModuleCx<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> ModuleCx<'tcx> {
        ModuleCx {
            tcx,
            lcx: LayoutCx(tcx),
            module: Module::new(),
            instances: FxHashMap::default(),
            names: FxHashMap::default(),
            statics: FxHashMap::default(),
            allocs: FxHashMap::default(),
            todo: Vec::new(),
            done: FxHashSet::default(),
            unwind: tcx.sess.panic_strategy().unwinds(),
            precompiled: std::collections::BTreeMap::new(),
            local_prefix: String::new(),
            verify: nanorust_ir::VerifyScratch::default(),
            layouts: std::cell::RefCell::new(FxHashMap::default()),
            fn_abis: std::cell::RefCell::new(FxHashMap::default()),
            fields: std::cell::RefCell::new(FxHashMap::default()),
        }
    }

    pub fn fn_abi(&self, instance: Instance<'tcx>) -> &'tcx FnAbi<'tcx, Ty<'tcx>> {
        if let Some(fn_abi) = self.fn_abis.borrow().get(&instance) {
            return fn_abi;
        }
        let fn_abi = query(|| self.lcx.fn_abi_of_instance(instance, ty::List::empty()));
        self.fn_abis.borrow_mut().insert(instance, fn_abi);
        fn_abi
    }

    pub fn field_layout(&self, layout: rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>, index: usize) -> rustc_abi::TyAndLayout<'tcx, Ty<'tcx>> {
        let key = (layout.ty, layout.layout, index);
        if let Some(field) = self.fields.borrow().get(&key) {
            return *field;
        }
        let field = query(|| layout.field(&self.lcx, index));
        self.fields.borrow_mut().insert(key, field);
        field
    }

    pub fn layout_of(&self, ty: Ty<'tcx>) -> rustc_abi::TyAndLayout<'tcx, Ty<'tcx>> {
        if let Some(layout) = self.layouts.borrow().get(&ty) {
            return *layout;
        }
        let layout = query(|| rustc_middle::ty::layout::LayoutOf::layout_of(&self.lcx, ty));
        self.layouts.borrow_mut().insert(ty, layout);
        layout
    }

    pub fn declare_func(&mut self, name: &str, sig: Signature, linkage: Linkage, visibility: Visibility) -> R<FuncId> {
        match self.names.get(name) {
            Some(SymbolRef::Func(existing)) => {
                let existing = *existing;
                let function = &mut self.module.funcs[existing.index()];
                if function.linkage == Linkage::Import && linkage != Linkage::Import {
                    function.linkage = linkage;
                    function.visibility = visibility;
                    function.sig = sig;
                }
                return Ok(existing);
            }
            Some(SymbolRef::Data(_)) => return unsupported(format!("symbol {name} is both a function and data")),
            None => {}
        }
        let id = self.module.declare_func(name, sig, linkage, visibility);
        self.names.insert(name.to_string(), SymbolRef::Func(id));
        Ok(id)
    }

    pub fn declare_data(&mut self, data: Data) -> R<DataId> {
        match self.names.get(&data.name) {
            Some(SymbolRef::Data(existing)) => return Ok(*existing),
            Some(SymbolRef::Func(_)) => return unsupported(format!("symbol {} is both a function and data", data.name)),
            None => {}
        }
        let name = data.name.clone();
        let id = self.module.declare_data(data);
        self.names.insert(name, SymbolRef::Data(id));
        Ok(id)
    }

    pub fn symbol_name(&self, instance: Instance<'tcx>) -> String {
        query(|| self.tcx.symbol_name(instance).name.to_string())
    }

    pub fn declare_instance(&mut self, instance: Instance<'tcx>, linkage: Linkage, visibility: Visibility) -> R<FuncId> {
        let name = self.symbol_name(instance);
        let fn_abi = self.fn_abi(instance);
        let sig = crate::abi::signature(self.tcx, fn_abi)?;
        let id = self.declare_func(&name, sig, linkage, visibility)?;
        self.instances.insert(instance, id);
        if linkage != Linkage::Import {
            let attrs = self.tcx.codegen_instance_attrs(instance.def);
            let mut bits = 0u64;
            for feature in self
                .tcx
                .sess
                .internal_target_features
                .iter()
                .copied()
                .chain(attrs.target_features.iter().map(|feature| feature.name))
            {
                bits |= feature_bit(feature.as_str());
            }
            let function = &mut self.module.funcs[id.index()];
            function.target_features = bits;
            function.inline = match attrs.inline {
                rustc_attr_ir::InlineAttr::None => nanorust_ir::InlineHint::None,
                rustc_attr_ir::InlineAttr::Hint => nanorust_ir::InlineHint::Hint,
                rustc_attr_ir::InlineAttr::Never => nanorust_ir::InlineHint::Never,
                _ => nanorust_ir::InlineHint::Always,
            };
            function.cold = attrs.flags.contains(CodegenFnAttrFlags::COLD);
        }
        Ok(id)
    }

    pub fn get_func(&mut self, instance: Instance<'tcx>) -> R<FuncId> {
        if let Some(id) = self.instances.get(&instance) {
            return Ok(*id);
        }
        self.declare_instance(instance, Linkage::Import, Visibility::Default)
    }

    pub fn lib_func(&mut self, name: &str, params: &[Type], returns: &[Type]) -> R<FuncId> {
        let sig = Signature {
            call_conv: CallConv::C,
            params: params
                .iter()
                .map(|ty| AbiParam {
                    ty: *ty,
                    kind: if ty.is_int() && ty.bits() < 32 {
                        ParamKind::Zext
                    } else {
                        ParamKind::Plain
                    },
                })
                .collect(),
            returns: returns.iter().map(|ty| AbiParam::new(*ty)).collect(),
            variadic: None,
        };
        self.declare_func(name, sig, Linkage::Import, Visibility::Default)
    }

    pub fn lower_items(&mut self, items: &[(MonoItem<'tcx>, MonoItemData)], primary: bool) -> R<()> {
        let tcx = self.tcx;
        let mut naked = std::collections::BTreeSet::new();
        for (index, (item, data)) in items.iter().enumerate() {
            if let MonoItem::Fn(instance) = item {
                let attrs = tcx.codegen_instance_attrs(instance.def);
                let (linkage, visibility) = map_linkage(data.linkage, data.visibility)?;
                if attrs.flags.contains(CodegenFnAttrFlags::NAKED) {
                    self.declare_instance(*instance, Linkage::Import, Visibility::Default)?;
                    naked.insert(index);
                    continue;
                }
                self.declare_instance(*instance, linkage, visibility)?;
            }
        }
        let survey = std::env::var_os("NANORUST_SURVEY");
        let mut first_error: Option<Unsupported> = None;
        for (index, (item, data)) in items.iter().enumerate() {
            match item {
                MonoItem::Fn(instance) => {
                    let lowered = if naked.contains(&index) {
                        let (linkage, visibility) = map_linkage(data.linkage, data.visibility)?;
                        crate::asm::lower_naked(self, *instance, linkage, visibility)
                    } else {
                        crate::lower::lower_fn(self, *instance)
                    };
                    let Err(error) = lowered else {
                        continue;
                    };
                    let error = Unsupported(format!("{} (in {})", error.0, self.symbol_name(*instance)));
                    let Some(path) = &survey else {
                        return Err(error);
                    };
                    survey_record(path, &error.0);
                    first_error.get_or_insert(error);
                }
                MonoItem::Static(def_id) => {
                    let (linkage, visibility) = map_linkage(data.linkage, data.visibility)?;
                    crate::constant::define_static(self, *def_id, linkage, visibility)?;
                }
                MonoItem::GlobalAsm(_) => return unsupported("global_asm!"),
            }
        }
        if let Some(error) = first_error {
            return Err(error);
        }
        crate::shims::maybe_create_entry_wrapper(self, primary)?;
        crate::constant::define_all(self)
    }

    pub fn is_thread_local(&self, def_id: DefId) -> bool {
        self.tcx.codegen_fn_attrs(def_id).flags.contains(CodegenFnAttrFlags::THREAD_LOCAL)
    }
}

fn survey_record(path: &std::ffi::OsStr, line: &str) {
    use std::io::Write;
    let Ok(mut file) = std::fs::OpenOptions::new().create(true).append(true).open(path) else {
        return;
    };
    let _ = writeln!(file, "{line}");
}

pub fn feature_bit(name: &str) -> u64 {
    use nanorust_ir::features::*;
    match name {
        "sse3" => SSE3,
        "ssse3" => SSSE3,
        "sse4.1" => SSE41,
        "sse4.2" => SSE42,
        "popcnt" => POPCNT,
        "avx" => AVX,
        "avx2" => AVX2,
        "bmi1" => BMI1,
        "bmi2" => BMI2,
        "lzcnt" => LZCNT,
        "sha" => SHA,
        "aes" => AES,
        "pclmulqdq" => PCLMULQDQ,
        "fma" => FMA,
        "neon" => NEON,
        _ => 0,
    }
}
