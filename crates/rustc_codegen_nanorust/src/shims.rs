use crate::lower::{R, unsupported};
use crate::module::ModuleCx;
use nanorust_ir::{CastOp, FunctionBuilder, Linkage, Signature, Type, Visibility};
use rustc_ast::expand::allocator::{AllocatorMethod, AllocatorTy, NO_ALLOC_SHIM_IS_UNSTABLE, default_fn_name, global_fn_name};
use rustc_attr_ir::lang_items::LangItem;
use rustc_middle::ty::{self, Instance};
use rustc_session::config::EntryFnType;
use rustc_span::DUMMY_SP;
use rustc_symbol_mangling::mangle_internal_symbol;

pub fn maybe_create_entry_wrapper(mcx: &mut ModuleCx<'_>, is_primary: bool) -> R<()> {
    let tcx = mcx.tcx;
    let Some((main_def_id, EntryFnType::Main { sigpipe })) = tcx.entry_fn(()) else {
        return Ok(());
    };
    if main_def_id.is_local() {
        let name = mcx.symbol_name(Instance::mono(tcx, main_def_id));
        match mcx.module.func_by_name(&name) {
            Some(id) if mcx.module.func(id).linkage != Linkage::Import => {}
            _ => return Ok(()),
        }
    } else if !is_primary {
        return Ok(());
    }
    let main_ret = tcx.fn_sig(main_def_id).no_bound_vars().expect("main has no bound vars").output();
    let main_ret = tcx.normalize_erasing_regions(
        ty::TypingEnv::fully_monomorphized(),
        ty::Unnormalized::new_wip(main_ret.no_bound_vars().expect("main has no bound vars")),
    );
    let needs_argc_argv = tcx.sess.target.options.main_needs_argc_argv;
    let sig = if needs_argc_argv {
        Signature::new(&[Type::I32, Type::Ptr], &[Type::I32])
    } else {
        Signature::new(&[], &[Type::I32])
    };
    let entry_name = tcx.sess.target.options.entry_name.to_string();
    let entry = mcx.declare_func(&entry_name, sig.clone(), Linkage::Export, Visibility::Default)?;
    let main = mcx.get_func(Instance::mono(tcx, main_def_id))?;
    let start_def_id = tcx.require_lang_item(LangItem::Start, DUMMY_SP);
    let start_instance = Instance::expect_resolve(
        tcx,
        ty::TypingEnv::fully_monomorphized(),
        start_def_id,
        tcx.mk_args(&[main_ret.into()]),
        DUMMY_SP,
    );
    let start = mcx.get_func(start_instance)?;
    let start_sig = mcx.module.func(start).sig.clone();
    if start_sig.params.len() != 4 || start_sig.returns.len() != 1 {
        return unsupported("lang_start signature");
    }
    let mut b = FunctionBuilder::new(&sig);
    let params = b.block_params(b.entry_block()).to_vec();
    let (argc, argv) = if needs_argc_argv {
        let argc = b.cast(CastOp::Sext, Type::I64, params[0]);
        (argc, params[1])
    } else {
        (b.iconst(Type::I64, 0), b.iconst(Type::Ptr, 0))
    };
    let argc = if start_sig.params[1].ty == Type::Ptr {
        b.cast(CastOp::Bitcast, Type::Ptr, argc)
    } else {
        argc
    };
    let main_addr = b.func_addr(main);
    let sigpipe = b.iconst(start_sig.params[3].ty, u128::from(sigpipe));
    let result = b.call(start, &[main_addr, argc, argv, sigpipe], &start_sig.return_types())[0];
    let result = if start_sig.returns[0].ty == Type::Ptr {
        b.cast(CastOp::Bitcast, Type::I64, result)
    } else {
        result
    };
    let result = b.cast(CastOp::Trunc, Type::I32, result);
    b.ret(&[result]);
    mcx.module.funcs[entry.index()].body = Some(b.finish());
    Ok(())
}

pub fn codegen_allocator(mcx: &mut ModuleCx<'_>, methods: &[AllocatorMethod]) {
    let tcx = mcx.tcx;
    for method in methods {
        let mut params = Vec::new();
        for input in method.inputs.iter() {
            match input.ty {
                AllocatorTy::Layout => {
                    params.push(Type::I64);
                    params.push(Type::I64);
                }
                AllocatorTy::Usize => params.push(Type::I64),
                AllocatorTy::Ptr => params.push(Type::Ptr),
                AllocatorTy::Never | AllocatorTy::ResultPtr | AllocatorTy::Unit => tcx.dcx().fatal("nanorust: invalid allocator argument"),
            }
        }
        let returns: Vec<Type> = match method.output {
            AllocatorTy::ResultPtr => vec![Type::Ptr],
            AllocatorTy::Never | AllocatorTy::Unit => vec![],
            _ => tcx.dcx().fatal("nanorust: invalid allocator output"),
        };
        let sig = Signature::new(&params, &returns);
        let wrapper = mangle_internal_symbol(tcx, &global_fn_name(method.name));
        let callee = mangle_internal_symbol(tcx, &default_fn_name(method.name));
        if let Err(error) = wrapper_function(mcx, &sig, &wrapper, &callee) {
            tcx.dcx().fatal(format!("{} {}", crate::UNSUPPORTED_PREFIX, error.0));
        }
    }
    let name = mangle_internal_symbol(tcx, NO_ALLOC_SHIM_IS_UNSTABLE);
    let sig = Signature::new(&[], &[]);
    match mcx.declare_func(&name, sig.clone(), Linkage::Export, Visibility::Default) {
        Ok(id) => {
            let mut b = FunctionBuilder::new(&sig);
            b.ret(&[]);
            mcx.module.funcs[id.index()].body = Some(b.finish());
        }
        Err(error) => tcx.dcx().fatal(format!("{} {}", crate::UNSUPPORTED_PREFIX, error.0)),
    }
}

fn wrapper_function(mcx: &mut ModuleCx<'_>, sig: &Signature, wrapper: &str, callee: &str) -> R<()> {
    let wrapper_id = mcx.declare_func(wrapper, sig.clone(), Linkage::Export, Visibility::Default)?;
    let callee_id = mcx.declare_func(callee, sig.clone(), Linkage::Import, Visibility::Default)?;
    let mut b = FunctionBuilder::new(sig);
    let params = b.block_params(b.entry_block()).to_vec();
    let results = b.call(callee_id, &params, &sig.return_types());
    b.ret(&results);
    mcx.module.funcs[wrapper_id.index()].body = Some(b.finish());
    Ok(())
}
