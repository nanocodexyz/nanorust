use crate::module::ModuleCx;
use crate::{UNSUPPORTED_PREFIX, env_flag};
use nanorust_backend::{OptLevel, Target};
use nanorust_ir::Module;
use rustc_ast::expand::allocator::AllocatorMethod;
use rustc_codegen_ssa::back::lto::{SerializedModule, ThinModule, ThinShared};
use rustc_codegen_ssa::back::write::{CodegenContext, FatLtoInput, ModuleConfig, SharedEmitter, TargetMachineFactoryFn, ThinLtoInput};
use rustc_codegen_ssa::traits::{ExtraBackendMethods, WriteBackendMethods};
use rustc_codegen_ssa::{CompiledModule, ModuleCodegen, ModuleKind};
use rustc_data_structures::profiling::SelfProfilerRef;
use rustc_errors::DiagCtxt;
use rustc_middle::dep_graph::WorkProduct;
use rustc_middle::ty::TyCtxt;
use rustc_session::config::OutputType;
use rustc_session::{BorrowedIncrCompSession, Session};
use rustc_span::Symbol;
use std::path::PathBuf;
use std::sync::Arc;

pub struct NanoModule {
    pub module: Module,
    pub target: Target,
    pub opt: OptLevel,
    pub dump: Option<PathBuf>,
    pub lower_only: bool,
    pub codegen: bool,
    pub precompiled: std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
}

pub struct NanoBuffer(std::sync::Mutex<Option<NanoModule>>);

impl rustc_codegen_ssa::traits::ModuleBufferMethods for NanoBuffer {
    fn data(&self) -> &[u8] {
        let _held = self.0.lock().map(|module| module.is_some());
        &[]
    }
}

fn new_module(
    tcx: TyCtxt<'_>,
    module: Module,
    precompiled: std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
) -> NanoModule {
    let target = crate::target_of(&tcx.sess.target.llvm_target).expect("target checked in init");
    let opt = match tcx.sess.opts.optimize {
        rustc_session::config::OptLevel::No => OptLevel::None,
        _ => OptLevel::Speed,
    };
    NanoModule {
        module,
        target,
        opt,
        dump: std::env::var_os("NANORUST_DUMP_IR").map(PathBuf::from),
        lower_only: env_flag("NANORUST_LOWER_ONLY"),
        codegen: std::env::var("NANORUST_CODEGEN").map_or(true, |value| value != "0"),
        precompiled,
    }
}

fn lower_cgu(tcx: TyCtxt<'_>, cgu_name: Symbol) -> NanoModule {
    let mut mcx = ModuleCx::new(tcx);
    if let Err(error) = mcx.lower_cgu(cgu_name) {
        tcx.dcx().fatal(format!("{UNSUPPORTED_PREFIX} {}", error.0));
    }
    new_module(tcx, mcx.module, mcx.precompiled)
}

fn emit_module(cgcx: &CodegenContext, module: NanoModule, kind: ModuleKind, name: String) -> Result<CompiledModule, String> {
    if let Some(dir) = &module.dump {
        let _ = std::fs::create_dir_all(dir);
        let path = dir.join(format!("{name}.nir"));
        std::fs::write(&path, nanorust_ir::print_module(&module.module)).map_err(|error| format!("writing {}: {error}", path.display()))?;
    }
    let bytes = if module.lower_only {
        nanorust_ir::verify_module(&module.module).map_err(|error| format!("nanorust IR bug in {name}: {error}"))?;
        let compiled: Vec<Option<nanorust_backend::CompiledFunction>> = vec![None; module.module.funcs.len()];
        let mut imports = module.module.clone();
        for function in imports.funcs.iter_mut() {
            function.body = None;
            function.linkage = nanorust_ir::Linkage::Import;
        }
        nanorust_backend::write_object(&imports, module.target, &compiled).map_err(|error| error.to_string())?
    } else if !module.codegen {
        return Err(format!("{UNSUPPORTED_PREFIX} machine code generation is off (NANORUST_CODEGEN=0)"));
    } else {
        let compiled = match crate::fncache::open() {
            Some((store, salt)) => {
                crate::fncache::compile(&store, salt, &name, &module.module, module.target, module.opt, &module.precompiled)
            }
            None => nanorust_backend::compile_module_precompiled(&module.module, module.target, module.opt, &module.precompiled),
        };
        match compiled {
            Ok(bytes) => bytes,
            Err(nanorust_backend::BackendError::Unsupported { symbol, what }) => {
                return Err(format!("{UNSUPPORTED_PREFIX} {what} (in {symbol})"));
            }
            Err(error) => return Err(format!("nanorust backend failed on {name}: {error}")),
        }
    };
    let path = cgcx.output_filenames.temp_path_for_cgu(OutputType::Object, &name);
    std::fs::write(&path, bytes).map_err(|error| format!("writing {}: {error}", path.display()))?;
    Ok(CompiledModule {
        name,
        kind,
        object: Some(path),
        global_asm_object: None,
        dwarf_object: None,
        bytecode: None,
        assembly: None,
        llvm_ir: None,
    })
}

#[derive(Copy, Clone)]
pub struct Driver;

impl ExtraBackendMethods for Driver {
    type Module = NanoModule;

    fn codegen_allocator<'tcx>(&self, tcx: TyCtxt<'tcx>, _module_name: &str, methods: &[AllocatorMethod]) -> NanoModule {
        let mut mcx = ModuleCx::new(tcx);
        crate::shims::codegen_allocator(&mut mcx, methods);
        new_module(tcx, mcx.module, mcx.precompiled)
    }

    fn compile_codegen_unit(&self, tcx: TyCtxt<'_>, cgu_name: Symbol, _bitcode_needed: bool) -> (ModuleCodegen<NanoModule>, u64) {
        let start = std::time::Instant::now();
        let dep_node = tcx.codegen_unit(cgu_name).codegen_dep_node(tcx);
        let (module, _) = tcx.dep_graph.with_task(
            dep_node,
            tcx,
            || ModuleCodegen::new_regular(cgu_name.as_str().to_owned(), lower_cgu(tcx, cgu_name)),
            Some(rustc_middle::dep_graph::hash_result),
        );
        (module, start.elapsed().as_nanos() as u64)
    }
}

impl WriteBackendMethods for Driver {
    type Module = NanoModule;
    type ModuleBuffer = NanoBuffer;
    type TargetMachine = ();
    type ThinData = ();

    fn target_machine_factory(&self, _sess: &Session) -> TargetMachineFactoryFn<Self> {
        Arc::new(|_, _| ())
    }

    fn optimize_and_codegen_fat_lto(
        _sess: &Session,
        cgcx: &CodegenContext,
        shared_emitter: &SharedEmitter,
        _tm_factory: TargetMachineFactoryFn<Self>,
        _exported_symbols_for_lto: &[String],
        _each_linked_rlib_for_lto: &[PathBuf],
        modules: Vec<FatLtoInput<Self>>,
    ) -> CompiledModule {
        let dcx = DiagCtxt::new(Box::new(shared_emitter.clone()));
        let mut parts: Vec<NanoModule> = Vec::with_capacity(modules.len());
        let mut name = None;
        for input in modules {
            match input {
                FatLtoInput::InMemory(module) => {
                    name.get_or_insert(module.name.clone());
                    parts.push(module.module_llvm);
                }
                FatLtoInput::Serialized { .. } => dcx.handle().fatal(format!(
                    "{UNSUPPORTED_PREFIX} -C lto with modules cached by incremental compilation"
                )),
            }
        }
        let Some(first) = parts.first() else {
            dcx.handle().fatal("nanorust: -C lto without modules");
        };
        let (target, opt, dump, lower_only, codegen) = (first.target, first.opt, first.dump.clone(), first.lower_only, first.codegen);
        let ir: Vec<Module> = parts.iter().map(|part| part.module.clone()).collect();
        let linked = match nanorust_ir::link_modules(&ir) {
            Ok(linked) => linked,
            Err(error) => dcx
                .handle()
                .fatal(format!("nanorust: linking the crate's modules for -C lto: {error}")),
        };
        let mut precompiled = std::collections::BTreeMap::new();
        for part in parts {
            precompiled.extend(part.precompiled);
        }
        let module = NanoModule {
            module: linked,
            target,
            opt,
            dump,
            lower_only,
            codegen,
            precompiled,
        };
        let name = name.unwrap_or_else(|| "lto".to_string());
        emit_module(cgcx, module, ModuleKind::Regular, format!("{name}.lto")).unwrap_or_else(|error| dcx.handle().fatal(error))
    }

    fn run_thin_lto(
        _cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        _incr_comp_session: Option<&BorrowedIncrCompSession>,
        dcx: rustc_errors::DiagCtxtHandle<'_>,
        _exported_symbols_for_lto: &[String],
        _each_linked_rlib_for_lto: &[PathBuf],
        modules: Vec<ThinLtoInput<Self>>,
    ) -> (Vec<ThinModule<Self>>, Vec<WorkProduct>) {
        let mut parts: Vec<NanoModule> = Vec::with_capacity(modules.len());
        let mut name = None;
        for input in modules {
            let ThinLtoInput::Red {
                name: part_name,
                buffer: SerializedModule::Local(buffer),
            } = input
            else {
                dcx.fatal(format!(
                    "{UNSUPPORTED_PREFIX} thin LTO with modules cached by incremental compilation"
                ));
            };
            name.get_or_insert(part_name);
            let Some(module) = buffer.0.into_inner().ok().flatten() else {
                dcx.fatal("nanorust: thin LTO module taken twice");
            };
            parts.push(module);
        }
        let Some(first) = parts.first() else {
            dcx.fatal("nanorust: thin LTO without modules");
        };
        let (target, opt, dump, lower_only, codegen) = (first.target, first.opt, first.dump.clone(), first.lower_only, first.codegen);
        let ir: Vec<Module> = parts.iter().map(|part| part.module.clone()).collect();
        let linked = match nanorust_ir::link_modules(&ir) {
            Ok(linked) => linked,
            Err(error) => dcx.fatal(format!("nanorust: linking the crate's modules for thin LTO: {error}")),
        };
        let mut precompiled = std::collections::BTreeMap::new();
        for part in parts {
            precompiled.extend(part.precompiled);
        }
        let merged = NanoModule {
            module: linked,
            target,
            opt,
            dump,
            lower_only,
            codegen,
            precompiled,
        };
        let name = std::ffi::CString::new(format!("{}.lto", name.unwrap_or_else(|| "thin".to_string()))).expect("module names have no NUL");
        let shared = Arc::new(ThinShared {
            data: (),
            modules: vec![SerializedModule::Local(NanoBuffer(std::sync::Mutex::new(Some(merged))))],
            module_names: vec![name],
        });
        (vec![ThinModule { shared, idx: 0 }], vec![])
    }

    fn optimize(
        _cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        _shared_emitter: &SharedEmitter,
        _module: &mut ModuleCodegen<Self::Module>,
        _config: &ModuleConfig,
    ) {
    }

    fn optimize_and_codegen_thin(
        cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        shared_emitter: &SharedEmitter,
        _tm_factory: TargetMachineFactoryFn<Self>,
        thin: ThinModule<Self>,
    ) -> CompiledModule {
        let dcx = DiagCtxt::new(Box::new(shared_emitter.clone()));
        let SerializedModule::Local(buffer) = &thin.shared.modules[thin.idx] else {
            dcx.handle().fatal(format!("{UNSUPPORTED_PREFIX} thin LTO with serialized modules"));
        };
        let Some(module) = buffer.0.lock().ok().and_then(|mut slot| slot.take()) else {
            dcx.handle().fatal("nanorust: thin LTO module taken twice");
        };
        emit_module(cgcx, module, ModuleKind::Regular, thin.name().to_owned()).unwrap_or_else(|error| dcx.handle().fatal(error))
    }

    fn codegen(
        cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        shared_emitter: &SharedEmitter,
        module: ModuleCodegen<Self::Module>,
        _config: &ModuleConfig,
    ) -> CompiledModule {
        let dcx = DiagCtxt::new(Box::new(shared_emitter.clone()));
        emit_module(cgcx, module.module_llvm, module.kind, module.name).unwrap_or_else(|error| dcx.handle().fatal(error))
    }

    fn serialize_module(module: Self::Module, _is_thin: bool) -> Self::ModuleBuffer {
        NanoBuffer(std::sync::Mutex::new(Some(module)))
    }
}
