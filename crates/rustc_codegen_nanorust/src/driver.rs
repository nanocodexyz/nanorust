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
    pub threads: usize,
    pub optimized: bool,
}

pub const LTO_THREADS_MAX: usize = 64;
pub const LIBRARY_THREADS_MAX: usize = 8;

fn library_threads() -> usize {
    lto_threads().min(LIBRARY_THREADS_MAX)
}

pub fn lto_threads() -> usize {
    if let Some(value) = std::env::var("NANORUST_BACKEND_THREADS")
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
    {
        return value.clamp(1, LTO_THREADS_MAX);
    }
    std::thread::available_parallelism()
        .map_or(1, |count| count.get())
        .clamp(1, LTO_THREADS_MAX)
}

pub static STARTED: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();

pub fn since_start(what: &str) {
    if let Some(start) = STARTED.get() {
        timing(&format!("{what} (since rustc start)"), *start);
    }
}

pub fn timing(what: &str, start: std::time::Instant) {
    if env_flag("NANORUST_TIMING") {
        eprintln!("nanorust: timing: {what} {:.3}s", start.elapsed().as_secs_f64());
    }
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
        threads: 1,
        optimized: false,
    }
}

fn lower_cgu(tcx: TyCtxt<'_>, cgu_name: Symbol) -> NanoModule {
    let mut mcx = ModuleCx::new(tcx);
    if let Err(error) = mcx.lower_cgu(cgu_name) {
        tcx.dcx().fatal(format!("{UNSUPPORTED_PREFIX} {}", error.0));
    }
    new_module(tcx, mcx.module, mcx.precompiled)
}

fn emit_module(cgcx: &CodegenContext, mut module: NanoModule, kind: ModuleKind, name: String) -> Result<CompiledModule, String> {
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
    } else if ir_only(cgcx, module.target) {
        let start = std::time::Instant::now();
        if !module.optimized {
            nanorust_backend::optimize_module_threads(&mut module.module, module.opt, library_threads())
                .map_err(|error| error.to_string())?;
        }
        let payload = crate::lto::serialize(&module.module, &module.precompiled);
        let bytes =
            nanorust_backend::write_ir_object(module.target, crate::lto::IR_SECTION, &payload).map_err(|error| error.to_string())?;
        if start.elapsed().as_millis() > 200 {
            timing(&format!("ir-only {name} ({} bytes)", payload.len()), start);
        }
        bytes
    } else if !module.codegen {
        return Err(format!("{UNSUPPORTED_PREFIX} machine code generation is off (NANORUST_CODEGEN=0)"));
    } else {
        let module_optimized = module.optimized;
        let result = if module.threads > 1 {
            let NanoModule {
                module: mut ir,
                target,
                opt,
                precompiled,
                threads,
                ..
            } = module;
            let start = std::time::Instant::now();
            let functions = ir.funcs.len();
            let mut inline_done = start;
            let optimized = if module_optimized {
                Ok(())
            } else {
                nanorust_backend::optimize_module_marked(&mut ir, opt, threads, &mut || {
                    timing("inline and early passes", start);
                    inline_done = std::time::Instant::now();
                })
            };
            optimized.and_then(|()| {
                timing("late passes", inline_done);
                timing(&format!("optimize {name} ({functions} functions, {threads} threads)"), start);
                let start = std::time::Instant::now();
                let compiled = nanorust_backend::generate_functions_threads(&ir, target, opt, threads)?;
                timing(&format!("generate {name} ({} functions)", ir.funcs.len()), start);
                let start = std::time::Instant::now();
                let bytes = nanorust_backend::write_object_sections(&ir, target, &compiled, &precompiled, true);
                timing("write object", start);
                bytes
            })
        } else {
            match crate::fncache::open() {
                Some((store, salt)) => {
                    crate::fncache::compile(&store, salt, &name, &module.module, module.target, module.opt, &module.precompiled)
                }
                None => nanorust_backend::compile_module_precompiled(&module.module, module.target, module.opt, &module.precompiled),
            }
        };
        match result {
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

fn ir_only(cgcx: &CodegenContext, target: Target) -> bool {
    cgcx.use_linker_plugin_lto
        && target != Target::Aarch64Darwin
        && !cgcx.crate_types.is_empty()
        && cgcx.crate_types.iter().all(|kind| *kind == rustc_structures::CrateType::Rlib)
        && std::env::var("NANORUST_IR_LIBRARIES").map_or(true, |value| value != "0")
}

fn merge_for_lto(
    parts: Vec<NanoModule>,
    exported_symbols_for_lto: &[String],
    each_linked_rlib_for_lto: &[PathBuf],
) -> Result<NanoModule, String> {
    let Some(first) = parts.first() else {
        return Err("nanorust: -C lto without modules".to_string());
    };
    let (target, opt, dump, lower_only, codegen) = (first.target, first.opt, first.dump.clone(), first.lower_only, first.codegen);
    let threads = lto_threads();
    since_start("crate modules lowered");
    let start = std::time::Instant::now();
    let upstream = crate::lto::load_upstream(each_linked_rlib_for_lto, threads)?;
    timing(&format!("load {} upstream IR units", upstream.units.len()), start);
    let mut precompiled = std::collections::BTreeMap::new();
    let mut own: Vec<Module> = Vec::with_capacity(parts.len());
    for part in parts {
        own.push(part.module);
        precompiled.extend(part.precompiled);
    }
    let start = std::time::Instant::now();
    let mut own =
        nanorust_ir::link_modules_owned(own).map_err(|error| format!("nanorust: linking the crate's modules for -C lto: {error}"))?;
    nanorust_backend::optimize_module_threads(&mut own, opt, threads).map_err(|error| error.to_string())?;
    timing(&format!("optimize own modules ({} functions)", own.funcs.len()), start);
    let mut ir: Vec<Module> = Vec::with_capacity(1 + upstream.units.len());
    ir.push(own);
    let merged_upstream = !upstream.units.is_empty();
    for (module, helpers) in upstream.units {
        ir.push(module);
        precompiled.extend(helpers);
    }
    let start = std::time::Instant::now();
    let mut linked = nanorust_ir::link_modules_owned(ir).map_err(|error| format!("nanorust: linking modules for -C lto: {error}"))?;
    timing(&format!("link {} functions", linked.funcs.len()), start);
    let foreign = upstream.without_ir.iter().any(|path| !crate::lto::in_sysroot(path));
    if merged_upstream && !foreign && std::env::var("NANORUST_LTO_PRUNE").map_or(true, |value| value != "0") {
        let start = std::time::Instant::now();
        let exported: std::collections::BTreeSet<&str> = exported_symbols_for_lto.iter().map(String::as_str).collect();
        let keep = |name: &str| exported.contains(name) || crate::lto::always_kept(name);
        let roots: Vec<String> = precompiled
            .iter()
            .filter(|(name, helper)| helper.linkage != nanorust_ir::Linkage::Local && keep(name))
            .map(|(name, _)| name.clone())
            .collect();
        let stats = nanorust_ir::internalize_and_prune(&mut linked, &keep, &roots);
        timing(
            &format!(
                "prune: {} internalized, {} functions and {} data removed, {} functions left",
                stats.internalized,
                stats.removed_funcs,
                stats.removed_datas,
                linked.funcs.len()
            ),
            start,
        );
    }
    Ok(NanoModule {
        module: linked,
        target,
        opt,
        dump,
        lower_only,
        codegen,
        precompiled,
        threads,
        optimized: true,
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
        exported_symbols_for_lto: &[String],
        each_linked_rlib_for_lto: &[PathBuf],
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
        let module =
            merge_for_lto(parts, exported_symbols_for_lto, each_linked_rlib_for_lto).unwrap_or_else(|error| dcx.handle().fatal(error));
        let name = name.unwrap_or_else(|| "lto".to_string());
        emit_module(cgcx, module, ModuleKind::Regular, format!("{name}.lto")).unwrap_or_else(|error| dcx.handle().fatal(error))
    }

    fn run_thin_lto(
        _cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        _incr_comp_session: Option<&BorrowedIncrCompSession>,
        dcx: rustc_errors::DiagCtxtHandle<'_>,
        exported_symbols_for_lto: &[String],
        each_linked_rlib_for_lto: &[PathBuf],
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
        let merged = merge_for_lto(parts, exported_symbols_for_lto, each_linked_rlib_for_lto).unwrap_or_else(|error| dcx.fatal(error));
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
