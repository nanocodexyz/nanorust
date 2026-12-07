use nanorust_ir::{DataInit, FuncId, Linkage, Module, SymbolRef, VerifyError, Visibility, verify_module};
use nanorust_object::unwind::{CallSite, Cfi, Frame};
use nanorust_object::{Binding, Object, ObjectError, RelocKind, Relocation, SectionId, SectionKind, SymbolId, SymbolKind};
use std::collections::BTreeMap;
use std::fmt;

pub use nanorust_object::RelocKind as ObjectRelocKind;
pub use nanorust_object::Target;

pub const FUNCTION_ALIGN_BYTES_MAX: u64 = 4096;
pub const EXTRA_SECTION_ALIGN_BYTES: u64 = 8;
const OBJECT_RESERVE_SLACK: usize = 16;
const EXTERN_LENGTH_WORDS: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum OptLevel {
    None,
    Template,
    Speed,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CodeTarget {
    Symbol(SymbolRef),
    Extern(String),
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CodeReloc {
    pub offset: u64,
    pub kind: RelocKind,
    pub target: CodeTarget,
    pub addend: i64,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct PrecompiledReloc {
    pub offset: u64,
    pub symbol: String,
    pub addend: i64,
    pub kind: RelocKind,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Precompiled {
    pub code: Vec<u8>,
    pub relocs: Vec<PrecompiledReloc>,
    pub linkage: Linkage,
    pub visibility: Visibility,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct CompiledFunction {
    pub code: Vec<u8>,
    pub align: u64,
    pub relocs: Vec<CodeReloc>,
    pub cfi: Vec<(u32, Cfi)>,
    pub call_sites: Vec<CallSite>,
    pub personality: Option<CodeTarget>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum BackendError {
    Verify(VerifyError),
    Unsupported { symbol: String, what: String },
    BadCode { symbol: String, what: String },
    Object(ObjectError),
}

impl fmt::Display for BackendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BackendError::Verify(error) => write!(f, "invalid IR: {error}"),
            BackendError::Unsupported { symbol, what } => write!(f, "unsupported in {symbol}: {what}"),
            BackendError::BadCode { symbol, what } => write!(f, "bad code for {symbol}: {what}"),
            BackendError::Object(error) => write!(f, "object writer: {error:?}"),
        }
    }
}

impl std::error::Error for BackendError {}

pub trait CodeGenerator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError>;
}

static FULL_TIER: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn set_full_tier(full: bool) {
    FULL_TIER.store(full, std::sync::atomic::Ordering::Relaxed);
}

pub fn full_tier() -> bool {
    FULL_TIER.load(std::sync::atomic::Ordering::Relaxed)
}

struct X86Generator {
    compiler: nanorust_x86_64::Compiler,
}

impl CodeGenerator for X86Generator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        self.compiler.local = matches!(opt, OptLevel::None | OptLevel::Template);
        let templated = if opt == OptLevel::Template || (opt == OptLevel::None && !full_tier()) {
            nanorust_template::compile_function(module, func).ok()
        } else {
            None
        };
        let compiled = match templated {
            Some(compiled) => compiled,
            None => self
                .compiler
                .compile_function(module, func)
                .map_err(|error| BackendError::Unsupported {
                    symbol: module.func(func).name.clone(),
                    what: error.what,
                })?,
        };
        let relocs = compiled
            .relocs
            .into_iter()
            .map(|reloc| CodeReloc {
                offset: u64::from(reloc.offset),
                kind: nanorust_x86_64::compile::object_reloc_kind(reloc.kind),
                target: match reloc.target {
                    nanorust_x86_64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
                    nanorust_x86_64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
                },
                addend: reloc.addend,
            })
            .collect();
        let personality = compiled.personality.map(|target| match target {
            nanorust_x86_64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
            nanorust_x86_64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
        });
        Ok(CompiledFunction {
            code: compiled.code,
            align: nanorust_x86_64::compile::FUNCTION_ALIGN_BYTES,
            relocs,
            cfi: compiled.cfi,
            call_sites: compiled.call_sites,
            personality,
        })
    }
}

struct Aarch64Generator {
    compiler: nanorust_aarch64::Compiler,
    template: Option<nanorust_template::a64::Compiler>,
}

impl CodeGenerator for Aarch64Generator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        self.compiler.local = matches!(opt, OptLevel::None | OptLevel::Template);
        let templated = match (&mut self.template, opt) {
            (Some(template), OptLevel::Template) => template.compile_function(module, func).ok(),
            _ => None,
        };
        let compiled = match templated {
            Some(compiled) => compiled,
            None => self
                .compiler
                .compile_function(module, func)
                .map_err(|error| BackendError::Unsupported {
                    symbol: module.func(func).name.clone(),
                    what: error.what,
                })?,
        };
        let target_of = |target: nanorust_aarch64::RelocTarget| match target {
            nanorust_aarch64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
            nanorust_aarch64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
        };
        let relocs = compiled
            .relocs
            .iter()
            .map(|reloc| CodeReloc {
                offset: u64::from(reloc.offset),
                kind: reloc.kind,
                target: target_of(reloc.target),
                addend: reloc.addend,
            })
            .collect();
        Ok(CompiledFunction {
            code: compiled.code,
            align: nanorust_aarch64::compile::FUNCTION_ALIGN_BYTES,
            relocs,
            cfi: compiled.cfi,
            call_sites: compiled.call_sites,
            personality: compiled.personality.map(target_of),
        })
    }
}

pub fn code_generator(target: Target) -> Box<dyn CodeGenerator> {
    match target {
        Target::X86_64Linux => Box::new(X86Generator {
            compiler: nanorust_x86_64::Compiler::new(),
        }),
        Target::Aarch64Linux => Box::new(Aarch64Generator {
            compiler: nanorust_aarch64::Compiler::new(nanorust_aarch64::Abi::Aapcs64),
            template: Some(nanorust_template::a64::Compiler::new()),
        }),
        Target::Aarch64Darwin => Box::new(Aarch64Generator {
            compiler: nanorust_aarch64::Compiler::new(nanorust_aarch64::Abi::Darwin),
            template: None,
        }),
    }
}

pub fn compile_module(module: &Module, target: Target, opt: OptLevel) -> Result<Vec<u8>, BackendError> {
    let mut generator = code_generator(target);
    compile_module_with(module, target, opt, generator.as_mut())
}

fn binding(linkage: Linkage) -> Binding {
    match linkage {
        Linkage::Import | Linkage::Export => Binding::Global,
        Linkage::Local => Binding::Local,
        Linkage::Weak => Binding::Weak,
    }
}

fn visibility(visibility: Visibility) -> nanorust_object::Visibility {
    match visibility {
        Visibility::Default => nanorust_object::Visibility::Default,
        Visibility::Hidden => nanorust_object::Visibility::Hidden,
        Visibility::Protected => nanorust_object::Visibility::Protected,
    }
}

pub fn compile_module_precompiled(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    let mut generator = code_generator(target);
    compile_module_inner(module, target, opt, generator.as_mut(), precompiled)
}

pub fn write_ir_object(target: Target, section_name: &str, payload: &[u8]) -> Result<Vec<u8>, BackendError> {
    let mut object = Object::new(target);
    let section = object.add_section(section_name, SectionKind::Unallocated, 1);
    object.append(section, payload, 1);
    object.into_bytes().map_err(BackendError::Object)
}

pub fn compile_module_threads(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    assert!(threads >= 1);
    if threads == 1 {
        return compile_module_precompiled(module, target, opt, precompiled);
    }
    let mut owned = module.clone();
    optimize_module_threads(&mut owned, opt, threads)?;
    generate_module_threads(&owned, target, opt, precompiled, threads)
}

pub fn optimize_module_threads(module: &mut Module, opt: OptLevel, threads: usize) -> Result<(), BackendError> {
    optimize_module_marked(module, opt, threads, &mut || {})
}

pub fn optimize_module_marked(
    module: &mut Module,
    opt: OptLevel,
    threads: usize,
    after_inline: &mut dyn FnMut(),
) -> Result<(), BackendError> {
    nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
    if opt == OptLevel::Speed {
        nanorust_opt::optimize_threads_marked(module, threads, after_inline);
        nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
    }
    Ok(())
}

pub fn optimize_module_unchecked(module: &mut Module, opt: OptLevel, threads: usize, after_inline: &mut dyn FnMut()) {
    if opt == OptLevel::Speed {
        nanorust_opt::optimize_threads_marked(module, threads, after_inline);
    }
}

pub fn compile_module_in_place(
    module: &mut Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    verify: bool,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    assert!(threads >= 1);
    if verify {
        nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
    }
    if opt == OptLevel::Speed {
        nanorust_opt::optimize_threads(module, threads);
        if verify {
            nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
        }
    }
    if threads > 1 {
        return generate_module_threads(module, target, opt, precompiled, threads);
    }
    let mut generator = code_generator(target);
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(module.funcs.len());
    for (index, function) in module.funcs.iter().enumerate() {
        if function.body.is_none() {
            compiled.push(None);
            continue;
        }
        let code = generator.compile_function(module, FuncId::new(index), opt)?;
        check_code(&function.name, &code)?;
        compiled.push(Some(code));
    }
    write_object_owned_with(module, target, compiled, precompiled)
}

pub fn generate_module_threads(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    let compiled = generate_functions_threads(module, target, opt, threads)?;
    write_object_owned_with(module, target, compiled, precompiled)
}

pub fn generate_functions_threads(
    module: &Module,
    target: Target,
    opt: OptLevel,
    threads: usize,
) -> Result<Vec<Option<CompiledFunction>>, BackendError> {
    assert!(threads >= 1);
    let count = module.funcs.len();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut parts: Vec<Vec<(usize, Result<CompiledFunction, BackendError>)>> = Vec::new();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.min(count.max(1)))
            .map(|_| {
                scope.spawn(|| {
                    let mut generator = code_generator(target);
                    let mut done = Vec::new();
                    loop {
                        let start = next.fetch_add(CODEGEN_CHUNK_FUNCTIONS, std::sync::atomic::Ordering::Relaxed);
                        if start >= count {
                            break;
                        }
                        for index in start..(start + CODEGEN_CHUNK_FUNCTIONS).min(count) {
                            if module.funcs[index].body.is_none() {
                                continue;
                            }
                            done.push((index, generator.compile_function(module, FuncId::new(index), opt)));
                        }
                    }
                    done
                })
            })
            .collect();
        for worker in workers {
            parts.push(worker.join().expect("codegen worker panicked"));
        }
    });
    let mut compiled: Vec<Option<CompiledFunction>> = vec![None; count];
    let mut first_error: Option<(usize, BackendError)> = None;
    for (index, result) in parts.into_iter().flatten() {
        match result {
            Ok(code) => {
                check_code(&module.funcs[index].name, &code)?;
                compiled[index] = Some(code);
            }
            Err(error) => {
                if first_error.as_ref().is_none_or(|(at, _)| index < *at) {
                    first_error = Some((index, error));
                }
            }
        }
    }
    if let Some((_, error)) = first_error {
        return Err(error);
    }
    Ok(compiled)
}

pub const CODEGEN_CHUNK_FUNCTIONS: usize = 8;

fn check_code(symbol: &str, code: &CompiledFunction) -> Result<(), BackendError> {
    if !code.align.is_power_of_two() || code.align > FUNCTION_ALIGN_BYTES_MAX {
        return Err(BackendError::BadCode {
            symbol: symbol.to_string(),
            what: format!("alignment {}", code.align),
        });
    }
    for reloc in &code.relocs {
        if reloc.offset >= code.code.len() as u64 {
            return Err(BackendError::BadCode {
                symbol: symbol.to_string(),
                what: format!("relocation at {}", reloc.offset),
            });
        }
    }
    Ok(())
}

pub fn compile_module_with(
    module: &Module,
    target: Target,
    opt: OptLevel,
    generator: &mut dyn CodeGenerator,
) -> Result<Vec<u8>, BackendError> {
    compile_module_inner(module, target, opt, generator, &BTreeMap::new())
}

fn compile_module_inner(
    module: &Module,
    target: Target,
    opt: OptLevel,
    generator: &mut dyn CodeGenerator,
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    verify_module(module).map_err(BackendError::Verify)?;
    let optimized;
    let module = if opt == OptLevel::Speed {
        let mut copy = module.clone();
        nanorust_opt::optimize(&mut copy);
        verify_module(&copy).map_err(BackendError::Verify)?;
        optimized = copy;
        &optimized
    } else {
        module
    };
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(module.funcs.len());
    for (index, function) in module.funcs.iter().enumerate() {
        if function.body.is_none() {
            compiled.push(None);
            continue;
        }
        let code = generator.compile_function(module, FuncId::new(index), opt)?;
        if !code.align.is_power_of_two() || code.align > FUNCTION_ALIGN_BYTES_MAX {
            return Err(BackendError::BadCode {
                symbol: function.name.clone(),
                what: format!("alignment {}", code.align),
            });
        }
        for reloc in &code.relocs {
            if reloc.offset >= code.code.len() as u64 {
                return Err(BackendError::BadCode {
                    symbol: function.name.clone(),
                    what: format!("relocation at {}", reloc.offset),
                });
            }
        }
        compiled.push(Some(code));
    }
    write_object_owned_with(module, target, compiled, precompiled)
}

pub fn write_object(module: &Module, target: Target, compiled: &[Option<CompiledFunction>]) -> Result<Vec<u8>, BackendError> {
    write_object_with(module, target, compiled, &BTreeMap::new())
}

pub fn write_object_with(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    write_object_sections(module, target, compiled, precompiled, false)
}

fn dotted(prefix: &str, name: &str) -> String {
    let mut out = String::with_capacity(prefix.len() + 1 + name.len());
    out.push_str(prefix);
    out.push('.');
    out.push_str(name);
    out
}

fn resolve(
    object: &mut Object,
    module: &Module,
    func_symbols: &mut [Option<SymbolId>],
    data_symbols: &mut [Option<SymbolId>],
    target: SymbolRef,
) -> SymbolId {
    match target {
        SymbolRef::Func(func) => {
            *func_symbols[func.index()].get_or_insert_with(|| object.import(&module.funcs[func.index()].name, SymbolKind::Func))
        }
        SymbolRef::Data(data) => {
            let declared = &module.datas[data.index()];
            let kind = if declared.tls { SymbolKind::Tls } else { SymbolKind::Data };
            *data_symbols[data.index()].get_or_insert_with(|| object.import(&declared.name, kind))
        }
    }
}

struct Sections<'a> {
    merged: bool,
    shared: Vec<(&'a str, SectionId)>,
}

impl<'a> Sections<'a> {
    fn new(merged: bool) -> Sections<'a> {
        Sections {
            merged,
            shared: Vec::new(),
        }
    }

    fn get(
        &mut self,
        object: &mut Object,
        merged_name: &'a str,
        own_name: impl FnOnce() -> String,
        kind: SectionKind,
        align: u64,
    ) -> SectionId {
        if !self.merged {
            return object.add_section_owned(own_name(), kind, align);
        }
        for &(name, id) in &self.shared {
            if name == merged_name {
                let section = object.section_mut(id);
                section.align_bytes = section.align_bytes.max(align);
                return id;
            }
        }
        let id = object.add_section(merged_name, kind, align);
        self.shared.push((merged_name, id));
        id
    }
}

pub fn write_object_sections(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
) -> Result<Vec<u8>, BackendError> {
    write_object_extra(module, target, compiled, precompiled, merged, &[])
}

pub fn write_object_owned_with(
    module: &Module,
    target: Target,
    compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    write_object_owned_extra(module, target, compiled, precompiled, false, &[])
}

pub fn write_object_owned_sections(
    module: &Module,
    target: Target,
    compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
) -> Result<Vec<u8>, BackendError> {
    write_object_owned_extra(module, target, compiled, precompiled, merged, &[])
}

pub fn write_object_owned_extra(
    module: &Module,
    target: Target,
    mut compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    write_object_impl(module, target, &mut compiled, true, precompiled, merged, extra)
}

pub fn write_object_extra(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    write_object_ref(module, target, compiled, precompiled, merged, extra)
}

fn write_object_impl(
    module: &Module,
    target: Target,
    compiled: &mut [Option<CompiledFunction>],
    take_owned: bool,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    assert!(compiled.len() == module.funcs.len(), "one compile result per function");
    let local_branches = target.arch() == nanorust_object::Arch::X86_64;
    let mut object = Object::new(target);
    let defined = module.funcs.len() + module.datas.len();
    object.reserve(defined + OBJECT_RESERVE_SLACK, defined + OBJECT_RESERVE_SLACK);
    let mut sections = Sections::new(merged);
    let mut func_symbols: Vec<Option<SymbolId>> = Vec::with_capacity(module.funcs.len());
    let mut func_sections: Vec<Option<(SectionId, u64, u64)>> = Vec::with_capacity(module.funcs.len());
    let mut precompiled_sections = Vec::new();
    let merged_totals = if merged {
        let text_bytes: usize = compiled.iter().flatten().map(|code| code.code.len() + code.align as usize).sum();
        let relocations: usize = compiled.iter().flatten().map(|code| code.relocs.len()).sum();
        Some((text_bytes, relocations))
    } else {
        None
    };
    for (function, code) in module.funcs.iter().zip(compiled.iter_mut()) {
        let Some(code) = code else {
            if let Some(helper) = precompiled.get(&function.name) {
                assert!(function.body.is_none(), "precompiled functions are declared without a body");
                let section = sections.get(&mut object, ".text", || dotted(".text", &function.name), SectionKind::Text, 16);
                let offset = object.append(section, &helper.code, 16);
                assert!(helper.linkage != Linkage::Import, "precompiled functions are definitions");
                let symbol = object.define(
                    &function.name,
                    binding(helper.linkage),
                    SymbolKind::Func,
                    section,
                    offset,
                    helper.code.len() as u64,
                );
                object.symbol_mut(symbol).visibility = visibility(helper.visibility);
                precompiled_sections.push((section, offset, helper));
                func_symbols.push(Some(symbol));
                func_sections.push(None);
                continue;
            }
            func_symbols.push(None);
            func_sections.push(None);
            continue;
        };
        let section = sections.get(
            &mut object,
            ".text",
            || dotted(".text", &function.name),
            SectionKind::Text,
            code.align,
        );
        if let Some((text_bytes, relocations)) = merged_totals
            && object.section(section).bytes.capacity() == 0
        {
            let reserved = object.section_mut(section);
            reserved.bytes.reserve(text_bytes);
            reserved.relocations.reserve(relocations);
        }
        let code_len = code.code.len() as u64;
        let offset = if take_owned && !merged && object.section(section).bytes.is_empty() {
            let sec = object.section_mut(section);
            sec.align_bytes = sec.align_bytes.max(code.align);
            sec.bytes = std::mem::take(&mut code.code);
            0
        } else {
            object.append(section, &code.code, code.align)
        };
        let symbol = object.define(
            &function.name,
            binding(function.linkage),
            SymbolKind::Func,
            section,
            offset,
            code_len,
        );
        object.symbol_mut(symbol).visibility = visibility(function.visibility);
        func_symbols.push(Some(symbol));
        func_sections.push(Some((section, offset, code_len)));
    }
    let mut data_symbols: Vec<Option<SymbolId>> = Vec::with_capacity(module.datas.len());
    let mut data_sections = Vec::with_capacity(module.datas.len());
    for data in &module.datas {
        let kind = if data.tls { SymbolKind::Tls } else { SymbolKind::Data };
        let Some(init) = &data.init else {
            data_symbols.push(None);
            data_sections.push(None);
            continue;
        };
        let align = u64::from(data.align);
        let (prefix, section_kind) = match (init, data.tls, data.mutable) {
            (DataInit::Zeros(_), true, _) => (".tbss", SectionKind::TlsZeroFill),
            (DataInit::Bytes { .. }, true, _) => (".tdata", SectionKind::TlsData),
            (DataInit::Zeros(_), false, true) => (".bss", SectionKind::ZeroFill),
            (DataInit::Zeros(_), false, false) => (".rodata", SectionKind::ReadOnly),
            (DataInit::Bytes { .. }, false, true) => (".data", SectionKind::Data),
            (DataInit::Bytes { relocs, .. }, false, false) if !relocs.is_empty() => (".data.rel.ro", SectionKind::ReadOnlyRelocated),
            (DataInit::Bytes { .. }, false, false) => (".rodata", SectionKind::ReadOnly),
        };
        let custom = data.section.as_deref();
        let section_kind = match custom {
            None => section_kind,
            Some(name) if name == ".init_array" || name.starts_with(".init_array.") => SectionKind::InitArray,
            Some(name) if name == ".fini_array" || name.starts_with(".fini_array.") => SectionKind::FiniArray,
            Some(name) if name.contains("__mod_init_func") => SectionKind::InitArray,
            Some(name) if name.contains("__mod_term_func") => SectionKind::FiniArray,
            Some(name) if section_kind.is_zero_fill() => {
                return Err(BackendError::Unsupported {
                    symbol: data.name.clone(),
                    what: format!("zero-filled static in section {name}"),
                });
            }
            Some(_) => section_kind,
        };
        let merged_name = custom.unwrap_or(prefix);
        let section = sections.get(
            &mut object,
            merged_name,
            || match custom {
                None => dotted(prefix, &data.name),
                Some(name) => name.to_string(),
            },
            section_kind,
            align,
        );
        let offset = match init {
            DataInit::Zeros(size) if section_kind.is_zero_fill() => object.reserve_zero_fill(section, *size, align),
            DataInit::Zeros(size) => object.append_zeros(section, *size, align),
            DataInit::Bytes { bytes, .. } => object.append(section, bytes, align),
        };
        let symbol = object.define(&data.name, binding(data.linkage), kind, section, offset, init.size());
        object.symbol_mut(symbol).visibility = visibility(data.visibility);
        data_symbols.push(Some(symbol));
        data_sections.push(Some((section, offset)));
    }
    let mut extern_names: Vec<&str> = Vec::new();
    let mut extern_index: std::collections::HashMap<&str, usize, std::hash::BuildHasherDefault<nanorust_object::FastHasher>> =
        std::collections::HashMap::default();
    let compiled_externs = compiled
        .iter()
        .flatten()
        .flat_map(|code| code.relocs.iter().map(|reloc| &reloc.target).chain(code.personality.iter()))
        .filter_map(|target| match target {
            CodeTarget::Extern(name) => Some(name.as_str()),
            CodeTarget::Symbol(_) => None,
        });
    let precompiled_externs = precompiled_sections
        .iter()
        .flat_map(|(_, _, helper)| helper.relocs.iter().map(|reloc| reloc.symbol.as_str()));
    for name in compiled_externs.chain(precompiled_externs) {
        if let std::collections::hash_map::Entry::Vacant(slot) = extern_index.entry(name) {
            slot.insert(extern_names.len());
            extern_names.push(name);
        }
    }
    let extern_symbols: Vec<SymbolId> = if extern_names.is_empty() {
        Vec::new()
    } else {
        let mut lengths = [0u64; EXTERN_LENGTH_WORDS];
        let mut long_names = false;
        for name in &extern_names {
            match lengths.get_mut(name.len() / 64) {
                Some(word) => *word |= 1 << (name.len() % 64),
                None => long_names = true,
            }
        }
        let may_extern = |name: &str| {
            lengths
                .get(name.len() / 64)
                .map_or(long_names, |word| word >> (name.len() % 64) & 1 != 0)
        };
        let mut matched: Vec<Option<SymbolId>> = vec![None; extern_names.len()];
        let functions = module.funcs.iter().map(|function| function.name.as_str()).zip(func_symbols.iter());
        let statics = module.datas.iter().map(|data| data.name.as_str()).zip(data_symbols.iter());
        for (name, symbol) in functions.chain(statics) {
            let Some(symbol) = *symbol else {
                continue;
            };
            if !may_extern(name) {
                continue;
            }
            if let Some(&at) = extern_index.get(name) {
                matched[at] = matched[at].or(Some(symbol));
            }
        }
        extern_names
            .iter()
            .zip(&matched)
            .map(|(name, found)| found.unwrap_or_else(|| object.import(name, SymbolKind::Func)))
            .collect()
    };
    let extern_symbol = |name: &str| extern_symbols[extern_index[name]];
    for (section, base, helper) in precompiled_sections {
        for reloc in &helper.relocs {
            assert!(reloc.offset + 4 <= helper.code.len() as u64);
            let relocation = Relocation {
                offset_bytes: base + reloc.offset,
                symbol: extern_symbol(reloc.symbol.as_str()),
                addend: reloc.addend,
                kind: reloc.kind,
            };
            object.add_relocation(section, relocation);
        }
    }
    for (index, code) in compiled.iter().enumerate() {
        let (Some(code), Some((section, base, _))) = (code, func_sections[index]) else {
            continue;
        };
        object.section_mut(section).relocations.reserve(code.relocs.len());
        for reloc in &code.relocs {
            if merged
                && local_branches
                && matches!(reloc.kind, RelocKind::X86Plt32 | RelocKind::Pc32)
                && let CodeTarget::Symbol(SymbolRef::Func(callee)) = reloc.target
                && module.funcs[callee.index()].linkage == Linkage::Local
                && let Some((callee_section, callee_base, _)) = func_sections[callee.index()]
                && callee_section == section
                && let Ok(value) = i32::try_from(callee_base as i64 + reloc.addend - (base + reloc.offset) as i64)
            {
                let at = (base + reloc.offset) as usize;
                let value = if nanorust_sim_core::armed(nanorust_sim_core::Canary::MergedBranchSkipsAddend) {
                    value - reloc.addend as i32
                } else {
                    value
                };
                object.section_mut(section).bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
                continue;
            }
            let symbol = match &reloc.target {
                CodeTarget::Symbol(target) => resolve(&mut object, module, &mut func_symbols, &mut data_symbols, *target),
                CodeTarget::Extern(name) => extern_symbol(name.as_str()),
            };
            let relocation = Relocation {
                offset_bytes: base + reloc.offset,
                symbol,
                addend: reloc.addend,
                kind: reloc.kind,
            };
            object.add_relocation(section, relocation);
        }
    }
    let mut personalities: Vec<Option<SymbolId>> = Vec::with_capacity(compiled.len());
    for code in compiled.iter() {
        let personality = code.as_ref().and_then(|code| {
            if code.cfi.is_empty() {
                return None;
            }
            code.personality.as_ref().map(|target| match target {
                CodeTarget::Symbol(target) => resolve(&mut object, module, &mut func_symbols, &mut data_symbols, *target),
                CodeTarget::Extern(name) => extern_symbol(name.as_str()),
            })
        });
        personalities.push(personality);
    }
    drop(extern_index);
    drop(extern_names);
    for (index, code) in compiled.iter_mut().enumerate() {
        let (Some(code), Some((_, _, code_len))) = (code, func_sections[index]) else {
            continue;
        };
        if code.cfi.is_empty() {
            continue;
        }
        let personality = personalities[index];
        let lsda = if code.call_sites.is_empty() {
            None
        } else {
            let name = &module.funcs[index].name;
            let section = sections.get(
                &mut object,
                ".gcc_except_table",
                || dotted(".gcc_except_table", name),
                SectionKind::ReadOnly,
                4,
            );
            let offset = object.append(section, &[], 4);
            let bytes = &mut object.section_mut(section).bytes;
            nanorust_object::unwind::lsda_into(&code.call_sites, bytes);
            let size_bytes = bytes.len() as u64 - offset;
            Some(object.define_owned(
                format!("__nanorust_lsda.{index}"),
                Binding::Local,
                SymbolKind::Data,
                section,
                offset,
                size_bytes,
            ))
        };
        object.add_frame(Frame {
            function: func_symbols[index].expect("compiled functions are defined"),
            size_bytes: code_len,
            cfi: if take_owned {
                std::mem::take(&mut code.cfi)
            } else {
                code.cfi.clone()
            },
            personality,
            lsda,
        });
    }
    for (index, data) in module.datas.iter().enumerate() {
        let (Some(DataInit::Bytes { relocs, .. }), Some((section, base))) = (&data.init, data_sections[index]) else {
            continue;
        };
        object.section_mut(section).relocations.reserve(relocs.len());
        for reloc in relocs {
            let relocation = Relocation {
                offset_bytes: base + u64::from(reloc.offset),
                symbol: resolve(&mut object, module, &mut func_symbols, &mut data_symbols, reloc.target),
                addend: reloc.addend,
                kind: RelocKind::Abs64,
            };
            object.add_relocation(section, relocation);
        }
    }
    for &(name, bytes) in extra {
        let section = object.add_section(name, SectionKind::Unallocated, 1);
        object.append(section, bytes, 1);
    }
    object.into_bytes().map_err(BackendError::Object)
}

fn write_object_ref(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    assert!(compiled.len() == module.funcs.len(), "one compile result per function");
    let local_branches = target.arch() == nanorust_object::Arch::X86_64;
    let mut object = Object::new(target);
    let defined = module.funcs.len() + module.datas.len();
    object.reserve(defined + OBJECT_RESERVE_SLACK, defined + OBJECT_RESERVE_SLACK);
    let mut sections = Sections::new(merged);
    let mut func_symbols: Vec<Option<SymbolId>> = Vec::with_capacity(module.funcs.len());
    let mut func_sections = Vec::with_capacity(module.funcs.len());
    let mut precompiled_sections = Vec::new();
    for (function, code) in module.funcs.iter().zip(compiled) {
        let Some(code) = code else {
            if let Some(helper) = precompiled.get(&function.name) {
                assert!(function.body.is_none(), "precompiled functions are declared without a body");
                let section = sections.get(&mut object, ".text", || dotted(".text", &function.name), SectionKind::Text, 16);
                let offset = object.append(section, &helper.code, 16);
                assert!(helper.linkage != Linkage::Import, "precompiled functions are definitions");
                let symbol = object.define(
                    &function.name,
                    binding(helper.linkage),
                    SymbolKind::Func,
                    section,
                    offset,
                    helper.code.len() as u64,
                );
                object.symbol_mut(symbol).visibility = visibility(helper.visibility);
                precompiled_sections.push((section, offset, helper));
                func_symbols.push(Some(symbol));
                func_sections.push(None);
                continue;
            }
            func_symbols.push(None);
            func_sections.push(None);
            continue;
        };
        let section = sections.get(
            &mut object,
            ".text",
            || dotted(".text", &function.name),
            SectionKind::Text,
            code.align,
        );
        if merged && object.section(section).bytes.capacity() == 0 {
            let text_bytes: usize = compiled.iter().flatten().map(|code| code.code.len() + code.align as usize).sum();
            let relocations: usize = compiled.iter().flatten().map(|code| code.relocs.len()).sum();
            let reserved = object.section_mut(section);
            reserved.bytes.reserve(text_bytes);
            reserved.relocations.reserve(relocations);
        }
        let offset = object.append(section, &code.code, code.align);
        let symbol = object.define(
            &function.name,
            binding(function.linkage),
            SymbolKind::Func,
            section,
            offset,
            code.code.len() as u64,
        );
        object.symbol_mut(symbol).visibility = visibility(function.visibility);
        func_symbols.push(Some(symbol));
        func_sections.push(Some((section, offset)));
    }
    let mut data_symbols: Vec<Option<SymbolId>> = Vec::with_capacity(module.datas.len());
    let mut data_sections = Vec::with_capacity(module.datas.len());
    for data in &module.datas {
        let kind = if data.tls { SymbolKind::Tls } else { SymbolKind::Data };
        let Some(init) = &data.init else {
            data_symbols.push(None);
            data_sections.push(None);
            continue;
        };
        let align = u64::from(data.align);
        let (prefix, section_kind) = match (init, data.tls, data.mutable) {
            (DataInit::Zeros(_), true, _) => (".tbss", SectionKind::TlsZeroFill),
            (DataInit::Bytes { .. }, true, _) => (".tdata", SectionKind::TlsData),
            (DataInit::Zeros(_), false, true) => (".bss", SectionKind::ZeroFill),
            (DataInit::Zeros(_), false, false) => (".rodata", SectionKind::ReadOnly),
            (DataInit::Bytes { .. }, false, true) => (".data", SectionKind::Data),
            (DataInit::Bytes { relocs, .. }, false, false) if !relocs.is_empty() => (".data.rel.ro", SectionKind::ReadOnlyRelocated),
            (DataInit::Bytes { .. }, false, false) => (".rodata", SectionKind::ReadOnly),
        };
        let custom = data.section.as_deref();
        let section_kind = match custom {
            None => section_kind,
            Some(name) if name == ".init_array" || name.starts_with(".init_array.") => SectionKind::InitArray,
            Some(name) if name == ".fini_array" || name.starts_with(".fini_array.") => SectionKind::FiniArray,
            Some(name) if name.contains("__mod_init_func") => SectionKind::InitArray,
            Some(name) if name.contains("__mod_term_func") => SectionKind::FiniArray,
            Some(name) if section_kind.is_zero_fill() => {
                return Err(BackendError::Unsupported {
                    symbol: data.name.clone(),
                    what: format!("zero-filled static in section {name}"),
                });
            }
            Some(_) => section_kind,
        };
        let merged_name = custom.unwrap_or(prefix);
        let section = sections.get(
            &mut object,
            merged_name,
            || match custom {
                None => dotted(prefix, &data.name),
                Some(name) => name.to_string(),
            },
            section_kind,
            align,
        );
        let offset = match init {
            DataInit::Zeros(size) if section_kind.is_zero_fill() => object.reserve_zero_fill(section, *size, align),
            DataInit::Zeros(size) => object.append_zeros(section, *size, align),
            DataInit::Bytes { bytes, .. } => object.append(section, bytes, align),
        };
        let symbol = object.define(&data.name, binding(data.linkage), kind, section, offset, init.size());
        object.symbol_mut(symbol).visibility = visibility(data.visibility);
        data_symbols.push(Some(symbol));
        data_sections.push(Some((section, offset)));
    }
    let mut extern_names: Vec<&str> = Vec::new();
    let mut extern_index: std::collections::HashMap<&str, usize, std::hash::BuildHasherDefault<nanorust_object::FastHasher>> =
        std::collections::HashMap::default();
    let compiled_externs = compiled
        .iter()
        .flatten()
        .flat_map(|code| code.relocs.iter().map(|reloc| &reloc.target).chain(code.personality.iter()))
        .filter_map(|target| match target {
            CodeTarget::Extern(name) => Some(name.as_str()),
            CodeTarget::Symbol(_) => None,
        });
    let precompiled_externs = precompiled_sections
        .iter()
        .flat_map(|(_, _, helper)| helper.relocs.iter().map(|reloc| reloc.symbol.as_str()));
    for name in compiled_externs.chain(precompiled_externs) {
        if let std::collections::hash_map::Entry::Vacant(slot) = extern_index.entry(name) {
            slot.insert(extern_names.len());
            extern_names.push(name);
        }
    }
    let extern_symbols: Vec<SymbolId> = if extern_names.is_empty() {
        Vec::new()
    } else {
        let mut lengths = [0u64; EXTERN_LENGTH_WORDS];
        let mut long_names = false;
        for name in &extern_names {
            match lengths.get_mut(name.len() / 64) {
                Some(word) => *word |= 1 << (name.len() % 64),
                None => long_names = true,
            }
        }
        let may_extern = |name: &str| {
            lengths
                .get(name.len() / 64)
                .map_or(long_names, |word| word >> (name.len() % 64) & 1 != 0)
        };
        let mut matched: Vec<Option<SymbolId>> = vec![None; extern_names.len()];
        let functions = module.funcs.iter().map(|function| function.name.as_str()).zip(func_symbols.iter());
        let statics = module.datas.iter().map(|data| data.name.as_str()).zip(data_symbols.iter());
        for (name, symbol) in functions.chain(statics) {
            let Some(symbol) = *symbol else {
                continue;
            };
            if !may_extern(name) {
                continue;
            }
            if let Some(&at) = extern_index.get(name) {
                matched[at] = matched[at].or(Some(symbol));
            }
        }
        extern_names
            .iter()
            .zip(&matched)
            .map(|(name, found)| found.unwrap_or_else(|| object.import(name, SymbolKind::Func)))
            .collect()
    };
    let extern_symbol = |name: &str| extern_symbols[extern_index[name]];
    for (section, base, helper) in precompiled_sections {
        for reloc in &helper.relocs {
            assert!(reloc.offset + 4 <= helper.code.len() as u64);
            let relocation = Relocation {
                offset_bytes: base + reloc.offset,
                symbol: extern_symbol(reloc.symbol.as_str()),
                addend: reloc.addend,
                kind: reloc.kind,
            };
            object.add_relocation(section, relocation);
        }
    }
    for (index, code) in compiled.iter().enumerate() {
        let (Some(code), Some((section, base))) = (code, func_sections[index]) else {
            continue;
        };
        object.section_mut(section).relocations.reserve(code.relocs.len());
        for reloc in &code.relocs {
            if merged
                && local_branches
                && matches!(reloc.kind, RelocKind::X86Plt32 | RelocKind::Pc32)
                && let CodeTarget::Symbol(SymbolRef::Func(callee)) = reloc.target
                && module.funcs[callee.index()].linkage == Linkage::Local
                && let Some((callee_section, callee_base)) = func_sections[callee.index()]
                && callee_section == section
                && let Ok(value) = i32::try_from(callee_base as i64 + reloc.addend - (base + reloc.offset) as i64)
            {
                let at = (base + reloc.offset) as usize;
                let value = if nanorust_sim_core::armed(nanorust_sim_core::Canary::MergedBranchSkipsAddend) {
                    value - reloc.addend as i32
                } else {
                    value
                };
                object.section_mut(section).bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
                continue;
            }
            let symbol = match &reloc.target {
                CodeTarget::Symbol(target) => resolve(&mut object, module, &mut func_symbols, &mut data_symbols, *target),
                CodeTarget::Extern(name) => extern_symbol(name.as_str()),
            };
            let relocation = Relocation {
                offset_bytes: base + reloc.offset,
                symbol,
                addend: reloc.addend,
                kind: reloc.kind,
            };
            object.add_relocation(section, relocation);
        }
    }
    for (index, code) in compiled.iter().enumerate() {
        let Some(code) = code else {
            continue;
        };
        if code.cfi.is_empty() {
            continue;
        }
        let personality = code.personality.as_ref().map(|target| match target {
            CodeTarget::Symbol(target) => resolve(&mut object, module, &mut func_symbols, &mut data_symbols, *target),
            CodeTarget::Extern(name) => extern_symbol(name.as_str()),
        });
        let lsda = if code.call_sites.is_empty() {
            None
        } else {
            let name = &module.funcs[index].name;
            let section = sections.get(
                &mut object,
                ".gcc_except_table",
                || dotted(".gcc_except_table", name),
                SectionKind::ReadOnly,
                4,
            );
            let offset = object.append(section, &[], 4);
            let bytes = &mut object.section_mut(section).bytes;
            nanorust_object::unwind::lsda_into(&code.call_sites, bytes);
            let size_bytes = bytes.len() as u64 - offset;
            Some(object.define_owned(
                format!("__nanorust_lsda.{index}"),
                Binding::Local,
                SymbolKind::Data,
                section,
                offset,
                size_bytes,
            ))
        };
        object.add_frame(Frame {
            function: func_symbols[index].expect("compiled functions are defined"),
            size_bytes: code.code.len() as u64,
            cfi: code.cfi.clone(),
            personality,
            lsda,
        });
    }
    for (index, data) in module.datas.iter().enumerate() {
        let (Some(DataInit::Bytes { relocs, .. }), Some((section, base))) = (&data.init, data_sections[index]) else {
            continue;
        };
        object.section_mut(section).relocations.reserve(relocs.len());
        for reloc in relocs {
            let relocation = Relocation {
                offset_bytes: base + u64::from(reloc.offset),
                symbol: resolve(&mut object, module, &mut func_symbols, &mut data_symbols, reloc.target),
                addend: reloc.addend,
                kind: RelocKind::Abs64,
            };
            object.add_relocation(section, relocation);
        }
    }
    for (name, bytes) in extra {
        let section = object.add_section(name, SectionKind::Unallocated, EXTRA_SECTION_ALIGN_BYTES);
        object.append(section, bytes, EXTRA_SECTION_ALIGN_BYTES);
    }
    object.into_bytes().map_err(BackendError::Object)
}
