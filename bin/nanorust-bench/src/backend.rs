use crate::Fallible;
use nanorust_ir::{FuncId, Module, parse_module};
use std::alloc::{GlobalAlloc, Layout, System};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

pub const ROUNDS_DEFAULT: u64 = 3;
pub const ROUNDS_MAX: u64 = 100;

struct Counting;

static ALLOCATIONS: AtomicU64 = AtomicU64::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.realloc(pointer, layout, size) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        unsafe { System.dealloc(pointer, layout) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Opt {
    None,
    Speed,
}

impl Opt {
    fn name(self) -> &'static str {
        match self {
            Opt::None => "none",
            Opt::Speed => "speed",
        }
    }
}

struct Counter {
    file: Option<std::fs::File>,
}

impl Counter {
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    fn open() -> Counter {
        use std::os::fd::FromRawFd;

        const PERF_ATTR_WORDS: usize = 16;
        const PERF_COUNT_HW_INSTRUCTIONS: u64 = 1;
        const PERF_EXCLUDE_KERNEL: u64 = 1 << 5;
        const PERF_EXCLUDE_HV: u64 = 1 << 6;
        const PERF_EVENT_OPEN_SYSCALL: i64 = 298;
        const PERF_FLAG_FD_CLOEXEC: u64 = 8;

        let mut attr = [0u64; PERF_ATTR_WORDS];
        attr[0] = (PERF_ATTR_WORDS as u64 * 8) << 32;
        attr[1] = PERF_COUNT_HW_INSTRUCTIONS;
        attr[5] = PERF_EXCLUDE_KERNEL | PERF_EXCLUDE_HV;
        let result: i64;
        unsafe {
            std::arch::asm!(
                "syscall",
                inlateout("rax") PERF_EVENT_OPEN_SYSCALL => result,
                in("rdi") attr.as_ptr(),
                in("rsi") 0i64,
                in("rdx") -1i64,
                in("r10") -1i64,
                in("r8") PERF_FLAG_FD_CLOEXEC,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack)
            );
        }
        let file = (result >= 0).then(|| unsafe { std::fs::File::from_raw_fd(result as i32) });
        Counter { file }
    }

    #[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
    fn open() -> Counter {
        Counter { file: None }
    }

    fn read(&mut self) -> u64 {
        use std::io::Read;
        let Some(file) = &mut self.file else {
            return 0;
        };
        let mut bytes = [0u8; 8];
        match file.read_exact(&mut bytes) {
            Ok(()) => u64::from_le_bytes(bytes),
            Err(_) => 0,
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Round {
    lower_instructions: u64,
    regalloc_instructions: u64,
    emit_instructions: u64,
    lower_ns: u128,
    regalloc_ns: u128,
    emit_ns: u128,
    lower_allocations: u64,
    regalloc_allocations: u64,
    emit_allocations: u64,
}

impl Round {
    fn total(self) -> u128 {
        self.lower_ns + self.regalloc_ns + self.emit_ns
    }

    fn instructions(self) -> u64 {
        self.lower_instructions + self.regalloc_instructions + self.emit_instructions
    }
}

struct Corpus {
    modules: Vec<Module>,
    rejected: u64,
}

fn load(dir: &Path, opt: Opt) -> Fallible<Corpus> {
    let mut paths: Vec<PathBuf> = std::fs::read_dir(dir)
        .map_err(|error| format!("ir dir {}: {error}", dir.display()))?
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|path| path.extension().is_some_and(|extension| extension == "nir"))
        .collect();
    paths.sort();
    let mut modules = Vec::with_capacity(paths.len());
    let mut rejected = 0;
    for path in &paths {
        let text = std::fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
        match parse_module(&text) {
            Ok(mut module) => {
                if opt == Opt::Speed {
                    nanorust_opt::optimize(&mut module);
                }
                modules.push(module);
            }
            Err(_) => rejected += 1,
        }
    }
    Ok(Corpus { modules, rejected })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    X86_64,
    Template,
    Aarch64,
    Aarch64Local,
    TemplateAarch64,
}

impl Target {
    fn name(self) -> &'static str {
        match self {
            Target::X86_64 => "x86_64",
            Target::Template => "template",
            Target::Aarch64 => "aarch64",
            Target::Aarch64Local => "aarch64-local",
            Target::TemplateAarch64 => "template-aarch64",
        }
    }
}

enum Backend {
    X86_64(Box<nanorust_x86_64::Compiler>),
    Template(Box<nanorust_x86_64::Compiler>),
    Aarch64(Box<nanorust_aarch64::Compiler>),
    TemplateAarch64(Box<nanorust_template::a64::Compiler>, Box<nanorust_aarch64::Compiler>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Lowered,
    Allocated,
}

impl Backend {
    fn new(target: Target) -> Backend {
        match target {
            Target::X86_64 => Backend::X86_64(Box::new(nanorust_x86_64::Compiler::new())),
            Target::Template => Backend::Template(Box::new(nanorust_x86_64::Compiler::new())),
            Target::Aarch64 => Backend::Aarch64(Box::new(nanorust_aarch64::Compiler::new(nanorust_aarch64::Abi::Aapcs64))),
            Target::Aarch64Local => {
                let mut compiler = nanorust_aarch64::Compiler::new(nanorust_aarch64::Abi::Aapcs64);
                compiler.local = true;
                Backend::Aarch64(Box::new(compiler))
            }
            Target::TemplateAarch64 => {
                let mut compiler = nanorust_aarch64::Compiler::new(nanorust_aarch64::Abi::Aapcs64);
                compiler.local = true;
                Backend::TemplateAarch64(Box::new(nanorust_template::a64::Compiler::new()), Box::new(compiler))
            }
        }
    }

    fn compile(&mut self, module: &Module, func: FuncId, observe: &mut dyn FnMut(Phase)) -> Option<usize> {
        match self {
            Backend::X86_64(compiler) => compiler
                .compile_function_observed(module, func, &mut |phase| {
                    observe(match phase {
                        nanorust_x86_64::Phase::Lowered => Phase::Lowered,
                        nanorust_x86_64::Phase::Allocated => Phase::Allocated,
                    })
                })
                .ok()
                .map(|code| code.code.len()),
            Backend::Template(compiler) => match nanorust_template::compile_function(module, func) {
                Ok(code) => Some(code.code.len()),
                Err(_) => compiler.compile_function(module, func).ok().map(|code| code.code.len()),
            },
            Backend::TemplateAarch64(template, compiler) => match template.compile_function(module, func) {
                Ok(code) => Some(code.code.len()),
                Err(_) => compiler.compile_function(module, func).ok().map(|code| code.code.len()),
            },
            Backend::Aarch64(compiler) => compiler
                .compile_function_observed(module, func, &mut |phase| {
                    observe(match phase {
                        nanorust_aarch64::Phase::Lowered => Phase::Lowered,
                        nanorust_aarch64::Phase::Allocated => Phase::Allocated,
                    })
                })
                .ok()
                .map(|code| code.code.len()),
        }
    }
}

fn measure(corpus: &Corpus, rounds: u64, target: Target) -> (Round, Round, u64, u64, u64, u64, u64) {
    let mut compiler = Backend::new(target);
    let mut counter = Counter::open();
    let mut best: Option<Round> = None;
    let mut fewest: Option<Round> = None;
    let mut functions = 0u64;
    let mut ir_insts = 0u64;
    let mut code_bytes = 0u64;
    let mut unsupported = 0u64;
    let mut allocations = 0u64;
    for round in 0..rounds {
        let mut times = Round::default();
        functions = 0;
        ir_insts = 0;
        code_bytes = 0;
        unsupported = 0;
        let before = ALLOCATIONS.load(Ordering::Relaxed);
        for module in &corpus.modules {
            for (index, function) in module.funcs.iter().enumerate() {
                let Some(body) = &function.body else {
                    continue;
                };
                functions += 1;
                ir_insts += body
                    .layout
                    .iter()
                    .map(|block| body.blocks[block.index()].insts.len() as u64)
                    .sum::<u64>();
                let allocations_start = ALLOCATIONS.load(Ordering::Relaxed);
                let mut allocations_lowered = allocations_start;
                let mut allocations_allocated = allocations_start;
                let instructions_start = counter.read();
                let mut instructions_lowered = instructions_start;
                let mut instructions_allocated = instructions_start;
                let start = Instant::now();
                let mut lowered = start;
                let mut allocated = start;
                let result = compiler.compile(module, FuncId::new(index), &mut |phase| match phase {
                    Phase::Lowered => {
                        lowered = Instant::now();
                        instructions_lowered = counter.read();
                        allocations_lowered = ALLOCATIONS.load(Ordering::Relaxed);
                    }
                    Phase::Allocated => {
                        allocated = Instant::now();
                        instructions_allocated = counter.read();
                        allocations_allocated = ALLOCATIONS.load(Ordering::Relaxed);
                    }
                });
                let end = Instant::now();
                let instructions_end = counter.read();
                times.lower_instructions += instructions_lowered - instructions_start;
                times.regalloc_instructions += instructions_allocated - instructions_lowered;
                times.emit_instructions += instructions_end - instructions_allocated;
                let allocations_end = ALLOCATIONS.load(Ordering::Relaxed);
                times.lower_allocations += allocations_lowered - allocations_start;
                times.regalloc_allocations += allocations_allocated - allocations_lowered;
                times.emit_allocations += allocations_end - allocations_allocated;
                match result {
                    Some(bytes) => {
                        code_bytes += bytes as u64;
                        times.lower_ns += (lowered - start).as_nanos();
                        times.regalloc_ns += (allocated - lowered).as_nanos();
                        times.emit_ns += (end - allocated).as_nanos();
                    }
                    None => unsupported += 1,
                }
            }
        }
        if round + 1 == rounds {
            allocations = ALLOCATIONS.load(Ordering::Relaxed) - before;
        }
        if best.is_none_or(|best| times.total() < best.total()) {
            best = Some(times);
        }
        if fewest.is_none_or(|fewest| times.instructions() < fewest.instructions()) {
            fewest = Some(times);
        }
    }
    (
        best.unwrap_or_default(),
        fewest.unwrap_or_default(),
        functions,
        ir_insts,
        code_bytes,
        unsupported,
        allocations,
    )
}

fn per_second(count: u64, nanos: u128) -> u128 {
    (u128::from(count) * 1_000_000_000).checked_div(nanos).unwrap_or(0)
}

fn object_target(target: Target) -> nanorust_backend::Target {
    match target {
        Target::X86_64 | Target::Template => nanorust_backend::Target::X86_64Linux,
        Target::Aarch64 | Target::Aarch64Local | Target::TemplateAarch64 => nanorust_backend::Target::Aarch64Linux,
    }
}

fn report_template_coverage(corpus: &Corpus, name: &str, opt: Opt, target: Target) {
    if !matches!(target, Target::Template | Target::TemplateAarch64) {
        return;
    }
    let mut a64 = (target == Target::TemplateAarch64).then(nanorust_template::a64::Compiler::new);
    let mut total = 0u64;
    let mut hits = 0u64;
    let mut hit_insts = 0u64;
    let mut total_insts = 0u64;
    let mut reasons: std::collections::BTreeMap<&'static str, (u64, u64)> = std::collections::BTreeMap::new();
    for module in &corpus.modules {
        for (index, function) in module.funcs.iter().enumerate() {
            let Some(body) = &function.body else {
                continue;
            };
            let insts = body
                .layout
                .iter()
                .map(|block| body.blocks[block.index()].insts.len() as u64)
                .sum::<u64>();
            total += 1;
            total_insts += insts;
            let func = FuncId::new(index);
            let outcome = match &mut a64 {
                Some(compiler) => compiler.compile_function(module, func).map(|_| ()),
                None => nanorust_template::compile_function(module, func).map(|_| ()),
            };
            match outcome {
                Ok(()) => {
                    hits += 1;
                    hit_insts += insts;
                }
                Err(error) => {
                    let entry = reasons.entry(error.what).or_default();
                    entry.0 += 1;
                    entry.1 += insts;
                }
            }
        }
    }
    let pct_funcs = 100.0 * hits as f64 / total.max(1) as f64;
    let pct_insts = 100.0 * hit_insts as f64 / total_insts.max(1) as f64;
    println!(
        "template-coverage component={} ir={name} opt={} funcs={hits}/{total} ({pct_funcs:.2}%) ir_insts={hit_insts}/{total_insts} ({pct_insts:.2}%)",
        target.name(),
        opt.name(),
    );
    let mut ranked: Vec<(&'static str, u64, u64)> = reasons.into_iter().map(|(reason, (f, i))| (reason, f, i)).collect();
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| b.2.cmp(&a.2)).then_with(|| a.0.cmp(b.0)));
    for (reason, funcs, insts) in ranked.into_iter().take(20) {
        println!(
            "template-fallback component={} ir={name} funcs={funcs} ir_insts={insts} reason={reason}",
            target.name()
        );
    }
}

fn measure_objects(corpus: &Corpus, rounds: u64, target: Target, opt: Opt, merged: bool) -> (u128, u64, u64, u64) {
    let object = object_target(target);
    let level = match (opt, target) {
        (Opt::Speed, _) => nanorust_backend::OptLevel::Speed,
        (Opt::None, Target::Template | Target::TemplateAarch64) => nanorust_backend::OptLevel::Template,
        (Opt::None, _) => nanorust_backend::OptLevel::None,
    };
    let mut generator = nanorust_backend::code_generator(object);
    let compiled: Vec<Vec<Option<nanorust_backend::CompiledFunction>>> = corpus
        .modules
        .iter()
        .map(|module| {
            (0..module.funcs.len())
                .map(|index| match module.funcs[index].body {
                    Some(_) => generator.compile_function(module, FuncId::new(index), level).ok(),
                    None => None,
                })
                .collect()
        })
        .collect();
    let mut best = u128::MAX;
    let mut bytes = 0u64;
    let mut allocations = 0u64;
    let functions = compiled.iter().flatten().filter(|code| code.is_some()).count() as u64;
    for _ in 0..rounds {
        bytes = 0;
        let before = ALLOCATIONS.load(Ordering::Relaxed);
        let start = Instant::now();
        for (module, code) in corpus.modules.iter().zip(&compiled) {
            let none = std::collections::BTreeMap::new();
            if let Ok(written) = nanorust_backend::write_object_sections(module, object, code, &none, merged) {
                bytes += written.len() as u64;
            }
        }
        best = best.min(start.elapsed().as_nanos());
        allocations = ALLOCATIONS.load(Ordering::Relaxed) - before;
    }
    (best, functions, bytes, allocations)
}

pub fn run(args: &[String]) -> Fallible<()> {
    let mut dirs: Vec<PathBuf> = Vec::new();
    let mut opts = vec![Opt::None, Opt::Speed];
    let mut rounds = ROUNDS_DEFAULT;
    let mut targets = vec![Target::X86_64];
    let mut index = 0;
    while index < args.len() {
        let flag = args[index].as_str();
        let value = args.get(index + 1).cloned().ok_or_else(|| format!("{flag} needs a value"))?;
        match flag {
            "--ir" => dirs.extend(value.split(',').filter(|part| !part.is_empty()).map(PathBuf::from)),
            "--opt" => {
                opts = value
                    .split(',')
                    .map(|name| match name {
                        "none" => Ok(Opt::None),
                        "speed" => Ok(Opt::Speed),
                        other => Err(format!("--opt takes none or speed, not {other:?}")),
                    })
                    .collect::<Fallible<_>>()?
            }
            "--target" => {
                targets = value
                    .split(',')
                    .map(|name| match name {
                        "x86_64" => Ok(Target::X86_64),
                        "template" => Ok(Target::Template),
                        "aarch64" => Ok(Target::Aarch64),
                        "aarch64-local" => Ok(Target::Aarch64Local),
                        "template-aarch64" => Ok(Target::TemplateAarch64),
                        other => Err(format!("--target takes x86_64 or aarch64, not {other:?}")),
                    })
                    .collect::<Fallible<_>>()?
            }
            "--rounds" => rounds = value.parse::<u64>().map_err(|_| format!("{value:?} is not a number"))?,
            other => return Err(format!("unknown backend argument {other:?}")),
        }
        index += 2;
    }
    if dirs.is_empty() {
        return Err("backend needs --ir DIR (modules dumped with NANORUST_DUMP_IR)".to_string());
    }
    if rounds == 0 || rounds > ROUNDS_MAX {
        return Err(format!("--rounds must be in 1..={ROUNDS_MAX}"));
    }
    for dir in &dirs {
        for &opt in &opts {
            let corpus = load(dir, opt)?;
            for &target in &targets {
                let (best, fewest, functions, ir_insts, code_bytes, unsupported, allocations) = measure(&corpus, rounds, target);
                let per_ir = |count: u64| count as f64 / ir_insts.max(1) as f64;
                let total = best.total();
                let name = dir
                    .file_name()
                    .map_or_else(|| dir.display().to_string(), |name| name.to_string_lossy().into_owned());
                let per_function = |count: u64| count as f64 / functions.max(1) as f64;
                report_template_coverage(&corpus, &name, opt, target);
                println!(
                    "bound component={} ir={name} opt={} modules={} rejected={} functions={functions} unsupported={unsupported} ir_insts={ir_insts} code_bytes={code_bytes} total_ms={:.1} lower_ms={:.1} regalloc_ms={:.1} emit_ms={:.1} ns_per_ir_inst={:.1} ir_insts_per_s={} code_bytes_per_s={} functions_per_s={} allocations_per_function={:.2} lower_allocations={:.2} regalloc_allocations={:.2} emit_allocations={:.2} insns_per_ir_inst={:.1} lower_insns_per_ir_inst={:.1} regalloc_insns_per_ir_inst={:.1} emit_insns_per_ir_inst={:.1}",
                    target.name(),
                    opt.name(),
                    corpus.modules.len(),
                    corpus.rejected,
                    total as f64 / 1e6,
                    best.lower_ns as f64 / 1e6,
                    best.regalloc_ns as f64 / 1e6,
                    best.emit_ns as f64 / 1e6,
                    total as f64 / ir_insts.max(1) as f64,
                    per_second(ir_insts, total),
                    per_second(code_bytes, total),
                    per_second(functions, total),
                    allocations as f64 / functions.max(1) as f64,
                    per_function(best.lower_allocations),
                    per_function(best.regalloc_allocations),
                    per_function(best.emit_allocations),
                    per_ir(fewest.instructions()),
                    per_ir(fewest.lower_instructions),
                    per_ir(fewest.regalloc_instructions),
                    per_ir(fewest.emit_instructions),
                );
                for (merged, suffix) in [(false, "object"), (true, "object-merged")] {
                    let (object_ns, written_functions, object_bytes, object_allocations) =
                        measure_objects(&corpus, rounds, target, opt, merged);
                    println!(
                        "bound component={}-{suffix} ir={name} opt={} functions={written_functions} object_bytes={object_bytes} object_ms={:.1} ns_per_function={:.0} allocations_per_function={:.2}",
                        target.name(),
                        opt.name(),
                        object_ns as f64 / 1e6,
                        object_ns as f64 / written_functions.max(1) as f64,
                        object_allocations as f64 / written_functions.max(1) as f64,
                    );
                }
            }
        }
    }
    Ok(())
}
