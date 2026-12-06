use crate::Fallible;
use nanorust_ir::{FuncId, Module, parse_module};
use nanorust_x86_64::{Compiler, Phase};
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

#[derive(Clone, Copy, Default)]
struct Round {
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

fn measure(corpus: &Corpus, rounds: u64) -> (Round, u64, u64, u64, u64, u64) {
    let mut compiler = Compiler::new();
    let mut best: Option<Round> = None;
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
                let start = Instant::now();
                let mut lowered = start;
                let mut allocated = start;
                let result = compiler.compile_function_observed(module, FuncId::new(index), &mut |phase| match phase {
                    Phase::Lowered => {
                        lowered = Instant::now();
                        allocations_lowered = ALLOCATIONS.load(Ordering::Relaxed);
                    }
                    Phase::Allocated => {
                        allocated = Instant::now();
                        allocations_allocated = ALLOCATIONS.load(Ordering::Relaxed);
                    }
                });
                let end = Instant::now();
                let allocations_end = ALLOCATIONS.load(Ordering::Relaxed);
                times.lower_allocations += allocations_lowered - allocations_start;
                times.regalloc_allocations += allocations_allocated - allocations_lowered;
                times.emit_allocations += allocations_end - allocations_allocated;
                match result {
                    Ok(code) => {
                        code_bytes += code.code.len() as u64;
                        times.lower_ns += (lowered - start).as_nanos();
                        times.regalloc_ns += (allocated - lowered).as_nanos();
                        times.emit_ns += (end - allocated).as_nanos();
                    }
                    Err(_) => unsupported += 1,
                }
            }
        }
        if round + 1 == rounds {
            allocations = ALLOCATIONS.load(Ordering::Relaxed) - before;
        }
        if best.is_none_or(|best| times.total() < best.total()) {
            best = Some(times);
        }
    }
    (best.unwrap_or_default(), functions, ir_insts, code_bytes, unsupported, allocations)
}

fn per_second(count: u64, nanos: u128) -> u128 {
    (u128::from(count) * 1_000_000_000).checked_div(nanos).unwrap_or(0)
}

pub fn run(args: &[String]) -> Fallible<()> {
    let mut dirs: Vec<PathBuf> = Vec::new();
    let mut opts = vec![Opt::None, Opt::Speed];
    let mut rounds = ROUNDS_DEFAULT;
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
            let (best, functions, ir_insts, code_bytes, unsupported, allocations) = measure(&corpus, rounds);
            let total = best.total();
            let name = dir
                .file_name()
                .map_or_else(|| dir.display().to_string(), |name| name.to_string_lossy().into_owned());
            let per_function = |count: u64| count as f64 / functions.max(1) as f64;
            println!(
                "bound component=x86_64 ir={name} opt={} modules={} rejected={} functions={functions} unsupported={unsupported} ir_insts={ir_insts} code_bytes={code_bytes} total_ms={:.1} lower_ms={:.1} regalloc_ms={:.1} emit_ms={:.1} ns_per_ir_inst={:.1} ir_insts_per_s={} code_bytes_per_s={} functions_per_s={} allocations_per_function={:.2} lower_allocations={:.2} regalloc_allocations={:.2} emit_allocations={:.2}",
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
            );
        }
    }
    Ok(())
}
