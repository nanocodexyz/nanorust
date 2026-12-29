mod alias;
mod cfg;
mod cfgopt;
mod cluster;
mod compact;
mod cond;
mod dce;
mod dse;
mod escape;
mod fill;
mod fold;
mod gvn;
mod inline;
mod ipcp;
mod licm;
mod memcmp;
mod slotcolor;
mod sroa;
mod unroll;
mod util;
mod vecopt;

use nanorust_index::IndexVec;
use nanorust_ir::{Block, Body, FuncId, Module, ParamKind};
use nanorust_sim_core::{Canary, armed};

pub const LATE_ROUNDS_MAX: u32 = 2;
pub const SIMPLIFY_INSTS_MAX: usize = 256;
pub const SIMPLIFY_ROUNDS: usize = 2;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum OptProfile {
    #[default]
    Speed,
    Size,
    SizeMin,
}

impl OptProfile {
    pub const fn is_size(self) -> bool {
        !matches!(self, Self::Speed)
    }
}

#[derive(Clone, Default)]
pub struct ExternalFacts {
    pub readonly: Vec<bool>,
    pub nounwind: Vec<bool>,
    pub nocapture: Vec<u64>,
}

pub fn compute_readonly(module: &Module) -> Vec<bool> {
    alias::compute_readonly(module)
}

pub fn compute_readonly_with_external(module: &Module, ext_readonly: &[bool]) -> Vec<bool> {
    alias::compute_readonly_with_external(module, ext_readonly)
}

pub fn compute_nounwind(module: &Module) -> Vec<bool> {
    inline::compute_nounwind(module)
}

pub fn compute_nounwind_with_external(module: &Module, ext_nounwind: &[bool]) -> Vec<bool> {
    inline::compute_nounwind_with_external(module, ext_nounwind)
}

pub fn compute_nocapture(module: &Module) -> Vec<u64> {
    alias::compute_nocapture(module)
}

pub fn compute_nocapture_with_external(module: &Module, ext_nocapture: &[u64]) -> Vec<u64> {
    alias::compute_nocapture_with_external(module, ext_nocapture)
}

pub fn preopt_name_flags(name: &str) -> u8 {
    let mut flags = 0u8;
    if cfgopt::is_cold_symbol(name) {
        flags |= 1 << 0;
    }
    if inline::is_known_nounwind_extern(name) {
        flags |= 1 << 1;
    }
    if alias::is_readonly_import(name) {
        flags |= 1 << 2;
    }
    if name.contains("drop_in_place") {
        flags |= 1 << 3;
    }
    if name == "_Unwind_Resume" {
        flags |= 1 << 4;
    }
    flags
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Pass {
    Fold,
    Dce,
    Cfg,
    Sroa,
    Gvn,
    Inline,
    Cond,
    Licm,
    Unroll,
    Thread,
    Fill,
    Escape,
    Compact,
    Cluster,
}

impl Pass {
    pub const ALL: &[Pass] = &[
        Pass::Fold,
        Pass::Dce,
        Pass::Cfg,
        Pass::Sroa,
        Pass::Gvn,
        Pass::Inline,
        Pass::Cond,
        Pass::Licm,
        Pass::Unroll,
        Pass::Thread,
        Pass::Fill,
        Pass::Escape,
        Pass::Compact,
        Pass::Cluster,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Pass::Fold => "fold",
            Pass::Dce => "dce",
            Pass::Cfg => "cfg",
            Pass::Sroa => "sroa",
            Pass::Gvn => "gvn",
            Pass::Inline => "inline",
            Pass::Cond => "cond",
            Pass::Licm => "licm",
            Pass::Unroll => "unroll",
            Pass::Thread => "thread",
            Pass::Fill => "fill",
            Pass::Escape => "escape",
            Pass::Compact => "compact",
            Pass::Cluster => "cluster",
        }
    }

    pub fn from_name(name: &str) -> Option<Pass> {
        Pass::ALL.iter().copied().find(|pass| pass.name() == name)
    }
}

pub trait Observer {
    fn before(&mut self, pass: Pass);
    fn after(&mut self, pass: Pass, changed: bool);
}

pub struct Quiet;

impl Observer for Quiet {
    fn before(&mut self, _pass: Pass) {}
    fn after(&mut self, _pass: Pass, _changed: bool) {}
}

pub fn noalias_params_into(module: &Module, func: FuncId, out: &mut Vec<Option<u32>>) {
    out.clear();
    out.extend(module.func(func).sig.params.iter().map(|param| match param.kind {
        ParamKind::NoAlias { bytes } => Some(bytes),
        ParamKind::Sret => Some(0),
        _ => None,
    }));
}

pub fn noalias_params(module: &Module, func: FuncId) -> Vec<Option<u32>> {
    let mut out = Vec::with_capacity(module.func(func).sig.params.len());
    noalias_params_into(module, func, &mut out);
    out
}

thread_local! {
    static NOALIAS_SCRATCH: std::cell::RefCell<Vec<Option<u32>>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn sret_param_of(module: &Module, func: FuncId, body: &Body) -> Option<nanorust_ir::Value> {
    let idx = module
        .func(func)
        .sig
        .params
        .iter()
        .position(|p| matches!(p.kind, ParamKind::Sret))?;
    body.blocks.get(body.entry()).and_then(|b| b.params.get(idx).copied())
}

pub fn run_function_pass(module: &Module, body: &mut Body, pass: Pass, noalias: &[Option<u32>]) -> bool {
    body.resolve_aliases();
    match pass {
        Pass::Fold => fold::run(module, body),
        Pass::Dce => dce::run(body),
        Pass::Cfg => cfgopt::run_with_facts(module, body, noalias),
        Pass::Sroa => sroa::run(body),
        Pass::Gvn => gvn::run(module, body, noalias),
        Pass::Cond => cond::run_with_noalias(body, noalias),
        Pass::Licm => licm::run(module, body, noalias),
        Pass::Unroll => unroll::run_with_module(module, body),
        Pass::Thread => cfgopt::thread_pass(body),
        Pass::Fill => fill::run(body),
        Pass::Escape => escape::run(module, body, &[]),
        Pass::Compact => compact::run(body),
        Pass::Cluster => cluster::run(body),
        Pass::Inline => false,
    }
}

pub fn run_pass(module: &mut Module, pass: Pass) {
    if pass == Pass::Inline {
        resolve_all(module);
        inline::run(module, &mut |_, _, _, _| {});
        return;
    }
    let escape_nc = if pass == Pass::Escape {
        escape::compute_escape_nocapture(module, &[])
    } else {
        escape::EscapeNocapture::default()
    };
    let mut noalias = Vec::new();
    for index in 0..module.funcs.len() {
        let Some(mut body) = module.funcs[FuncId::new(index)].body.take() else {
            continue;
        };
        noalias_params_into(module, FuncId::new(index), &mut noalias);
        if pass == Pass::Escape {
            body.resolve_aliases();
            escape::run_with_facts(module, &mut body, &escape_nc);
        } else {
            run_function_pass(module, &mut body, pass, &noalias);
        }
        module.funcs[FuncId::new(index)].body = Some(body);
    }
}

pub struct Gate {
    pub below: u64,
    pub only: Option<String>,
    pub steps: u64,
}

static GATE: std::sync::OnceLock<Gate> = std::sync::OnceLock::new();
static GATED_STEPS: std::sync::Mutex<Vec<Pass>> = std::sync::Mutex::new(Vec::new());

thread_local! {
    static GATE_STATE: std::cell::Cell<u8> = const { std::cell::Cell::new(GATE_OPEN) };
}

const GATE_OPEN: u8 = 0;
const GATE_SHUT: u8 = 1;
const GATE_COUNTED: u8 = 2;

pub fn set_gate(gate: Gate) {
    let _ = GATE.set(gate);
}

pub fn gated_steps() -> Vec<Pass> {
    GATED_STEPS.lock().map(|steps| steps.clone()).unwrap_or_default()
}

pub fn name_hash(name: &str) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for byte in name.bytes() {
        hash = (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

fn enter(name: &str) {
    let Some(gate) = GATE.get() else { return };
    let state = if gate.only.as_deref() == Some(name) {
        GATE_COUNTED
    } else if name_hash(name) < gate.below {
        GATE_SHUT
    } else {
        GATE_OPEN
    };
    GATE_STATE.with(|cell| cell.set(state));
}

fn gate_allows(pass: Pass) -> bool {
    let Some(gate) = GATE.get() else { return true };
    match GATE_STATE.with(std::cell::Cell::get) {
        GATE_SHUT => false,
        GATE_COUNTED => {
            let mut steps = GATED_STEPS.lock().expect("gate lock");
            if steps.len() as u64 >= gate.steps {
                return false;
            }
            steps.push(pass);
            true
        }
        _ => true,
    }
}

#[allow(clippy::too_many_arguments)]
fn step_facts(
    module: &Module,
    body: &mut Body,
    pass: Pass,
    observer: &mut dyn Observer,
    noalias: &[Option<u32>],
    nounwind: &[bool],
    readonly: &[bool],
    nocapture: &[u64],
) -> bool {
    if !gate_allows(pass) {
        return false;
    }
    observer.before(pass);
    let changed = match pass {
        Pass::Gvn => gvn::run_with_facts(module, body, noalias, readonly, nocapture),
        Pass::Licm => licm::run_with_facts(module, body, noalias, nounwind, readonly, nocapture),
        Pass::Escape => escape::run(module, body, nocapture),
        _ => run_function_pass(module, body, pass, noalias),
    };
    observer.after(pass, changed);
    changed
}

fn step_escape(module: &Module, body: &mut Body, observer: &mut dyn Observer, escape_nc: &escape::EscapeNocapture) -> bool {
    if !gate_allows(Pass::Escape) {
        return false;
    }
    observer.before(Pass::Escape);
    let changed = escape::run_with_facts(module, body, escape_nc);
    observer.after(Pass::Escape, changed);
    changed
}

fn step_ro(module: &Module, body: &mut Body, pass: Pass, observer: &mut dyn Observer, noalias: &[Option<u32>], readonly: &[bool]) -> bool {
    step_facts(module, body, pass, observer, noalias, &[], readonly, &[])
}

fn step(module: &Module, body: &mut Body, pass: Pass, observer: &mut dyn Observer, noalias: &[Option<u32>]) -> bool {
    step_ro(module, body, pass, observer, noalias, &[])
}

fn branchy(body: &Body) -> bool {
    body.layout.len() > 1
}

#[allow(clippy::too_many_arguments)]
fn simplify(
    module: &Module,
    func: FuncId,
    body: &mut Body,
    observer: &mut dyn Observer,
    noalias: &[Option<u32>],
    resume: Option<FuncId>,
    nounwind: &[bool],
    readonly: &[bool],
    nocapture: &[u64],
    escape_nc: &escape::EscapeNocapture,
    cold_funcs: &[bool],
    profile: OptProfile,
) {
    early(
        module, func, body, observer, noalias, resume, nounwind, readonly, nocapture, escape_nc, cold_funcs, profile,
    );
    if profile.is_size() || module.func(func).cold || crate::util::placed_insts(body) > SIMPLIFY_INSTS_MAX {
        return;
    }
    if !armed(Canary::SimplifyUnrollsByteLoop)
        && has_cycle(body)
        && memcmp::run_byte_loops(module, body, noalias, memcmp::BYTE_LOOP_MAX_BYTES)
    {
        early(
            module, func, body, observer, noalias, resume, nounwind, readonly, nocapture, escape_nc, cold_funcs, profile,
        );
    }
    if !armed(Canary::SimplifySkipsUnroll) && has_cycle(body) && gate_allows(Pass::Unroll) {
        observer.before(Pass::Unroll);
        let unrolled = unroll::run_full(body, unroll::EARLY_UNROLLED_INSTS_MAX);
        observer.after(Pass::Unroll, unrolled);
        if unrolled {
            early(
                module, func, body, observer, noalias, resume, nounwind, readonly, nocapture, escape_nc, cold_funcs, profile,
            );
        }
    }
    if !branchy(body) {
        return;
    }
    let mut threaded = false;
    for _ in 0..SIMPLIFY_ROUNDS {
        let cfg_changed = step(module, body, Pass::Cfg, observer, noalias) | step(module, body, Pass::Cond, observer, noalias);
        let thread_changed = step(module, body, Pass::Thread, observer, noalias);
        threaded |= thread_changed;
        let changed = cfg_changed
            | thread_changed
            | step(module, body, Pass::Fold, observer, noalias)
            | step(module, body, Pass::Dce, observer, noalias);
        if !changed {
            break;
        }
    }
    if threaded && step(module, body, Pass::Gvn, observer, noalias) {
        step(module, body, Pass::Fold, observer, noalias);
        step(module, body, Pass::Dce, observer, noalias);
    }
}

#[allow(clippy::too_many_arguments)]
fn early(
    module: &Module,
    func: FuncId,
    body: &mut Body,
    observer: &mut dyn Observer,
    noalias: &[Option<u32>],
    resume: Option<FuncId>,
    nounwind: &[bool],
    readonly: &[bool],
    nocapture: &[u64],
    escape_nc: &escape::EscapeNocapture,
    cold_funcs: &[bool],
    profile: OptProfile,
) {
    if inline::is_stub(body) {
        return;
    }
    let mut any_changed = false;
    if branchy(body) {
        cfgopt::mark_cold_with_flags(module, body, cold_funcs);
        any_changed |= if profile.is_size() {
            cfgopt::run_for_size(module, body, noalias)
        } else {
            step(module, body, Pass::Cfg, observer, noalias)
        };
    }
    let mut dirty = cfgopt::tco(module, func, body);
    dirty |= step(module, body, Pass::Fold, observer, noalias);
    let sroa_changed = if !body.slots.is_empty() {
        let sret = sret_param_of(module, func, body);
        if sroa::elide_sret_copies(module, body, sret) | sroa::forward_slot_copies(module, body, noalias, nocapture) {
            dirty = true;
            step(module, body, Pass::Fold, observer, noalias);
        }
        let sc = step(module, body, Pass::Sroa, observer, noalias);
        if sc {
            dirty = true;
            step(module, body, Pass::Fold, observer, noalias);
        }
        sc
    } else {
        false
    };
    let gvn_changed = step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture);
    if gvn_changed {
        dirty = true;
        step(module, body, Pass::Fold, observer, noalias);
    }
    let memcmp_changed = memcmp::run(module, body, profile);
    if memcmp_changed {
        dirty = true;
        step(module, body, Pass::Fold, observer, noalias);
    }
    if !body.slots.is_empty()
        && (sroa_changed || gvn_changed || memcmp_changed)
        && sroa::forward_slot_copies(module, body, noalias, nocapture)
    {
        dirty = true;
        step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture);
        step(module, body, Pass::Fold, observer, noalias);
    }
    let dse_changed = dse::run_with_nocapture(module, body, noalias, nounwind, nocapture);
    dirty |= dse_changed;
    if dse_changed && !body.slots.is_empty() && step(module, body, Pass::Sroa, observer, noalias) {
        step(module, body, Pass::Fold, observer, noalias);
    }
    dirty |= step(module, body, Pass::Dce, observer, noalias);
    if inline::simplify_invokes(body, resume, nounwind) {
        dirty = true;
        step(module, body, Pass::Dce, observer, noalias);
    }
    if !body.slots.is_empty() && sroa::elide_slot_sret_copies(module, func, body) {
        dirty = true;
        step(module, body, Pass::Fold, observer, noalias);
        step(module, body, Pass::Dce, observer, noalias);
    }
    if !body.slots.is_empty() && sroa::coalesce_large_copy_slots(module, func, body) {
        dirty = true;
        step(module, body, Pass::Fold, observer, noalias);
        step(module, body, Pass::Dce, observer, noalias);
    }
    if dirty && branchy(body) && (!module.func(func).cold || body.blocks.len() <= 64) {
        cfgopt::mark_cold_with_flags(module, body, cold_funcs);
        let cfg_changed = if profile.is_size() {
            cfgopt::run_for_size(module, body, noalias)
        } else {
            step(module, body, Pass::Cfg, observer, noalias)
        };
        if cfg_changed && !armed(Canary::EarlyCfgSkipsFold) && step(module, body, Pass::Fold, observer, noalias) {
            step(module, body, Pass::Dce, observer, noalias);
        }
    }
    if branchy(body) && escape_nc.has_alloc_call_fast(module, body) && (!module.func(func).cold || body.blocks.len() <= 64) {
        for _ in 0..8 {
            if !step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture) {
                break;
            }
            step(module, body, Pass::Fold, observer, noalias);
            if !branchy(body) {
                break;
            }
            let cfg_changed = if profile.is_size() {
                cfgopt::run_for_size(module, body, noalias)
            } else {
                step(module, body, Pass::Cfg, observer, noalias)
            };
            if !cfg_changed {
                break;
            }
            dirty = true;
        }
    }
    if step_escape(module, body, observer, escape_nc) {
        dirty = true;
        if branchy(body) {
            if profile.is_size() {
                cfgopt::run_for_size(module, body, noalias);
            } else {
                step(module, body, Pass::Cfg, observer, noalias);
            }
        }
        step(module, body, Pass::Sroa, observer, noalias);
        step(module, body, Pass::Fold, observer, noalias);
        if step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture) {
            step(module, body, Pass::Fold, observer, noalias);
        }
        dse::run_with_nocapture(module, body, noalias, nounwind, nocapture);
        step(module, body, Pass::Dce, observer, noalias);
        if branchy(body) {
            if profile.is_size() {
                cfgopt::run_for_size(module, body, noalias);
            } else {
                step(module, body, Pass::Cfg, observer, noalias);
            }
        }
    }
    if branchy(body) && !module.func(func).cold && body.blocks.len() <= 192 && step(module, body, Pass::Cond, observer, noalias) {
        dirty = true;
        let _ = memcmp::run(module, body, profile);
        step(module, body, Pass::Fold, observer, noalias);
        if branchy(body) {
            if profile.is_size() {
                cfgopt::run_for_size(module, body, noalias);
            } else {
                step(module, body, Pass::Cfg, observer, noalias);
            }
        }
        step(module, body, Pass::Dce, observer, noalias);
    }
    if branchy(body) && cfgopt::sink_to_cold(body) {
        dirty = true;
    }
    if any_changed || dirty {
        cfgopt::repair_invoke_normal_edges(body);
        step(module, body, Pass::Compact, observer, noalias);
    }
}

struct CycleScratch {
    state: IndexVec<Block, u8>,
    stack: Vec<(Block, u32)>,
    succ_start: IndexVec<Block, u32>,
    succ_end: IndexVec<Block, u32>,
    succs: Vec<Block>,
}

impl CycleScratch {
    const fn new() -> Self {
        Self {
            state: IndexVec::new(),
            stack: Vec::new(),
            succ_start: IndexVec::new(),
            succ_end: IndexVec::new(),
            succs: Vec::new(),
        }
    }
}

thread_local! {
    static CYCLE_SCRATCH: std::cell::RefCell<CycleScratch> = const { std::cell::RefCell::new(CycleScratch::new()) };
}

pub(crate) fn has_cycle(body: &Body) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    CYCLE_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let n = body.blocks.len();
        sc.state.clear();
        sc.state.resize(n, 0);
        sc.succ_start.clear();
        sc.succ_start.resize(n, 0);
        sc.succ_end.clear();
        sc.succ_end.resize(n, 0);
        sc.succs.clear();
        for &b in &body.layout {
            sc.succ_start[b] = sc.succs.len() as u32;
            cfg::for_each_successor_block(body, b, |succ| sc.succs.push(succ));
            sc.succ_end[b] = sc.succs.len() as u32;
        }
        sc.stack.clear();
        let entry = body.entry();
        sc.state[entry] = 1;
        sc.stack.push((entry, 0));
        while let Some(&(block, next)) = sc.stack.last() {
            let s = sc.succ_start[block] as usize;
            let e = sc.succ_end[block] as usize;
            let idx = next as usize;
            if s + idx < e {
                let succ = sc.succs[s + idx];
                if let Some(top) = sc.stack.last_mut() {
                    top.1 = next + 1;
                }
                match sc.state[succ] {
                    0 => {
                        sc.state[succ] = 1;
                        sc.stack.push((succ, 0));
                    }
                    1 => return true,
                    _ => {}
                }
            } else {
                sc.state[block] = 2;
                sc.stack.pop();
            }
        }
        false
    })
}

#[allow(clippy::too_many_arguments)]
fn late(
    module: &Module,
    func: FuncId,
    body: &mut Body,
    observer: &mut dyn Observer,
    noalias: &[Option<u32>],
    resume: Option<FuncId>,
    nounwind: &[bool],
    readonly: &[bool],
    nocapture: &[u64],
    escape_nc: &escape::EscapeNocapture,
    cold_funcs: &[bool],
    profile: OptProfile,
) {
    if inline::is_stub(body) {
        return;
    }
    let size_opt = profile.is_size();
    if !branchy(body) {
        let mut single_changed = !body.slots.is_empty() && sroa::forward_slot_copies(module, body, noalias, nocapture);
        if step_escape(module, body, observer, escape_nc) {
            single_changed = true;
            if !body.slots.is_empty() {
                step_ro(module, body, Pass::Sroa, observer, noalias, readonly);
            }
            step_ro(module, body, Pass::Fold, observer, noalias, readonly);
        }
        if !body.slots.is_empty() && step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture) {
            step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            single_changed = true;
        }
        if single_changed {
            dse::run_with_nocapture(module, body, noalias, nounwind, nocapture);
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
        }
        if !size_opt && body.blocks[body.entry()].insts.len() >= 12 && vecopt::run_with_noalias(body, noalias) {
            step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
            single_changed = true;
        }
        if body.slots.len() >= 2 && slotcolor::run(module, body, nocapture) {
            if dse::run_with_nocapture(module, body, noalias, nounwind, nocapture) {
                step_ro(module, body, Pass::Dce, observer, noalias, readonly);
            }
            single_changed = true;
        }
        if single_changed {
            step_ro(module, body, Pass::Compact, observer, noalias, readonly);
        }
        step_ro(module, body, Pass::Cluster, observer, noalias, readonly);
        return;
    }
    let is_cold = module.func(func).cold;
    let mut changed = step_ro(module, body, Pass::Cond, observer, noalias, readonly);
    if changed && memcmp::run(module, body, profile) {
        step_ro(module, body, Pass::Fold, observer, noalias, readonly);
    }
    let mut cyc = has_cycle(body);
    let mut ran_thread_cleanup = false;
    let mut loop_changed = false;
    if is_cold && cyc && step_ro(module, body, Pass::Fill, observer, noalias, readonly) {
        changed = true;
        loop_changed = true;
        cyc = has_cycle(body);
    }
    if !is_cold {
        let byte_loop_max = if size_opt { 32 } else { memcmp::BYTE_LOOP_MAX_BYTES };
        if cyc {
            let bl1 = memcmp::run_byte_loops(module, body, noalias, byte_loop_max);
            if bl1 {
                changed = true;
                loop_changed = true;
                cyc = has_cycle(body);
            }
            if cyc {
                if bl1 && memcmp::run_byte_loops(module, body, noalias, byte_loop_max) {
                    changed = true;
                    loop_changed = true;
                }
                changed |= step_ro(module, body, Pass::Fill, observer, noalias, readonly);
            }
            {
                let unroll_rounds = if size_opt { 1 } else { 3 };
                for _ in 0..unroll_rounds {
                    if !cyc || !gate_allows(Pass::Unroll) {
                        break;
                    }
                    observer.before(Pass::Unroll);
                    let u = if size_opt {
                        unroll::run_fixed_size(body)
                    } else {
                        unroll::run_fixed(body)
                    };
                    observer.after(Pass::Unroll, u);
                    if !u {
                        break;
                    }
                    early(
                        module, func, body, observer, noalias, resume, nounwind, readonly, nocapture, escape_nc, cold_funcs, profile,
                    );
                    step_ro(module, body, Pass::Cond, observer, noalias, readonly);
                    changed = true;
                    cyc = has_cycle(body);
                }
            }
        }
        let thread_limit = if cyc { 2048 } else { 512 };
        let threaded = if body.blocks.len() <= thread_limit {
            if size_opt {
                cfgopt::thread_pass_for_size(body)
            } else {
                step_ro(module, body, Pass::Thread, observer, noalias, readonly)
            }
        } else {
            false
        };
        if threaded {
            step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            if step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture) {
                step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            }
            if step_ro(module, body, Pass::Cond, observer, noalias, readonly) && memcmp::run(module, body, profile) {
                step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            }
            changed = true;
            ran_thread_cleanup = true;
            cyc = has_cycle(body);
        }
        if cfgopt::fold_unreachable_branches(body) {
            changed = true;
            if size_opt {
                cfgopt::run_for_size(module, body, noalias);
            } else {
                step_ro(module, body, Pass::Cfg, observer, noalias, readonly);
            }
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
            cyc = has_cycle(body);
        }
        if branchy(body) && escape_nc.has_alloc_call_fast(module, body) && (!is_cold || body.blocks.len() <= 64) {
            for _ in 0..8 {
                if !step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture) {
                    break;
                }
                step_ro(module, body, Pass::Fold, observer, noalias, readonly);
                if !branchy(body) {
                    break;
                }
                let cfg_changed = if size_opt {
                    cfgopt::run_for_size(module, body, noalias)
                } else {
                    step_ro(module, body, Pass::Cfg, observer, noalias, readonly)
                };
                if !cfg_changed {
                    break;
                }
                changed = true;
            }
            cyc = has_cycle(body);
        }
        if step_escape(module, body, observer, escape_nc) {
            changed = true;
            if branchy(body) {
                if size_opt {
                    cfgopt::run_for_size(module, body, noalias);
                } else {
                    step_ro(module, body, Pass::Cfg, observer, noalias, readonly);
                }
            }
            step_ro(module, body, Pass::Sroa, observer, noalias, readonly);
            step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            if step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture) {
                step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            }
            dse::run_with_nocapture(module, body, noalias, nounwind, nocapture);
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
            if branchy(body) {
                if size_opt {
                    cfgopt::run_for_size(module, body, noalias);
                } else {
                    step_ro(module, body, Pass::Cfg, observer, noalias, readonly);
                }
            }
            cyc = has_cycle(body);
        }
        if cyc {
            if memcmp::run_byte_loops(module, body, noalias, byte_loop_max) {
                changed = true;
                loop_changed = true;
                cyc = has_cycle(body);
            }
            if cyc && step_ro(module, body, Pass::Fill, observer, noalias, readonly) {
                changed = true;
                loop_changed = true;
            }
            if changed && !size_opt && step_ro(module, body, Pass::Cfg, observer, noalias, readonly) {
                step_ro(module, body, Pass::Dce, observer, noalias, readonly);
                cyc = has_cycle(body);
            }
            let mut loop_xformed = false;
            if cyc && !size_opt {
                let (v_changed, v_block_unroll) = vecopt::vectorize_loops_with_module(module, func, body, noalias);
                if v_changed {
                    if v_block_unroll {
                        loop_xformed = true;
                    }
                    changed = true;
                    loop_changed = true;
                }
            } else if cyc && size_opt && vecopt::hoist_loop_guards(body) {
                step_ro(module, body, Pass::Cond, observer, noalias, readonly);
                step_ro(module, body, Pass::Fold, observer, noalias, readonly);
                cfgopt::run_for_size(module, body, noalias);
                step_ro(module, body, Pass::Dce, observer, noalias, readonly);
                changed = true;
                loop_changed = true;
                cyc = has_cycle(body);
            }
            if !loop_xformed {
                let unroll_rounds = if size_opt { 1 } else { 3 };
                for _ in 0..unroll_rounds {
                    if !cyc {
                        break;
                    }
                    let u = if size_opt {
                        if !gate_allows(Pass::Unroll) {
                            false
                        } else {
                            observer.before(Pass::Unroll);
                            let r = unroll::run_fixed_size(body);
                            observer.after(Pass::Unroll, r);
                            r
                        }
                    } else {
                        step_ro(module, body, Pass::Unroll, observer, noalias, readonly)
                    };
                    if !u {
                        break;
                    }
                    early(
                        module, func, body, observer, noalias, resume, nounwind, readonly, nocapture, escape_nc, cold_funcs, profile,
                    );
                    step_ro(module, body, Pass::Cond, observer, noalias, readonly);
                    loop_xformed = true;
                    changed = true;
                    loop_changed = true;
                    cyc = has_cycle(body);
                }
            }
            let (licm_changed, hoisted) = if gate_allows(Pass::Licm) {
                observer.before(Pass::Licm);
                let (c, f) = licm::run_with_facts_outcome(module, body, noalias, nounwind, readonly, nocapture);
                observer.after(Pass::Licm, c);
                (c, f)
            } else {
                (false, false)
            };
            if licm_changed {
                changed = true;
            }
            if hoisted {
                loop_changed = true;
                step_ro(module, body, Pass::Sroa, observer, noalias, readonly);
                step_ro(module, body, Pass::Fold, observer, noalias, readonly);
                step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture);
                step_ro(module, body, Pass::Cond, observer, noalias, readonly);
                changed |= step_ro(module, body, Pass::Fill, observer, noalias, readonly);
                if !size_opt {
                    step_ro(module, body, Pass::Cfg, observer, noalias, readonly);
                    step_ro(module, body, Pass::Dce, observer, noalias, readonly);
                    if !loop_xformed {
                        let (v_changed, v_block_unroll) = vecopt::vectorize_loops_with_module(module, func, body, noalias);
                        if v_changed {
                            if v_block_unroll {
                                loop_xformed = true;
                            }
                            changed = true;
                        }
                    }
                }
                let post_unroll = if size_opt {
                    if !loop_xformed && gate_allows(Pass::Unroll) {
                        observer.before(Pass::Unroll);
                        let r = unroll::run_fixed_size(body);
                        observer.after(Pass::Unroll, r);
                        r
                    } else {
                        false
                    }
                } else {
                    !loop_xformed && step_ro(module, body, Pass::Unroll, observer, noalias, readonly)
                };
                if post_unroll {
                    early(
                        module, func, body, observer, noalias, resume, nounwind, readonly, nocapture, escape_nc, cold_funcs, profile,
                    );
                    step_ro(module, body, Pass::Cond, observer, noalias, readonly);
                    changed = true;
                }
            }
            if vecopt::run_with_noalias(body, noalias) {
                changed = true;
                loop_changed = true;
            }
        }
    }
    if cfgopt::fold_unreachable_branches(body) {
        changed = true;
    }
    let sret_val = sret_param_of(module, func, body);
    let fwd_changed = if !changed && !body.slots.is_empty() {
        sroa::forward_slot_copies(module, body, noalias, nocapture)
            | sroa::elide_sret_copies(module, body, sret_val)
            | sroa::elide_slot_sret_copies(module, func, body)
            | sroa::coalesce_large_copy_slots(module, func, body)
    } else {
        false
    };
    if changed || fwd_changed {
        if !ran_thread_cleanup || loop_changed || fwd_changed {
            step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            if step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture) {
                step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            }
        }
        let late_fwd = !body.slots.is_empty()
            && (sroa::forward_slot_copies(module, body, noalias, nocapture)
                | sroa::elide_sret_copies(module, body, sret_val)
                | sroa::elide_slot_sret_copies(module, func, body)
                | sroa::coalesce_large_copy_slots(module, func, body));
        if late_fwd {
            sroa::forward_slot_copies(module, body, noalias, nocapture);
        }
        if (late_fwd || fwd_changed) && !body.slots.is_empty() {
            step_ro(module, body, Pass::Sroa, observer, noalias, readonly);
        }
        dse::run_with_nocapture(module, body, noalias, nounwind, nocapture);
        step_ro(module, body, Pass::Dce, observer, noalias, readonly);
        if loop_changed && body.blocks.len() <= 1024 && step_ro(module, body, Pass::Thread, observer, noalias, readonly) {
            step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture);
            if step_ro(module, body, Pass::Cond, observer, noalias, readonly) {
                let _ = memcmp::run(module, body, profile);
                step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            }
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
        }
        let _ = cfgopt::fold_unreachable_branches(body);
        let cfg_changed = if size_opt {
            cfgopt::run_for_size(module, body, noalias)
        } else {
            step_ro(module, body, Pass::Cfg, observer, noalias, readonly)
        };
        if cfg_changed {
            let mut post_cfg = step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture)
                | step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            if has_cycle(body) && step_ro(module, body, Pass::Cond, observer, noalias, readonly) {
                step_ro(module, body, Pass::Fold, observer, noalias, readonly);
                post_cfg = true;
            }
            if post_cfg {
                if size_opt {
                    cfgopt::run_for_size(module, body, noalias);
                } else {
                    step_ro(module, body, Pass::Cfg, observer, noalias, readonly);
                }
            }
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
        } else if has_cycle(body) && step_ro(module, body, Pass::Cond, observer, noalias, readonly) {
            step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            if size_opt {
                cfgopt::run_for_size(module, body, noalias);
            } else {
                step_ro(module, body, Pass::Cfg, observer, noalias, readonly);
            }
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
        }
        if has_cycle(body) && step_ro(module, body, Pass::Fill, observer, noalias, readonly) {
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
            if size_opt {
                cfgopt::run_for_size(module, body, noalias);
            } else {
                step_ro(module, body, Pass::Cfg, observer, noalias, readonly);
            }
        }
        if !is_cold && !size_opt && has_cycle(body) && unroll::run_fixed(body) {
            early(
                module, func, body, observer, noalias, resume, nounwind, readonly, nocapture, escape_nc, cold_funcs, profile,
            );
            step_ro(module, body, Pass::Cond, observer, noalias, readonly);
            dse::run_with_nocapture(module, body, noalias, nounwind, nocapture);
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
            step_ro(module, body, Pass::Cfg, observer, noalias, readonly);
        }
        if step_escape(module, body, observer, escape_nc) {
            if branchy(body) {
                if size_opt {
                    cfgopt::run_for_size(module, body, noalias);
                } else {
                    step_ro(module, body, Pass::Cfg, observer, noalias, readonly);
                }
            }
            step_ro(module, body, Pass::Sroa, observer, noalias, readonly);
            step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            if step_facts(module, body, Pass::Gvn, observer, noalias, nounwind, readonly, nocapture) {
                step_ro(module, body, Pass::Fold, observer, noalias, readonly);
            }
            dse::run_with_nocapture(module, body, noalias, nounwind, nocapture);
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
            if branchy(body) {
                if size_opt {
                    cfgopt::run_for_size(module, body, noalias);
                } else {
                    step_ro(module, body, Pass::Cfg, observer, noalias, readonly);
                }
            }
        }
        if branchy(body) {
            cfgopt::mark_cold_with_flags(module, body, cold_funcs);
            cfgopt::sink_to_cold(body);
        }
        cfgopt::repair_invoke_normal_edges(body);
        step_ro(module, body, Pass::Compact, observer, noalias, readonly);
    }
    let mut post_changed = false;
    if body.slots.len() >= 2 && slotcolor::run(module, body, nocapture) {
        if dse::run_with_nocapture(module, body, noalias, nounwind, nocapture) {
            step_ro(module, body, Pass::Dce, observer, noalias, readonly);
        }
        post_changed = true;
    }
    if branchy(body) {
        cfgopt::mark_cold_with_flags(module, body, cold_funcs);
        if cfgopt::split_brif_logic(body) {
            post_changed = true;
        }
        if cfgopt::sink_to_succ(body) {
            post_changed = true;
        }
        if cfgopt::sink_compares(body) {
            post_changed = true;
        }
        if cfgopt::sink_constants(body) {
            post_changed = true;
        }
    }
    if post_changed {
        step_ro(module, body, Pass::Compact, observer, noalias, readonly);
    }
    step_ro(module, body, Pass::Cluster, observer, noalias, readonly);
}

pub fn optimize(module: &mut Module) {
    optimize_observed_with_profile(module, OptProfile::Speed, &mut Quiet);
}

pub fn optimize_with_profile(module: &mut Module, profile: OptProfile) {
    optimize_observed_with_profile(module, profile, &mut Quiet);
}

pub fn optimize_module_for_size(module: &mut Module, min: bool) {
    let profile = if min { OptProfile::SizeMin } else { OptProfile::Size };
    optimize_observed_with_profile(module, profile, &mut Quiet);
}

fn resolve_all(module: &mut Module) {
    for function in &mut module.funcs {
        if let Some(body) = &mut function.body {
            body.resolve_aliases();
        }
    }
}

fn resolve_all_threads(module: &mut Module, threads: usize) {
    let count = module.funcs.len();
    if threads <= 1 || count < 512 {
        resolve_all(module);
        return;
    }
    let chunk = (count / (threads * 4)).clamp(16, 128);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let next_ref = &next;
    let ptr = module.funcs.raw.as_mut_ptr() as usize;
    std::thread::scope(|scope| {
        for _ in 0..threads.min(count.div_ceil(chunk)) {
            scope.spawn(move || {
                loop {
                    let start = next_ref.fetch_add(chunk, std::sync::atomic::Ordering::Relaxed);
                    if start >= count {
                        break;
                    }
                    let end = (start + chunk).min(count);
                    for idx in start..end {
                        let func = unsafe { &mut *(ptr as *mut nanorust_ir::Function).add(idx) };
                        if let Some(body) = &mut func.body {
                            body.resolve_aliases();
                        }
                    }
                }
            });
        }
    });
}

pub const PARALLEL_CHUNK_FUNCTIONS: usize = 16;

pub fn optimize_threads(module: &mut Module, threads: usize) {
    optimize_threads_marked_with_profile(module, threads, OptProfile::Speed, &mut || {});
}

pub fn optimize_threads_with_profile(module: &mut Module, threads: usize, profile: OptProfile) {
    optimize_threads_marked_with_profile(module, threads, profile, &mut || {});
}

pub fn optimize_threads_marked(module: &mut Module, threads: usize, after_inline: &mut dyn FnMut()) {
    optimize_threads_marked_with_profile(module, threads, OptProfile::Speed, after_inline);
}

pub fn optimize_threads_marked_with_profile(module: &mut Module, threads: usize, profile: OptProfile, after_inline: &mut dyn FnMut()) {
    optimize_threads_marked_with_profile_and_facts(module, threads, profile, &ExternalFacts::default(), after_inline);
}

pub fn optimize_threads_marked_with_profile_and_facts(
    module: &mut Module,
    threads: usize,
    profile: OptProfile,
    facts: &ExternalFacts,
    after_inline: &mut dyn FnMut(),
) {
    assert!(threads >= 1);
    if threads == 1 {
        return optimize_observed_with_profile_and_facts(module, profile, facts, &mut Quiet);
    }
    resolve_all_threads(module, threads);
    inline::strip_noop_calls(module);
    inline::dedup_local_funcs_threads(module, true, threads);
    inline::strip_dead_locals(module);
    let resume = inline::resume_func(module);
    let ext_readonly: &[bool] = &facts.readonly;
    let ext_nocapture: &[u64] = &facts.nocapture;
    let (cold_funcs, early_escape_nc) = if module.funcs.len() >= 512 {
        std::thread::scope(|scope| {
            let shared: &Module = module;
            let esc_handle = scope.spawn(|| escape::compute_escape_nocapture(shared, ext_nocapture));
            let cold = cfgopt::compute_cold_funcs(shared);
            let esc = esc_handle.join().expect("early escape thread");
            (cold, esc)
        })
    } else {
        (
            cfgopt::compute_cold_funcs(module),
            escape::compute_escape_nocapture(module, ext_nocapture),
        )
    };
    let cold_ref: &[bool] = &cold_funcs;
    let early_escape_ref: &escape::EscapeNocapture = &early_escape_nc;
    inline::run_parallel_with_profile_and_facts(
        module,
        threads,
        profile,
        &facts.nounwind,
        cold_ref,
        &|module: &Module, func: FuncId, body: &mut Body, nounwind: &[bool]| {
            NOALIAS_SCRATCH.with(|cell| {
                let mut noalias = cell.borrow_mut();
                noalias_params_into(module, func, &mut noalias);
                enter(&module.func(func).name);
                simplify(
                    module,
                    func,
                    body,
                    &mut Quiet,
                    &noalias,
                    resume,
                    nounwind,
                    ext_readonly,
                    ext_nocapture,
                    early_escape_ref,
                    cold_ref,
                    profile,
                );
            });
        },
    );
    ipcp::run(module);
    inline::strip_noop_calls(module);
    let (_, late_nounwind) = inline::lower_nounwind_invokes_keep_threads(module, &facts.nounwind, threads);
    inline::strip_dead_locals(module);
    let (late_readonly, late_nocapture, late_escape_nc) = std::thread::scope(|scope| {
        let shared: &Module = module;
        let nc_handle = scope.spawn(|| alias::compute_nocapture_with_external(shared, ext_nocapture));
        let esc_handle = scope.spawn(|| escape::compute_escape_nocapture(shared, ext_nocapture));
        let ro = alias::compute_readonly_with_external(shared, ext_readonly);
        let nc = nc_handle.join().expect("nocapture thread");
        let esc = esc_handle.join().expect("escape nocapture thread");
        (ro, nc, esc)
    });
    after_inline();
    let mut work: Vec<(FuncId, u32)> = Vec::new();
    let mut cells: IndexVec<FuncId, std::cell::UnsafeCell<Option<Body>>> = IndexVec::with_capacity(module.funcs.len());
    for (func, function) in module.funcs.iter_enumerated_mut() {
        let body = function.body.take();
        if let Some(ref b) = body {
            let weight = (b.insts.len() + b.blocks.len()).max(1) as u32;
            work.push((func, weight));
        }
        cells.push(std::cell::UnsafeCell::new(body));
    }
    work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    struct SyncCells(IndexVec<FuncId, std::cell::UnsafeCell<Option<Body>>>);
    unsafe impl Sync for SyncCells {}
    let sync_cells = SyncCells(cells);
    {
        let shared: &Module = module;
        let nounwind_ref: &[bool] = &late_nounwind;
        let readonly_ref: &[bool] = &late_readonly;
        let nocapture_ref: &[u64] = &late_nocapture;
        let escape_nc_ref: &escape::EscapeNocapture = &late_escape_nc;
        let work_slice: &[(FuncId, u32)] = &work;
        let heavy_end = work_slice.partition_point(|&(_, w)| w >= 32);
        let next_heavy = std::sync::atomic::AtomicUsize::new(0);
        let next_light = std::sync::atomic::AtomicUsize::new(heavy_end);
        let cells_ref = &sync_cells;
        let workers = threads.min(work_slice.len().max(1));
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    let mut noalias = Vec::new();
                    loop {
                        let pos = next_heavy.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if pos >= heavy_end {
                            break;
                        }
                        let func = work_slice[pos].0;
                        let body = unsafe { (&mut *cells_ref.0[func].get()).as_mut().expect("defined body") };
                        noalias_params_into(shared, func, &mut noalias);
                        enter(&shared.func(func).name);
                        late(
                            shared,
                            func,
                            body,
                            &mut Quiet,
                            &noalias,
                            resume,
                            nounwind_ref,
                            readonly_ref,
                            nocapture_ref,
                            escape_nc_ref,
                            cold_ref,
                            profile,
                        );
                    }
                    loop {
                        let cur = next_light.load(std::sync::atomic::Ordering::Relaxed);
                        if cur >= work_slice.len() {
                            break;
                        }
                        let rem = work_slice.len() - cur;
                        let step = (rem / (workers * 2)).clamp(1, PARALLEL_CHUNK_FUNCTIONS);
                        let pos = next_light.fetch_add(step, std::sync::atomic::Ordering::Relaxed);
                        if pos >= work_slice.len() {
                            break;
                        }
                        let end = (pos + step).min(work_slice.len());
                        for &(func, _) in &work_slice[pos..end] {
                            let body = unsafe { (&mut *cells_ref.0[func].get()).as_mut().expect("defined body") };
                            noalias_params_into(shared, func, &mut noalias);
                            enter(&shared.func(func).name);
                            late(
                                shared,
                                func,
                                body,
                                &mut Quiet,
                                &noalias,
                                resume,
                                nounwind_ref,
                                readonly_ref,
                                nocapture_ref,
                                escape_nc_ref,
                                cold_ref,
                                profile,
                            );
                        }
                    }
                });
            }
        });
    }
    for (function, cell) in module.funcs.iter_mut().zip(sync_cells.0) {
        function.body = cell.into_inner();
    }
    inline::strip_noop_calls(module);
    inline::lower_nounwind_invokes_with_external_threads(module, &facts.nounwind, threads);
    inline::dedup_local_funcs_threads(module, false, threads);
    inline::strip_dead_locals(module);
}

pub fn optimize_observed(module: &mut Module, observer: &mut dyn Observer) {
    optimize_observed_with_profile(module, OptProfile::Speed, observer);
}

pub fn optimize_observed_with_profile(module: &mut Module, profile: OptProfile, observer: &mut dyn Observer) {
    optimize_observed_with_profile_and_facts(module, profile, &ExternalFacts::default(), observer);
}

pub fn optimize_observed_with_profile_and_facts(
    module: &mut Module,
    profile: OptProfile,
    facts: &ExternalFacts,
    observer: &mut dyn Observer,
) {
    resolve_all(module);
    inline::strip_noop_calls(module);
    inline::dedup_local_funcs(module, true);
    inline::strip_dead_locals(module);
    let resume = inline::resume_func(module);
    let ext_readonly: &[bool] = &facts.readonly;
    let ext_nocapture: &[u64] = &facts.nocapture;
    let cold_funcs = cfgopt::compute_cold_funcs(module);
    let early_escape_nc = escape::compute_escape_nocapture(module, ext_nocapture);
    inline::run_with_profile_and_facts(
        module,
        profile,
        &facts.nounwind,
        &cold_funcs,
        &mut |module: &Module, func: FuncId, body: &mut Body, nounwind: &[bool]| {
            NOALIAS_SCRATCH.with(|cell| {
                let mut noalias = cell.borrow_mut();
                noalias_params_into(module, func, &mut noalias);
                enter(&module.func(func).name);
                simplify(
                    module,
                    func,
                    body,
                    observer,
                    &noalias,
                    resume,
                    nounwind,
                    ext_readonly,
                    ext_nocapture,
                    &early_escape_nc,
                    &cold_funcs,
                    profile,
                );
            });
        },
    );
    ipcp::run(module);
    inline::strip_noop_calls(module);
    let (_, late_nounwind) = inline::lower_nounwind_invokes_keep(module, &facts.nounwind);
    inline::strip_dead_locals(module);
    let late_readonly = alias::compute_readonly_with_external(module, ext_readonly);
    let late_nocapture = alias::compute_nocapture_with_external(module, ext_nocapture);
    let late_escape_nc = escape::compute_escape_nocapture(module, ext_nocapture);
    let mut noalias = Vec::new();
    for index in 0..module.funcs.len() {
        let func = FuncId::new(index);
        let Some(mut body) = module.funcs[func].body.take() else {
            continue;
        };
        noalias_params_into(module, func, &mut noalias);
        enter(&module.funcs[func].name);
        late(
            module,
            func,
            &mut body,
            observer,
            &noalias,
            resume,
            &late_nounwind,
            &late_readonly,
            &late_nocapture,
            &late_escape_nc,
            &cold_funcs,
            profile,
        );
        module.funcs[func].body = Some(body);
    }
    inline::strip_noop_calls(module);
    inline::lower_nounwind_invokes_with_external(module, &facts.nounwind);
    inline::dedup_local_funcs(module, false);
    inline::strip_dead_locals(module);
}
