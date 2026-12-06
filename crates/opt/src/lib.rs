mod alias;
mod cfg;
mod cfgopt;
mod compact;
mod cond;
mod dce;
mod fill;
mod fold;
mod gvn;
mod inline;
mod licm;
mod sroa;
mod unroll;
mod util;

use nanorust_ir::{Body, FuncId, Module, ParamKind};

pub const LATE_ROUNDS_MAX: u32 = 2;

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
    Compact,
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
        Pass::Compact,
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
            Pass::Compact => "compact",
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

pub fn noalias_params(module: &Module, func: FuncId) -> Vec<Option<u32>> {
    module
        .func(func)
        .sig
        .params
        .iter()
        .map(|param| match param.kind {
            ParamKind::NoAlias { bytes } => Some(bytes),
            ParamKind::Sret => Some(0),
            _ => None,
        })
        .collect()
}

pub fn run_function_pass(module: &Module, body: &mut Body, pass: Pass, noalias: &[Option<u32>]) -> bool {
    body.resolve_aliases();
    match pass {
        Pass::Fold => fold::run(module, body),
        Pass::Dce => dce::run(body),
        Pass::Cfg => cfgopt::run(body),
        Pass::Sroa => sroa::run(body),
        Pass::Gvn => gvn::run(module, body, noalias),
        Pass::Cond => cond::run(body),
        Pass::Licm => licm::run(body, noalias),
        Pass::Unroll => unroll::run(body),
        Pass::Thread => cfgopt::thread_pass(body),
        Pass::Fill => fill::run(body),
        Pass::Compact => compact::run(body),
        Pass::Inline => false,
    }
}

pub fn run_pass(module: &mut Module, pass: Pass) {
    if pass == Pass::Inline {
        resolve_all(module);
        inline::run(module, &mut |_, _, _| {});
        return;
    }
    for index in 0..module.funcs.len() {
        let Some(mut body) = module.funcs[index].body.take() else {
            continue;
        };
        let noalias = noalias_params(module, FuncId::new(index));
        run_function_pass(module, &mut body, pass, &noalias);
        module.funcs[index].body = Some(body);
    }
}

fn step(module: &Module, body: &mut Body, pass: Pass, observer: &mut dyn Observer, noalias: &[Option<u32>]) -> bool {
    observer.before(pass);
    let changed = run_function_pass(module, body, pass, noalias);
    observer.after(pass, changed);
    changed
}

fn branchy(body: &Body) -> bool {
    body.layout.len() > 1
}

fn early(module: &Module, body: &mut Body, observer: &mut dyn Observer, noalias: &[Option<u32>]) {
    if branchy(body) {
        step(module, body, Pass::Cfg, observer, noalias);
    }
    step(module, body, Pass::Fold, observer, noalias);
    if step(module, body, Pass::Sroa, observer, noalias) {
        step(module, body, Pass::Fold, observer, noalias);
    }
    step(module, body, Pass::Gvn, observer, noalias);
    step(module, body, Pass::Dce, observer, noalias);
    if branchy(body) {
        step(module, body, Pass::Cfg, observer, noalias);
    }
    step(module, body, Pass::Compact, observer, noalias);
}

fn late(module: &Module, body: &mut Body, observer: &mut dyn Observer, noalias: &[Option<u32>]) {
    if inline::is_stub(body) || !branchy(body) {
        return;
    }
    let mut changed = step(module, body, Pass::Cond, observer, noalias);
    if step(module, body, Pass::Thread, observer, noalias) {
        early(module, body, observer, noalias);
        changed = true;
    }
    if step(module, body, Pass::Unroll, observer, noalias) {
        early(module, body, observer, noalias);
        changed = step(module, body, Pass::Cond, observer, noalias);
    }
    let hoisted = step(module, body, Pass::Licm, observer, noalias);
    changed |= hoisted;
    changed |= step(module, body, Pass::Fill, observer, noalias);
    if hoisted {
        step(module, body, Pass::Sroa, observer, noalias);
    }
    if changed {
        step(module, body, Pass::Fold, observer, noalias);
        step(module, body, Pass::Gvn, observer, noalias);
        step(module, body, Pass::Dce, observer, noalias);
        step(module, body, Pass::Cfg, observer, noalias);
        step(module, body, Pass::Compact, observer, noalias);
    }
}

pub fn optimize(module: &mut Module) {
    optimize_observed(module, &mut Quiet);
}

fn resolve_all(module: &mut Module) {
    for function in &mut module.funcs {
        if let Some(body) = &mut function.body {
            body.resolve_aliases();
        }
    }
}

pub fn optimize_observed(module: &mut Module, observer: &mut dyn Observer) {
    resolve_all(module);
    inline::run(module, &mut |module: &Module, func: FuncId, body: &mut Body| {
        let noalias = noalias_params(module, func);
        early(module, body, observer, &noalias);
    });
    inline::strip_dead_locals(module);
    for index in 0..module.funcs.len() {
        let Some(mut body) = module.funcs[index].body.take() else {
            continue;
        };
        let noalias = noalias_params(module, FuncId::new(index));
        late(module, &mut body, observer, &noalias);
        module.funcs[index].body = Some(body);
    }
}
