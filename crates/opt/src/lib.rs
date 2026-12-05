mod cfg;
mod cfgopt;
mod compact;
mod cond;
mod dce;
mod fold;
mod gvn;
mod inline;
mod licm;
mod sroa;
mod util;

use nanorust_ir::{Body, FuncId, Module};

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

pub fn run_function_pass(module: &Module, body: &mut Body, pass: Pass) -> bool {
    body.resolve_aliases();
    match pass {
        Pass::Fold => fold::run(module, body),
        Pass::Dce => dce::run(body),
        Pass::Cfg => cfgopt::run(body),
        Pass::Sroa => sroa::run(body),
        Pass::Gvn => gvn::run(module, body),
        Pass::Cond => cond::run(body),
        Pass::Licm => licm::run(body),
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
        run_function_pass(module, &mut body, pass);
        module.funcs[index].body = Some(body);
    }
}

fn step(module: &Module, body: &mut Body, pass: Pass, observer: &mut dyn Observer) -> bool {
    observer.before(pass);
    let changed = run_function_pass(module, body, pass);
    observer.after(pass, changed);
    changed
}

const EARLY: &[Pass] = &[Pass::Cfg, Pass::Fold, Pass::Sroa, Pass::Fold, Pass::Gvn, Pass::Dce, Pass::Cfg];
const LATE: &[Pass] = &[Pass::Cond, Pass::Fold, Pass::Gvn, Pass::Licm, Pass::Dce, Pass::Cfg];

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
    observer.before(Pass::Inline);
    inline::run(module, &mut |module: &Module, _func: FuncId, body: &mut Body| {
        for pass in EARLY {
            step(module, body, *pass, &mut Quiet);
        }
    });
    observer.after(Pass::Inline, true);
    for index in 0..module.funcs.len() {
        let Some(mut body) = module.funcs[index].body.take() else {
            continue;
        };
        for _ in 0..LATE_ROUNDS_MAX {
            let mut changed = false;
            for pass in LATE {
                changed |= step(module, &mut body, *pass, observer);
            }
            if !changed {
                break;
            }
        }
        step(module, &mut body, Pass::Compact, observer);
        module.funcs[index].body = Some(body);
    }
}
