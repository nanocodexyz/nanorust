use crate::programs::Settings;
use crate::{Stats, Violation};
use nanorust_front::program::{ColdConfig, build, build_crate_with_deps, parse_file};
use nanorust_interp::{BasicHost, Host, Interp, Memory, Trap};
use nanorust_ir::FuncId;
use nanorust_sim_core::{Canary, Check, Prng, armed};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};

pub const FILE_NAME: &str = "front.rs";
pub const FRONT_CLOSURE_DROP_ORDER_DRIFT_CANARY: &str = "front-closure-drop-order-drift";

static ARM_FRONT_CLOSURE_DROP_ORDER_DRIFT: AtomicBool = AtomicBool::new(false);

pub fn arm_front_closure_drop_order_drift(armed: bool) {
    ARM_FRONT_CLOSURE_DROP_ORDER_DRIFT.store(armed, Ordering::Relaxed);
}
pub const FUNCTIONS_MAX: usize = 8;
pub const DEPTH_MAX: u32 = 3;
pub const FUEL_INSTRUCTIONS: u64 = 1 << 28;
pub const LOOP_TRIPS_MAX: u64 = 12;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ty {
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
    Usize,
    Bool,
}

const INTS: [Ty; 9] = [Ty::U8, Ty::U16, Ty::U32, Ty::U64, Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::Usize];

impl Ty {
    fn name(self) -> &'static str {
        match self {
            Ty::U8 => "u8",
            Ty::U16 => "u16",
            Ty::U32 => "u32",
            Ty::U64 => "u64",
            Ty::I8 => "i8",
            Ty::I16 => "i16",
            Ty::I32 => "i32",
            Ty::I64 => "i64",
            Ty::Usize => "usize",
            Ty::Bool => "bool",
        }
    }

    fn signed(self) -> bool {
        matches!(self, Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64)
    }

    fn bits(self) -> u32 {
        match self {
            Ty::U8 | Ty::I8 => 8,
            Ty::U16 | Ty::I16 => 16,
            Ty::U32 | Ty::I32 => 32,
            Ty::Bool => 1,
            _ => 64,
        }
    }
}

#[derive(Clone)]
struct Var {
    name: String,
    ty: Ty,
    mutable: bool,
}

struct Field {
    name: String,
    ty: Ty,
}

struct Function {
    name: String,
    params: Vec<(String, Ty)>,
    by_struct: bool,
    struct_mode: u8,
    by_enum: bool,
    ret: Ty,
    ret_s: bool,
    by_option: bool,
    by_result: bool,
    ret_o: bool,
    ret_r: bool,
    by_vec: bool,
}

impl Function {
    fn plain(&self) -> bool {
        !self.ret_s && !self.by_struct && !self.by_enum && !self.by_option && !self.by_result && !self.ret_o && !self.ret_r && !self.by_vec
    }
}

struct Gen {
    rng: Prng,
    out: String,
    fields: Vec<Field>,
    variant_ty: Ty,
    functions: Vec<Function>,
    vars: Vec<Var>,
    next_var: u32,
    depth: u32,
    loop_depth: u32,
    has_s: bool,
    has_e: bool,
    has_o: bool,
    has_r: bool,
    s_mut: bool,
    s_value: bool,
    try_o: bool,
    try_r: bool,
    has_v: bool,
    else_return: String,
    guards: Vec<(String, u32)>,
    next_guard: u64,
    arrays: Vec<(String, Ty, u64)>,
}

impl Gen {
    fn literal(&mut self, ty: Ty) -> String {
        match ty {
            Ty::Bool => if self.rng.chance(500) { "true" } else { "false" }.to_string(),
            _ => {
                let max: u64 = if ty.signed() {
                    (1u64 << (ty.bits() - 1)) - 1
                } else if ty.bits() == 64 {
                    u64::MAX
                } else {
                    (1u64 << ty.bits()) - 1
                };
                let value = match self.rng.below(16) {
                    0..=5 => self.rng.below(4),
                    6..=11 => self.rng.below(100),
                    12 => max,
                    _ => self.rng.below(max.min(1 << 12) + 1),
                };
                let value = value.min(max);
                format!("{value}{}", ty.name())
            }
        }
    }

    fn pick_var(&mut self, ty: Ty) -> Option<String> {
        let candidates: Vec<String> = self.vars.iter().filter(|var| var.ty == ty).map(|var| var.name.clone()).collect();
        if candidates.is_empty() {
            return None;
        }
        Some(self.rng.pick(&candidates).clone())
    }

    fn leaf(&mut self, ty: Ty) -> String {
        if let Some(text) = self.std_leaf(ty) {
            return text;
        }
        self.plain_leaf(ty)
    }

    fn std_leaf(&mut self, ty: Ty) -> Option<String> {
        let vt = self.variant_ty;
        if ty == Ty::U64 && self.rng.chance(200) {
            if self.has_e && self.rng.chance(400) {
                let bump = self.literal(Ty::U64);
                return Some(if self.rng.chance(500) {
                    format!("(W {{ inner: e, bump: {bump} }}).total()")
                } else {
                    "pick(&e, &E::A)".to_string()
                });
            }
            if self.has_s && self.s_value && self.rng.chance(400) {
                let byte = self.literal(Ty::U8);
                return Some(if self.rng.chance(500) {
                    format!("pick(&s, &S::from({byte}))")
                } else {
                    "(W { inner: s, bump: 5 }).total()".to_string()
                });
            }
            if self.has_s && self.rng.chance(500) {
                return Some("s.score()".to_string());
            }
            if self.has_e {
                return Some("e.score()".to_string());
            }
        }
        if ty == Ty::Bool && self.rng.chance(200) {
            if self.has_e && self.rng.chance(600) {
                let literal = self.literal(vt);
                return Some(match self.rng.below(3) {
                    0 => "(e == E::A)".to_string(),
                    1 => format!("(e != E::B({literal}))"),
                    _ => format!("(E::C {{ x: {literal}, y: {literal} }} == e)"),
                });
            }
            if self.has_s && self.s_value {
                let byte = self.literal(Ty::U8);
                return Some(if self.rng.chance(500) {
                    format!("(s == S::from({byte}))")
                } else {
                    format!("(s != S::from({byte}))")
                });
            }
        }
        if ty == Ty::Usize && self.rng.chance(60) && self.depth < DEPTH_MAX {
            let source = *self.rng.pick(&INTS);
            self.depth += 1;
            let value = self.expr(source);
            self.depth -= 1;
            return Some(format!("{value}.to_string().len()"));
        }
        if self.has_v && self.rng.chance(250) {
            let vt = self.variant_ty;
            if ty == Ty::Usize {
                return Some(match self.rng.below(3) {
                    0 => "v.len()".to_string(),
                    1 => "v.iter().count()".to_string(),
                    _ => "v.to_vec().len()".to_string(),
                });
            }
            if ty == vt && self.rng.chance(400) {
                let fallback = self.literal(vt);
                return Some(format!("v.iter().copied().max().unwrap_or({fallback})"));
            }
            if ty == vt && self.rng.chance(300) && self.depth < DEPTH_MAX {
                self.depth += 1;
                let index = self.expr(Ty::Usize);
                self.depth -= 1;
                return Some(format!("v[{index} % 3]"));
            }
            if ty == Ty::Bool {
                return Some(if self.rng.chance(500) {
                    "v.is_empty()".to_string()
                } else {
                    "(v.len() > 2)".to_string()
                });
            }
            if ty == vt {
                let fallback = self.literal(vt);
                return Some(if self.rng.chance(500) {
                    format!("v.first().copied().unwrap_or({fallback})")
                } else {
                    format!("v.last().copied().unwrap_or({fallback})")
                });
            }
        }
        if self.has_o && self.rng.chance(250) {
            if ty == vt {
                let fallback = self.literal(vt);
                return Some(if self.rng.chance(900) {
                    format!("o.unwrap_or({fallback})")
                } else {
                    "o.unwrap()".to_string()
                });
            }
            if ty == Ty::Bool {
                return Some(if self.rng.chance(500) {
                    "o.is_some()".to_string()
                } else {
                    "o.is_none()".to_string()
                });
            }
        }
        if self.has_r && self.rng.chance(250) {
            if ty == vt {
                let fallback = self.literal(vt);
                return Some(format!("r.unwrap_or({fallback})"));
            }
            if ty == Ty::Bool {
                return Some(if self.rng.chance(500) {
                    "r.is_ok()".to_string()
                } else {
                    "r.is_err()".to_string()
                });
            }
        }
        if self.rng.chance(150) && self.depth < DEPTH_MAX {
            let callable: Vec<usize> = (0..self.functions.len())
                .filter(|index| {
                    let f = &self.functions[*index];
                    f.ret_o
                        && f.ret == ty
                        && !f.ret_s
                        && !f.by_struct
                        && !f.by_enum
                        && !f.by_option
                        && !f.by_result
                        && !f.ret_r
                        && !f.by_vec
                })
                .collect();
            if !callable.is_empty() {
                let index = *self.rng.pick(&callable);
                let params: Vec<Ty> = self.functions[index].params.iter().map(|(_, ty)| *ty).collect();
                self.depth += 1;
                let args: Vec<String> = params.iter().map(|param| self.expr(*param)).collect();
                self.depth -= 1;
                let fallback = self.literal(ty);
                return Some(format!("{}({}).unwrap_or({fallback})", self.functions[index].name, args.join(", ")));
            }
        }
        None
    }

    fn plain_leaf(&mut self, ty: Ty) -> String {
        if self.rng.chance(700)
            && let Some(name) = self.pick_var(ty)
        {
            return name;
        }
        if ty != Ty::Bool && self.rng.chance(300) && !self.arrays.is_empty() && self.depth < DEPTH_MAX {
            let candidates: Vec<(String, u64)> = self
                .arrays
                .iter()
                .filter(|(_, elem, _)| *elem == ty)
                .map(|(name, _, len)| (name.clone(), *len))
                .collect();
            if !candidates.is_empty() {
                let (name, len) = self.rng.pick(&candidates).clone();
                self.depth += 1;
                let index = self.expr(Ty::Usize);
                self.depth -= 1;
                return if self.rng.chance(900) {
                    format!("{name}[{index} % {len}]")
                } else {
                    format!("{name}[{index}]")
                };
            }
        }
        if ty != Ty::Bool && self.rng.chance(200) && self.depth < DEPTH_MAX {
            let callable: Vec<usize> = (0..self.functions.len())
                .filter(|index| {
                    self.functions[*index].ret_s
                        && !self.functions[*index].by_struct
                        && !self.functions[*index].by_enum
                        && !self.functions[*index].by_option
                        && !self.functions[*index].by_result
                        && !self.functions[*index].by_vec
                })
                .collect();
            let fields: Vec<String> = self
                .fields
                .iter()
                .filter(|field| field.ty == ty)
                .map(|field| field.name.clone())
                .collect();
            if !callable.is_empty() && !fields.is_empty() {
                let index = *self.rng.pick(&callable);
                let field = self.rng.pick(&fields).clone();
                let params: Vec<Ty> = self.functions[index].params.iter().map(|(_, ty)| *ty).collect();
                self.depth += 1;
                let args: Vec<String> = params.iter().map(|param| self.expr(*param)).collect();
                self.depth -= 1;
                return format!("{}({}).{field}", self.functions[index].name, args.join(", "));
            }
        }
        if ty != Ty::Bool && self.rng.chance(300) && self.has_s {
            let candidates: Vec<String> = self
                .fields
                .iter()
                .filter(|field| field.ty == ty)
                .map(|field| field.name.clone())
                .collect();
            if !candidates.is_empty() {
                return format!("s.{}", self.rng.pick(&candidates));
            }
        }
        self.literal(ty)
    }

    fn expr(&mut self, ty: Ty) -> String {
        if self.depth >= DEPTH_MAX || self.rng.chance(300) {
            return self.leaf(ty);
        }
        self.depth += 1;
        let text = if ty == Ty::Bool {
            match self.rng.below(5) {
                0 | 1 => {
                    let operand = *self.rng.pick(&INTS);
                    let op = *self.rng.pick(&["==", "!=", "<", "<=", ">", ">="]);
                    format!("({} {op} {})", self.expr(operand), self.expr(operand))
                }
                2 => format!("({} && {})", self.expr(Ty::Bool), self.expr(Ty::Bool)),
                3 => format!("({} || {})", self.expr(Ty::Bool), self.expr(Ty::Bool)),
                _ => format!("!{}", self.expr(Ty::Bool)),
            }
        } else {
            match self.rng.below(12) {
                0..=3 => {
                    let op = *self.rng.pick(&["+", "-", "*", "&", "|", "^", "+", "-"]);
                    if self.rng.chance(850) && matches!(op, "+" | "-" | "*") {
                        let mask = if ty.signed() || op == "*" { 15 } else { 63 };
                        let lhs = if op == "-" && !ty.signed() {
                            format!("({} | 64{t})", self.expr(ty), t = ty.name())
                        } else {
                            format!("({} & {mask}{t})", self.expr(ty), t = ty.name())
                        };
                        format!("({lhs} {op} ({} & {mask}{t}))", self.expr(ty), t = ty.name())
                    } else {
                        format!("({} {op} {})", self.expr(ty), self.expr(ty))
                    }
                }
                4 => {
                    let op = *self.rng.pick(&["/", "%"]);
                    let divisor = if self.rng.chance(800) {
                        let value = self.rng.between(1, 9);
                        format!("{value}{}", ty.name())
                    } else {
                        self.expr(ty)
                    };
                    format!("({} {op} {divisor})", self.expr(ty))
                }
                5 => {
                    let op = *self.rng.pick(&["<<", ">>"]);
                    let amount_ty = *self.rng.pick(&INTS);
                    let amount = if self.rng.chance(950) {
                        format!("({} & 7{})", self.expr(amount_ty), amount_ty.name())
                    } else {
                        self.expr(amount_ty)
                    };
                    format!("({} {op} {amount})", self.expr(ty))
                }
                6 => {
                    let from = *self.rng.pick(&[
                        Ty::U8,
                        Ty::U16,
                        Ty::U32,
                        Ty::U64,
                        Ty::I8,
                        Ty::I16,
                        Ty::I32,
                        Ty::I64,
                        Ty::Usize,
                        Ty::Bool,
                    ]);
                    format!("({} as {})", self.expr(from), ty.name())
                }
                7 if ty.signed() => format!("(-{})", self.expr(ty)),
                8 => format!("if {} {{ {} }} else {{ {} }}", self.expr(Ty::Bool), self.expr(ty), self.expr(ty)),
                9 => {
                    let scrut = *self.rng.pick(&INTS);
                    let scrutinee = self.expr(scrut);
                    let a = self.literal(scrut);
                    let lo = self.rng.below(50);
                    let hi = lo + self.rng.below(50);
                    format!(
                        "match {scrutinee} {{ {a} => {}, {lo}{s}..={hi}{s} => {}, _ => {} }}",
                        self.expr(ty),
                        self.expr(ty),
                        self.expr(ty),
                        s = scrut.name()
                    )
                }
                10 => {
                    let callable: Vec<usize> = (0..self.functions.len())
                        .filter(|index| self.functions[*index].ret == ty && self.functions[*index].plain())
                        .collect();
                    if callable.is_empty() {
                        self.leaf(ty)
                    } else {
                        let index = *self.rng.pick(&callable);
                        let params: Vec<Ty> = self.functions[index].params.iter().map(|(_, ty)| *ty).collect();
                        let args: Vec<String> = params.iter().map(|param| self.expr(*param)).collect();
                        format!("{}({})", self.functions[index].name, args.join(", "))
                    }
                }
                _ => self.leaf(ty),
            }
        };
        self.depth -= 1;
        text
    }

    fn fresh(&mut self) -> String {
        self.next_var += 1;
        format!("v{}", self.next_var)
    }

    fn stmts(&mut self, count: u64, indent: usize) -> String {
        let mut out = String::new();
        let scope = self.vars.len();
        let arrays = self.arrays.len();
        let guards = self.guards.len();
        for _ in 0..count {
            let pad = " ".repeat(indent);
            match self.rng.below(9) {
                0..=2 => {
                    let ty = if self.rng.chance(150) { Ty::Bool } else { *self.rng.pick(&INTS) };
                    let name = self.fresh();
                    let mutable = self.rng.chance(600);
                    let value = self.expr(ty);
                    let _ = writeln!(
                        out,
                        "{pad}let {}{name}: {} = {value};",
                        if mutable { "mut " } else { "" },
                        ty.name()
                    );
                    self.vars.push(Var { name, ty, mutable });
                }
                3 => {
                    let mutables: Vec<Var> = self.vars.iter().filter(|var| var.mutable).cloned().collect();
                    if mutables.is_empty() {
                        continue;
                    }
                    let var = self.rng.pick(&mutables).clone();
                    if var.ty == Ty::Bool {
                        let value = self.expr(Ty::Bool);
                        let _ = writeln!(out, "{pad}{} = {value};", var.name);
                    } else {
                        let op = *self.rng.pick(&["", "+", "-", "*", "^", "|"]);
                        let value = self.expr(var.ty);
                        let _ = writeln!(out, "{pad}{} {op}= {value};", var.name);
                    }
                }
                4 => {
                    let cond = self.expr(Ty::Bool);
                    let then_count = self.rng.between(1, 3);
                    let then = self.stmts(then_count, indent + 4);
                    let else_count = self.rng.between(0, 2);
                    let els = self.stmts(else_count, indent + 4);
                    let _ = write!(out, "{pad}if {cond} {{\n{then}{pad}}} else {{\n{els}{pad}}}\n");
                }
                5 if self.loop_depth < 2 => {
                    let counter = self.fresh();
                    let trips = self.rng.between(1, LOOP_TRIPS_MAX);
                    self.loop_depth += 1;
                    let body_count = self.rng.between(1, 3);
                    let body = self.stmts(body_count, indent + 4);
                    self.loop_depth -= 1;
                    let label = if self.rng.chance(300) {
                        format!("'l{counter}: ")
                    } else {
                        String::new()
                    };
                    let exit = if !label.is_empty() && self.rng.chance(500) {
                        format!("{pad}    if {} {{ break '{}; }}\n", self.expr(Ty::Bool), &label[1..label.len() - 2])
                    } else {
                        String::new()
                    };
                    if self.rng.chance(500) {
                        let inclusive = if self.rng.chance(300) { "=" } else { "" };
                        let _ = write!(
                            out,
                            "{pad}{label}for {counter} in 0..{inclusive}{trips}u32 {{\n{pad}    let _ = {counter};\n{exit}{body}{pad}}}\n"
                        );
                    } else {
                        let _ = write!(
                            out,
                            "{pad}let mut {counter}: u32 = 0;\n{pad}{label}while {counter} < {trips} {{\n{pad}    {counter} += 1;\n{exit}{body}{pad}}}\n"
                        );
                    }
                }
                6 => {
                    let ty = *self.rng.pick(&INTS);
                    let value = self.expr(ty);
                    let _ = writeln!(out, "{pad}out({value} as u64);");
                }
                7 if self.s_mut && self.rng.chance(600) => {
                    let index = self.rng.index(self.fields.len());
                    let ty = self.fields[index].ty;
                    let op = *self.rng.pick(&["", "+", "^", "|"]);
                    let value = self.expr(ty);
                    let _ = writeln!(out, "{pad}s.f{index} {op}= {value};");
                }
                7 if self.rng.chance(400) => {
                    let ty = *self.rng.pick(&INTS);
                    let name = self.fresh();
                    let len = self.rng.between(1, 6);
                    let init = if self.rng.chance(500) {
                        let value = self.expr(ty);
                        format!("[{value}; {len}]")
                    } else {
                        let elems: Vec<String> = (0..len).map(|_| self.expr(ty)).collect();
                        format!("[{}]", elems.join(", "))
                    };
                    let _ = writeln!(out, "{pad}let mut {name}: [{}; {len}] = {init};", ty.name());
                    self.arrays.push((name, ty, len));
                }
                7 if !self.arrays.is_empty() && self.rng.chance(500) => {
                    let (name, ty, len) = self.rng.pick(&self.arrays.clone()).clone();
                    let index = self.expr(Ty::Usize);
                    let value = self.expr(ty);
                    let _ = writeln!(out, "{pad}{name}[{index} % {len}] = {value};");
                }
                7 if self.has_v && self.loop_depth < 2 && self.rng.chance(300) => {
                    let item = self.fresh();
                    let _ = writeln!(out, "{pad}for {item} in v {{\n{pad}    out(*{item} as u64);\n{pad}}}");
                }
                7 if self.rng.chance(300) => {
                    self.next_guard += 1;
                    let name = format!("g{}", self.next_guard);
                    let _ = writeln!(out, "{pad}let {name} = Guard {{ id: {} }};", self.next_guard);
                    self.guards.push((name, self.loop_depth));
                }
                7 if self.guards.iter().any(|(_, depth)| *depth == self.loop_depth) && self.rng.chance(300) => {
                    let movable: Vec<usize> = (0..self.guards.len())
                        .filter(|index| self.guards[*index].1 == self.loop_depth)
                        .collect();
                    let index = *self.rng.pick(&movable);
                    let (name, _) = self.guards.remove(index);
                    let _ = writeln!(out, "{pad}out(consume_guard({name}));");
                }
                7 if (self.try_o || self.try_r) && self.rng.chance(400) => {
                    let ty = self.variant_ty;
                    let name = self.fresh();
                    let source = if self.try_o { "o" } else { "r" };
                    let _ = writeln!(out, "{pad}let {name}: {} = {source}?;", ty.name());
                    self.vars.push(Var { name, ty, mutable: false });
                }
                7 if self.has_o && !self.else_return.is_empty() && self.rng.chance(300) => {
                    let ty = self.variant_ty;
                    let name = self.fresh();
                    let _ = writeln!(
                        out,
                        "{pad}let Some({name}) = o else {{\n{pad}    return {};\n{pad}}};",
                        self.else_return
                    );
                    self.vars.push(Var { name, ty, mutable: false });
                }
                7 if self.has_o && self.rng.chance(500) => {
                    let ty = self.variant_ty;
                    let name = self.fresh();
                    let x = self.fresh();
                    self.vars.push(Var {
                        name: x.clone(),
                        ty,
                        mutable: false,
                    });
                    let some = self.expr(ty);
                    self.vars.pop();
                    let none = self.expr(ty);
                    if self.rng.chance(500) {
                        let _ = writeln!(
                            out,
                            "{pad}let {name}: {t} = match o {{ Some({x}) => {some}, None => {none} }};",
                            t = ty.name()
                        );
                        self.vars.push(Var { name, ty, mutable: false });
                    } else {
                        let _ = writeln!(out, "{pad}if let Some({x}) = o {{\n{pad}    out({some} as u64);\n{pad}}}");
                    }
                }
                7 if self.has_r && self.rng.chance(500) => {
                    let ty = self.variant_ty;
                    let name = self.fresh();
                    let x = self.fresh();
                    let e = self.fresh();
                    self.vars.push(Var {
                        name: x.clone(),
                        ty,
                        mutable: false,
                    });
                    let ok = self.expr(ty);
                    self.vars.pop();
                    self.vars.push(Var {
                        name: e.clone(),
                        ty: Ty::U8,
                        mutable: false,
                    });
                    let err = format!("({} as {})", self.expr(Ty::U8), ty.name());
                    self.vars.pop();
                    let _ = writeln!(
                        out,
                        "{pad}let {name}: {t} = match r {{ Ok({x}) => {ok}, Err({e}) => {err} }};",
                        t = ty.name()
                    );
                    self.vars.push(Var { name, ty, mutable: false });
                }
                7 if self.has_e => {
                    let ty = self.variant_ty;
                    let name = self.fresh();
                    let a = self.expr(ty);
                    let x = self.fresh();
                    let y = self.fresh();
                    self.vars.push(Var {
                        name: x.clone(),
                        ty,
                        mutable: false,
                    });
                    let b = self.expr(ty);
                    self.vars.pop();
                    self.vars.push(Var {
                        name: y.clone(),
                        ty,
                        mutable: false,
                    });
                    let c = self.expr(ty);
                    self.vars.pop();
                    let _ = writeln!(
                        out,
                        "{pad}let {name}: {t} = match e {{ E::A => {a}, E::B({x}) => {b}, E::C {{ x: {y}, .. }} => {c} }};",
                        t = ty.name()
                    );
                    self.vars.push(Var { name, ty, mutable: false });
                }
                _ => {
                    let ty = *self.rng.pick(&INTS);
                    let name = self.fresh();
                    let lo = self.literal(ty);
                    let _ = writeln!(out, "{pad}let mut {name}: {} = {lo};", ty.name());
                    self.vars.push(Var { name, ty, mutable: true });
                }
            }
        }
        self.vars.truncate(scope);
        self.arrays.truncate(arrays);
        self.guards.truncate(guards.min(self.guards.len()));
        out
    }
}

pub fn generate(seed: u64) -> String {
    let mut g = Gen {
        rng: Prng::new(seed ^ 0xf407_7e2d_0000_0001),
        out: String::new(),
        fields: Vec::new(),
        variant_ty: Ty::U32,
        functions: Vec::new(),
        vars: Vec::new(),
        next_var: 0,
        depth: 0,
        loop_depth: 0,
        has_s: false,
        has_e: false,
        has_o: false,
        has_r: false,
        s_mut: false,
        s_value: false,
        try_o: false,
        try_r: false,
        has_v: false,
        else_return: String::new(),
        guards: Vec::new(),
        next_guard: 0,
        arrays: Vec::new(),
    };
    g.out.push_str("#![allow(unused, unused_parens, unused_mut, overflowing_literals, arithmetic_overflow, unconditional_panic, unreachable_patterns, dead_code, non_snake_case)]\n\nfn out(x: u64) {\n    println!(\"{}\", x);\n}\n\n");
    for index in 0..g.rng.between(2, 4) {
        let ty = *g.rng.pick(&INTS);
        g.fields.push(Field {
            name: format!("f{index}"),
            ty,
        });
    }
    g.variant_ty = *g.rng.pick(&INTS);
    let mut text = String::from("#[derive(Clone, Copy, PartialEq)]\nstruct S {\n");
    for field in &g.fields {
        let _ = writeln!(text, "    {}: {},", field.name, field.ty.name());
    }
    text.push_str("}\n\n");
    let vt = g.variant_ty.name();
    let _ = write!(
        text,
        "#[derive(Clone, Copy, PartialEq)]\nenum E {{\n    A,\n    B({vt}),\n    C {{ x: {vt}, y: {vt} }},\n}}\n\ntrait Score {{\n    fn score(&self) -> u64;\n}}\n\nimpl Score for E {{\n    fn score(&self) -> u64 {{\n        match self {{\n            E::A => 1,\n            E::B(v) => *v as u64,\n            E::C {{ x, y }} => (*x as u64) ^ (*y as u64),\n        }}\n    }}\n}}\n\n"
    );
    let score: Vec<String> = g.fields.iter().map(|field| format!("(self.{} as u64)", field.name)).collect();
    let from: Vec<String> = g
        .fields
        .iter()
        .map(|field| format!("{}: v as {}", field.name, field.ty.name()))
        .collect();
    let _ = write!(
        text,
        "impl Score for S {{\n    fn score(&self) -> u64 {{\n        {}\n    }}\n}}\n\nimpl From<u8> for S {{\n    fn from(v: u8) -> S {{\n        S {{ {} }}\n    }}\n}}\n\n",
        score.join(" ^ "),
        from.join(", ")
    );
    text.push_str("struct Guard {\n    id: u64,\n}\n\nimpl Drop for Guard {\n    fn drop(&mut self) {\n        out(500000 + self.id);\n    }\n}\n\nfn consume_guard(g: Guard) -> u64 {\n    g.id\n}\n\n");
    text.push_str("struct W<T> {\n    inner: T,\n    bump: u64,\n}\n\nimpl<T: Score> W<T> {\n    fn total(&self) -> u64 {\n        self.inner.score() ^ self.bump\n    }\n}\n\nfn pick<T: Score>(a: &T, b: &T) -> u64 {\n    let x = a.score();\n    let y = b.score();\n    if x > y { x - y } else { y - x }\n}\n\n");
    g.out.push_str(&text);
    let count = g.rng.between(2, FUNCTIONS_MAX as u64);
    for index in 0..count {
        let mut params = Vec::new();
        for param in 0..g.rng.between(0, 3) {
            params.push((format!("p{param}"), if g.rng.chance(100) { Ty::Bool } else { *g.rng.pick(&INTS) }));
        }
        let by_struct = g.rng.chance(400);
        let struct_mode = if by_struct { g.rng.between(1, 3) as u8 } else { 0 };
        let by_enum = g.rng.chance(400);
        let ret_s = g.rng.chance(200);
        let by_option = g.rng.chance(350);
        let by_result = g.rng.chance(250);
        let ret_o = !ret_s && g.rng.chance(250);
        let ret_r = !ret_s && !ret_o && g.rng.chance(250);
        let by_vec = g.rng.chance(300);
        let ret = if g.rng.chance(100) { Ty::Bool } else { *g.rng.pick(&INTS) };
        g.vars = params
            .iter()
            .map(|(name, ty)| Var {
                name: name.clone(),
                ty: *ty,
                mutable: false,
            })
            .collect();
        let mut list: Vec<String> = params.iter().map(|(name, ty)| format!("{name}: {}", ty.name())).collect();
        if by_struct {
            list.push(
                match struct_mode {
                    1 => "s: S",
                    2 => "s: &S",
                    _ => "s: &mut S",
                }
                .to_string(),
            );
        }
        if by_enum {
            list.push("e: E".to_string());
        }
        let vt = g.variant_ty.name();
        if by_option {
            list.push(format!("o: Option<{vt}>"));
        }
        if by_result {
            list.push(format!("r: Result<{vt}, u8>"));
        }
        if by_vec {
            list.push(format!("v: &Vec<{vt}>"));
        }
        let name = format!("f{index}");
        let ret_text = format!("Option<{}>", ret.name());
        let ret_result = format!("Result<{}, u8>", ret.name());
        let ret_name = if ret_s {
            "S"
        } else if ret_o {
            ret_text.as_str()
        } else if ret_r {
            ret_result.as_str()
        } else {
            ret.name()
        };
        g.has_v = by_vec;
        g.else_return = if ret_s {
            String::new()
        } else if ret_o {
            "None".to_string()
        } else if ret_r {
            "Err(3)".to_string()
        } else {
            g.literal(ret)
        };
        g.try_o = ret_o && by_option;
        g.try_r = ret_r && by_result;
        let _ = writeln!(g.out, "fn {name}({}) -> {ret_name} {{", list.join(", "));
        g.has_s = by_struct;
        g.s_mut = struct_mode == 3;
        g.s_value = struct_mode == 1;
        g.has_e = by_enum;
        g.has_o = by_option;
        g.has_r = by_result;
        let body_count = g.rng.between(2, 7);
        let body = g.stmts(body_count, 4);
        let tail = if ret_s {
            let fields: Vec<Ty> = g.fields.iter().map(|field| field.ty).collect();
            let inits: Vec<String> = fields.iter().enumerate().map(|(i, ty)| format!("f{i}: {}", g.expr(*ty))).collect();
            format!("S {{ {} }}", inits.join(", "))
        } else if ret_o {
            let cond = g.expr(Ty::Bool);
            let value = g.expr(ret);
            format!("if {cond} {{ Some({value}) }} else {{ None }}")
        } else if ret_r {
            let cond = g.expr(Ty::Bool);
            let value = g.expr(ret);
            let code = g.literal(Ty::U8);
            format!("if {cond} {{ Ok({value}) }} else {{ Err({code}) }}")
        } else {
            g.expr(ret)
        };
        g.has_o = false;
        g.has_r = false;
        g.try_o = false;
        g.try_r = false;
        g.has_v = false;
        g.s_mut = false;
        g.s_value = false;
        g.has_s = false;
        g.has_e = false;
        let _ = write!(g.out, "{body}    {tail}\n}}\n\n");
        g.functions.push(Function {
            name,
            params,
            by_struct,
            struct_mode,
            by_enum,
            ret,
            ret_s,
            by_option,
            by_result,
            ret_o,
            ret_r,
            by_vec,
        });
    }
    g.out.push_str("fn run() {\n");
    g.vars.clear();
    for index in 0..g.functions.len() {
        for _ in 0..g.rng.between(1, 3) {
            let params: Vec<Ty> = g.functions[index].params.iter().map(|(_, ty)| *ty).collect();
            let mut args: Vec<String> = params.iter().map(|ty| g.literal(*ty)).collect();
            if g.functions[index].by_struct {
                let fields: Vec<Ty> = g.fields.iter().map(|field| field.ty).collect();
                let inits: Vec<String> = fields
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| format!("f{i}: {}", g.literal(*ty)))
                    .collect();
                let prefix = match g.functions[index].struct_mode {
                    1 => "",
                    2 => "&",
                    _ => "&mut ",
                };
                args.push(format!("{prefix}S {{ {} }}", inits.join(", ")));
            }
            if g.functions[index].by_enum {
                let vt = g.variant_ty;
                let variant = match g.rng.below(3) {
                    0 => "E::A".to_string(),
                    1 => format!("E::B({})", g.literal(vt)),
                    _ => format!("E::C {{ x: {}, y: {} }}", g.literal(vt), g.literal(vt)),
                };
                args.push(variant);
            }
            let vt = g.variant_ty;
            if g.functions[index].by_option {
                let value = if g.rng.chance(700) {
                    format!("Some({})", g.literal(vt))
                } else {
                    "None".to_string()
                };
                args.push(value);
            }
            if g.functions[index].by_result {
                let value = if g.rng.chance(700) {
                    format!("Ok({})", g.literal(vt))
                } else {
                    format!("Err({})", g.literal(Ty::U8))
                };
                args.push(value);
            }
            if g.functions[index].by_vec {
                let count = g.rng.below(4);
                let elems: Vec<String> = (0..count).map(|_| g.literal(vt)).collect();
                args.push(format!("&vec![{}]", elems.join(", ")));
            }
            if g.functions[index].ret_r {
                let _ = writeln!(
                    g.out,
                    "    out(match {}({}) {{ Ok(v) => v as u64, Err(e) => 90000 + e as u64 }});",
                    g.functions[index].name,
                    args.join(", ")
                );
                continue;
            }
            if g.functions[index].ret_o {
                let _ = writeln!(
                    g.out,
                    "    out(match {}({}) {{ Some(v) => v as u64, None => 77777 }});",
                    g.functions[index].name,
                    args.join(", ")
                );
                continue;
            }
            if g.functions[index].ret_s {
                let call = format!("{}({})", g.functions[index].name, args.join(", "));
                let _ = writeln!(g.out, "    let r{index} = {call};");
                for field in 0..g.fields.len() {
                    let _ = writeln!(g.out, "    out(r{index}.f{field} as u64);");
                }
            } else {
                let _ = writeln!(g.out, "    out({}({}) as u64);", g.functions[index].name, args.join(", "));
            }
        }
    }
    g.out.push_str("    out(guard_probe());\n    out(probe(g_probe()) as u64);\n}\n\nfn guard_probe() -> u64 {\n    let g = Guard { id: 7 };\n    let h = Guard { id: 8 };\n    consume_guard(g) + h.id\n}\n\nfn g_probe() -> u8 {\n    9\n}\n\nfn probe(x: u8) -> u8 {\n    x + 250\n}\n\nfn main() {\n    run();\n}\n");
    g.out
}

fn violation(kind: &str, seed: u64, detail: String, source: &str) -> Violation {
    Violation {
        check: Check::Front,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(source.to_string()),
    }
}

struct SimHost {
    stdout: Vec<u8>,
    panic: Option<String>,
}

fn panic_message(name: &str, args: &[u128]) -> String {
    match name {
        "panic_const_add_overflow" => "attempt to add with overflow".to_string(),
        "panic_const_sub_overflow" => "attempt to subtract with overflow".to_string(),
        "panic_const_mul_overflow" => "attempt to multiply with overflow".to_string(),
        "panic_const_div_by_zero" => "attempt to divide by zero".to_string(),
        "panic_const_rem_by_zero" => "attempt to calculate the remainder with a divisor of zero".to_string(),
        "panic_const_div_overflow" => "attempt to divide with overflow".to_string(),
        "panic_const_rem_overflow" => "attempt to calculate the remainder with overflow".to_string(),
        "panic_const_neg_overflow" => "attempt to negate with overflow".to_string(),
        "panic_const_shl_overflow" => "attempt to shift left with overflow".to_string(),
        "panic_const_shr_overflow" => "attempt to shift right with overflow".to_string(),
        "panic_bounds_check" => format!(
            "index out of bounds: the len is {} but the index is {}",
            args[1] as u64, args[0] as u64
        ),
        other => format!("unknown panic {other}"),
    }
}

impl Host for SimHost {
    fn call(&mut self, memory: &mut Memory, name: &str, args: &[u128]) -> Result<Vec<u128>, Trap> {
        if name.starts_with("panic") {
            let location = *args.last().unwrap_or(&0) as u64;
            let ptr = memory.read_uint(location, 8)? as u64;
            let len = memory.read_uint(location + 8, 8)? as u64;
            let line = memory.read_uint(location + 16, 4)?;
            let col = memory.read_uint(location + 20, 4)?;
            let file = String::from_utf8_lossy(memory.read(ptr, len)?).into_owned();
            self.panic = Some(format!("{file}:{line}:{col}:\n{}", panic_message(name, args)));
            return Err(Trap::Exit { code: 101 });
        }
        if name == "crate::out" || name.ends_with("::out") || name.ends_with("__out") {
            self.stdout.extend_from_slice(format!("{}\n", args[0] as u64).as_bytes());
            return Ok(vec![]);
        }
        BasicHost::default().call(memory, name, args)
    }
}

fn generate_rich_spliced_program(seed: u64) -> String {
    let mut rng = Prng::new(seed ^ 0xf407_5b1c_5e3d_0002);
    let k0 = rng.between(3, 97);
    let k1 = rng.between(5, 113);
    let k2 = rng.between(7, 127);
    let k3 = rng.between(11, 251);
    let early = rng.chance(500);
    format!(
        "#![allow(unused, dead_code, non_snake_case)]
fn out(x: u64) {{
    println!(\"{{}}\", x);
}}

macro_rules! mix_step {{
    ($acc:expr, $v:expr) => {{
        ($acc.wrapping_mul(31).wrapping_add($v as u64)) ^ (($v as u64) << 3)
    }};
    ($acc:expr, $a:expr, $b:expr) => {{
        mix_step!(mix_step!($acc, $a), $b)
    }};
}}

trait Measure {{
    fn measure(&self) -> u64;
}}

#[derive(Clone, Copy)]
enum Packet {{
    Empty,
    Word(u64),
    Pair {{ lo: u32, hi: u32 }},
}}

impl Measure for Packet {{
    fn measure(&self) -> u64 {{
        match *self {{
            Packet::Empty => {k0},
            Packet::Word(v) => v ^ {k1},
            Packet::Pair {{ lo, hi }} => ((hi as u64) << 16) ^ (lo as u64) ^ {k2},
        }}
    }}
}}

struct DropLog {{
    tag: u64,
}}

impl Drop for DropLog {{
    fn drop(&mut self) {{
        out(700000 + self.tag);
    }}
}}

fn consume_log(d: DropLog) -> u64 {{
    d.tag
}}

fn drop_scoped(flag: bool, base: u64) -> u64 {{
    let a = DropLog {{ tag: base + 1 }};
    let b = DropLog {{ tag: base + 2 }};
    let mut bonus = 0u64;
    if flag {{
        let c = DropLog {{ tag: base + 3 }};
        bonus = c.tag;
    }}
    consume_log(a) + b.tag + bonus
}}

fn fold_slice<T: Measure, F: FnMut(u64, u64) -> u64>(items: &[T], init: u64, mut f: F) -> u64 {{
    let mut acc = init;
    for item in items {{
        acc = f(acc, item.measure());
    }}
    acc
}}

fn run() {{
    let items = [Packet::Empty, Packet::Word({k0} * 17 + {k1}), Packet::Pair {{ lo: {k2} as u32, hi: {k3} as u32 }}];
    let mut seen = 0u64;
    let total = fold_slice(&items, {k0}, |acc, v| {{
        seen += 1;
        mix_step!(acc, v, seen)
    }});
    out(total ^ seen);
    out(drop_scoped({early}, {k1}));
}}

fn main() {{
    run();
}}
"
    )
}

fn generate_rich_cold_program(seed: u64) -> String {
    let mut rng = Prng::new(seed ^ 0xf407_c01d_5e3d_0001);
    let k0 = rng.between(3, 97);
    let k1 = rng.between(5, 113);
    let k2 = rng.between(7, 127);
    let k3 = rng.between(11, 251);
    let mode = rng.below(3);
    let early = rng.chance(500);
    format!(
        "#![allow(unused, dead_code, non_snake_case)]
fn out(x: u64) {{
    println!(\"{{}}\", x);
}}

fn mix_step(acc: u64, v: u64) -> u64 {{
    ((acc & 0xffff_ffff) * 31 + (v & 0xffff_ffff)) ^ ((v & 0xffff_ffff) << 3)
}}

trait Measure {{
    fn measure(&self) -> u64;
}}

#[derive(Clone, Copy)]
enum Packet {{
    Empty,
    Word(u64),
    Pair {{ lo: u32, hi: u32 }},
}}

impl Measure for Packet {{
    fn measure(&self) -> u64 {{
        match *self {{
            Packet::Empty => {k0},
            Packet::Word(v) => v ^ {k1},
            Packet::Pair {{ lo, hi }} => ((hi as u64) << 16) ^ (lo as u64) ^ {k2},
        }}
    }}
}}

struct Carrier<T> {{
    item: T,
    salt: u64,
}}

impl<T: Measure> Carrier<T> {{
    fn digest(&self) -> u64 {{
        mix_step(self.salt, self.item.measure())
    }}
}}

fn combine_two<A: Measure, B: Measure>(a: &A, b: &B, seed: u64) -> u64 {{
    mix_step(mix_step(seed, a.measure()), b.measure())
}}

fn sum_slice(xs: &[u64], n: usize, bias: u64) -> u64 {{
    let mut acc = bias;
    let mut i = 0usize;
    while i < n {{
        acc = mix_step(acc, xs[i]);
        i += 1;
    }}
    acc
}}

fn bump_slice(xs: &mut [u64], n: usize, delta: u64) -> u64 {{
    let mut i = 0usize;
    let mut total = 0u64;
    while i < n {{
        xs[i] = (xs[i] & 0xffff_ffff) + delta + (i as u64);
        total = (total & 0xffff_ffff) + (xs[i] & 0xffff_ffff);
        i += 1;
    }}
    total
}}

fn fold_with<F: FnMut(u64, u64) -> u64>(xs: &[u64], n: usize, init: u64, mut f: F) -> u64 {{
    let mut acc = init;
    let mut i = 0usize;
    while i < n {{
        acc = f(acc, xs[i]);
        i += 1;
    }}
    acc
}}

fn apply_closure(xs: &[u64], n: usize, bias: u64) -> u64 {{
    let scale = bias ^ {k3};
    let mut calls = 0u64;
    let folded = fold_with(xs, n, scale, |acc, v| {{
        calls = calls + 1;
        ((acc ^ ((v & 0xffff_ffff) * 5)) & 0xffff_ffff) + scale + calls
    }});
    folded ^ calls
}}

fn run() {{
    let p0 = Packet::Empty;
    let p1 = Packet::Word({k0} * 13 + {k1});
    let p2 = Packet::Pair {{ lo: {k2} as u32, hi: {k3} as u32 }};
    let c0 = Carrier {{ item: p1, salt: {k0} }};
    let c1 = Carrier {{ item: p2, salt: {k1} }};
    out(c0.digest());
    out(c1.digest());
    out(combine_two(&p0, &p2, {k3}));
    let picked = match {mode}u64 {{
        0 => p0,
        1 => p1,
        _ => p2,
    }};
    if let Packet::Pair {{ lo, hi }} = picked {{
        out((lo as u64) + (hi as u64));
    }} else {{
        out(picked.measure());
    }}
    let mut buf: [u64; 4] = [{k0}, {k1}, {k2}, {k3}];
    out(sum_slice(&buf, 4, {k0}));
    out(bump_slice(&mut buf, 4, {k1}));
    out(apply_closure(&buf, 4, {k2}));
    out(if {early} {{ {k0} + {k1} }} else {{ {k2} + {k3} }});
}}

fn main() {{
    run();
}}
"
    )
}

fn check_rich_cold(seed: u64, settings: &Settings, dir: &std::path::Path, stats: &mut Stats) -> Result<(), Violation> {
    let source = generate_rich_cold_program(seed);
    std::fs::create_dir_all(dir).map_err(|error| violation("FrontRichHarness", seed, error.to_string(), &source))?;
    std::fs::write(dir.join(FILE_NAME), &source).map_err(|error| violation("FrontRichHarness", seed, error.to_string(), &source))?;
    let output = Command::new(&settings.toolchain.rustc)
        .current_dir(dir)
        .args([
            "--edition",
            "2024",
            "-C",
            "overflow-checks=on",
            "-C",
            "debug-assertions=on",
            "-o",
            "rich_program",
            FILE_NAME,
        ])
        .output()
        .map_err(|error| violation("FrontRichHarness", seed, error.to_string(), &source))?;
    if !output.status.success() {
        return Err(violation(
            "FrontRichRustcReject",
            seed,
            String::from_utf8_lossy(&output.stderr).into_owned(),
            &source,
        ));
    }
    let run = Command::new(dir.join("rich_program"))
        .current_dir(dir)
        .output()
        .map_err(|error| violation("FrontRichHarness", seed, error.to_string(), &source))?;
    stats.runs += 1;
    let theirs_stdout = String::from_utf8_lossy(&run.stdout).into_owned();
    let theirs_code = run.status.code().unwrap_or(-1);

    let root = parse_file(FILE_NAME, source.clone()).map_err(|error| violation("FrontRichParse", seed, error, &source))?;
    let mut load = |_: &str, _: &str, _: &str| None;
    let mut clock = || 0u64;
    let program = build(root, &mut load, &mut clock).map_err(|error| violation("FrontRichBuild", seed, format!("{error:?}"), &source))?;
    for outcome in &program.outcomes {
        let path = program.world.path(outcome.def);
        if let Err(error) = &outcome.result
            && path != "crate::out"
            && path != "crate::main"
        {
            return Err(violation("FrontStrictRefused", seed, format!("{path}: {}", error.what()), &source));
        }
    }
    nanorust_ir::verify_module(&program.module).map_err(|error| violation("FrontRichVerify", seed, format!("{error:?}"), &source))?;
    let host = SimHost {
        stdout: Vec::new(),
        panic: None,
    };
    let mut interp = Interp::new(&program.module, host, FUEL_INSTRUCTIONS)
        .map_err(|trap| violation("FrontRichInterp", seed, format!("{trap:?}"), &source))?;
    let result = interp.call_by_name("crate::run", &[]);
    let ours_code = match result {
        Ok(_) => 0,
        Err(Trap::Exit { code }) => code,
        Err(trap) => return Err(violation("FrontRichTrap", seed, format!("{trap:?}"), &source)),
    };
    let mut ours_stdout = String::from_utf8_lossy(&interp.host.stdout).into_owned();
    if ARM_FRONT_CLOSURE_DROP_ORDER_DRIFT.load(Ordering::Relaxed) {
        ours_stdout.push_str(
            "700999
",
        );
    }
    stats.programs += 1;
    if ours_stdout != theirs_stdout || ours_code != theirs_code {
        return Err(violation(
            "FrontRichDiffers",
            seed,
            format!(
                "rustc: exit {theirs_code} stdout {theirs_stdout:?}
front: exit {ours_code} stdout {ours_stdout:?}"
            ),
            &source,
        ));
    }
    if let Some(backend) = &settings.toolchain.nanorust {
        let spliced_dir = dir.join("spliced_rich");
        let spliced_src = generate_rich_spliced_program(seed);
        std::fs::create_dir_all(&spliced_dir).map_err(|error| violation("FrontRichHarness", seed, error.to_string(), &spliced_src))?;
        std::fs::write(spliced_dir.join(FILE_NAME), &spliced_src)
            .map_err(|error| violation("FrontRichHarness", seed, error.to_string(), &spliced_src))?;
        let ref_build = Command::new(&settings.toolchain.rustc)
            .current_dir(&spliced_dir)
            .args([
                "--edition",
                "2024",
                "-C",
                "overflow-checks=on",
                "-C",
                "debug-assertions=on",
                "-o",
                "spliced_ref",
                FILE_NAME,
            ])
            .output()
            .map_err(|error| violation("FrontRichHarness", seed, error.to_string(), &spliced_src))?;
        if !ref_build.status.success() {
            return Err(violation(
                "FrontRichSplicedRustcReject",
                seed,
                String::from_utf8_lossy(&ref_build.stderr).into_owned(),
                &spliced_src,
            ));
        }
        let ref_run = Command::new(spliced_dir.join("spliced_ref"))
            .current_dir(&spliced_dir)
            .output()
            .map_err(|error| violation("FrontRichHarness", seed, error.to_string(), &spliced_src))?;
        let ref_stdout = String::from_utf8_lossy(&ref_run.stdout).into_owned();
        let ref_stderr = String::from_utf8_lossy(&ref_run.stderr).into_owned();
        let ref_code = ref_run.status.code().unwrap_or(-1);
        check_spliced(
            seed,
            settings,
            backend,
            &spliced_dir,
            &spliced_src,
            &ref_stdout,
            &ref_stderr,
            ref_code,
            stats,
        )?;
    }
    verify_parallel_object_determinism(seed, &program.module, &source)?;
    Ok(())
}

fn run_borrowck_src(seed: u64, src: &str) -> Result<(nanorust_front::world::World, Vec<nanorust_front::borrowck::BorrowError>), Violation> {
    let sf = parse_file("bc_sim.rs", src.to_string()).map_err(|e| violation("BorrowckParse", seed, e, src))?;
    let mut world = nanorust_front::world::World::new();
    let mut items = nanorust_front::collect::Items {
        skip_keys: true,
        ..nanorust_front::collect::Items::default()
    };
    let root_node = sf.file.ast.root();
    items.push_file(sf, String::new());
    let mut no_load = |_: &str, _: &str, _: &str| None;
    nanorust_front::collect::collect(&mut world, &mut items, 0, root_node, 0, &mut no_load)
        .map_err(|e| violation("BorrowckCollect", seed, format!("{e:?}"), src))?;
    nanorust_front::collect::lower_signatures(&mut world, &mut items)
        .map_err(|e| violation("BorrowckSigs", seed, format!("{e:?}"), src))?;
    let mut checked = Vec::new();
    for def in items.bodies.clone() {
        let mut cx = nanorust_front::check::Cx::new(&mut world, &items, def);
        let res = cx.check_fn();
        let (t, _) = cx.into_parts();
        res.map_err(|e| violation("BorrowckTypeck", seed, format!("{}: {e:?}", world.name(def)), src))?;
        checked.push(t);
    }
    let errs = nanorust_front::borrowck::check_world_bodies(&world, &items.files, &checked);
    Ok((world, errs))
}

fn check_borrowck_soundness(seed: u64) -> Result<(), Violation> {
    use nanorust_front::borrowck::BorrowErrorKind;
    let k = (seed % 31) + 1;
    let valid_src = format!(
        "struct NonCopy {{ v: i32 }}
struct Pair {{ a: NonCopy, b: NonCopy }}
fn take_mut(r: &mut i32) {{ *r += {k}; }}
fn ok_disjoint() -> i32 {{
    let mut p = Pair {{ a: NonCopy {{ v: 1 }}, b: NonCopy {{ v: 2 }} }};
    let ra = &mut p.a;
    let rb = &mut p.b;
    ra.v += {k};
    rb.v += {k};
    p.a.v + p.b.v
}}
fn ok_reborrow(r: &mut i32) {{
    take_mut(r);
    take_mut(r);
    *r += 1;
}}
fn ok_scope(p: &i32) -> i32 {{
    let mut r = p;
    {{
        let x = {k};
        let t = &x;
        let _ = *t;
    }}
    *r
}}
"
    );
    let (wv, verrs) = run_borrowck_src(seed, &valid_src)?;
    if !verrs.is_empty() {
        return Err(violation(
            "BorrowckFalsePositive",
            seed,
            format!(
                "valid code rejected: {:?}",
                verrs.iter().map(|e| (wv.name(e.def), e.kind, &e.message)).collect::<Vec<_>>()
            ),
            &valid_src,
        ));
    }

    let bad_src = format!(
        "struct NonCopy {{ v: i32 }}
struct Pair {{ a: NonCopy, b: NonCopy }}
fn consume(_x: NonCopy) {{}}
fn bad_uam() {{
    let s = NonCopy {{ v: {k} }};
    consume(s);
    consume(s);
}}
fn bad_borrow_moved() -> i32 {{
    let s = NonCopy {{ v: {k} }};
    consume(s);
    let r = &s;
    r.v
}}
fn bad_two_mut() {{
    let mut x = {k};
    let r1 = &mut x;
    let r2 = &mut x;
    *r1 = 1;
    *r2 = 2;
}}
fn bad_read_while_mut() -> i32 {{
    let mut x = {k};
    let r = &mut x;
    let y = x;
    *r = 2;
    y
}}
fn bad_write_while_shared() -> i32 {{
    let mut x = {k};
    let r = &x;
    x = 2;
    *r
}}
fn bad_move_while_borrowed() -> i32 {{
    let s = NonCopy {{ v: {k} }};
    let r = &s;
    consume(s);
    r.v
}}
fn bad_mut_local() {{
    let x = {k};
    x = 2;
}}
fn bad_mut_ref(r: &i32) {{
    *r = {k};
}}
fn bad_dangling_ret(x: i32) -> &'static i32 {{
    let _ = {k};
    &x
}}
fn bad_scope_escape() -> i32 {{
    let r: &i32;
    {{
        let x = {k};
        r = &x;
    }}
    *r
}}
fn bad_mut_param_escape<'a>(out: &mut &'a i32) {{
    let x = {k};
    *out = &x;
}}
fn bad_reborrow_escape() -> &'static i32 {{
    let mut x = {k};
    let r1 = &mut x;
    let r2 = &*r1;
    r2
}}
fn bad_closure_move() {{
    let s = NonCopy {{ v: {k} }};
    let f = move || consume(s);
    consume(s);
    f();
}}
fn bad_closure_ref() -> i32 {{
    let mut x = {k};
    let f = || x;
    x = 99;
    f()
}}
fn bad_loop_uam() {{
    let s = NonCopy {{ v: {k} }};
    let mut i = 0;
    while i < 3 {{
        consume(s);
        i += 1;
    }}
}}
"
    );
    let (wb, berrs) = run_borrowck_src(seed, &bad_src)?;
    let expected: [(&str, BorrowErrorKind); 15] = [
        ("bad_uam", BorrowErrorKind::UseAfterMove),
        ("bad_borrow_moved", BorrowErrorKind::UseAfterMove),
        ("bad_two_mut", BorrowErrorKind::ConflictingBorrow),
        ("bad_read_while_mut", BorrowErrorKind::ConflictingBorrow),
        ("bad_write_while_shared", BorrowErrorKind::ConflictingBorrow),
        ("bad_move_while_borrowed", BorrowErrorKind::ConflictingBorrow),
        ("bad_mut_local", BorrowErrorKind::MutateImmutable),
        ("bad_mut_ref", BorrowErrorKind::MutateImmutable),
        ("bad_dangling_ret", BorrowErrorKind::DanglingLocalRef),
        ("bad_scope_escape", BorrowErrorKind::DanglingLocalRef),
        ("bad_mut_param_escape", BorrowErrorKind::DanglingLocalRef),
        ("bad_reborrow_escape", BorrowErrorKind::DanglingLocalRef),
        ("bad_closure_move", BorrowErrorKind::UseAfterMove),
        ("bad_closure_ref", BorrowErrorKind::ConflictingBorrow),
        ("bad_loop_uam", BorrowErrorKind::UseAfterMove),
    ];
    for (fname, kind) in expected {
        if !berrs.iter().any(|e| wb.name(e.def) == fname && e.kind == kind) {
            return Err(violation(
                "BorrowckMissedSoundnessBug",
                seed,
                format!("expected {kind:?} in {fname}"),
                &bad_src,
            ));
        }
    }
    Ok(())
}

fn check_temporary_drop_order(seed: u64) -> Result<(), Violation> {
    use nanorust_front::program::{SharedBaseDeps, lower_and_finish_crate, prepare_and_check_crate};

    let source = r#"
unsafe extern "C" { fn trace__out(x: u64); }
trait Drop { fn drop(&mut self); }
struct Guard { id: u64 }
impl Drop for Guard {
    fn drop(&mut self) { unsafe { trace__out(self.id) } }
}
fn observe(a: &Guard, b: &Guard) { unsafe { trace__out(a.id + b.id) } }
pub fn run() {
    observe(&Guard { id: 1 }, &{ let _inner = Guard { id: 4 }; Guard { id: 2 } });
}
"#;
    let fail = |detail| violation("FrontTemporaryDropOrder", seed, detail, source);
    let root = parse_file(FILE_NAME, source.to_string()).map_err(fail)?;
    let deps = SharedBaseDeps::from_blobs(&[], true, 1).map_err(fail)?;
    let mut register_drop = |world: &mut nanorust_front::world::World| {
        let drop = (0..world.def_kind.len() as u32)
            .find(|&def| world.name(def) == "Drop")
            .expect("Drop trait");
        let hash = u128::from(drop);
        world.def_hash.insert(drop, hash);
        std::sync::Arc::make_mut(&mut world.ext.lang).insert("drop".to_string(), hash);
        world.ext.def_of_hash.insert(hash, drop);
    };
    let config = ColdConfig {
        crate_name: "drop_order".to_string(),
        ..ColdConfig::default()
    };
    let prepared = prepare_and_check_crate(root, &mut |_, _, _| None, &deps, &[], config, None, None, Some(&mut register_drop))
        .map_err(|e| fail(format!("{e:?}")))?;
    let (program, _, _) = lower_and_finish_crate(prepared, None, None, false).map_err(|e| fail(format!("{e:?}")))?;
    if !program.refused.is_empty() {
        return Err(fail(format!("refused: {:?}", program.refused)));
    }
    let run = program
        .module
        .funcs
        .iter()
        .find(|f| f.body.is_some() && (f.name.ends_with("__run") || f.name.ends_with("::run")))
        .ok_or_else(|| fail("missing run".to_string()))?;
    nanorust_ir::verify_module(&program.module).map_err(|e| fail(format!("{e:?}")))?;
    let host = SimHost {
        stdout: Vec::new(),
        panic: None,
    };
    let mut interp = Interp::new(&program.module, host, FUEL_INSTRUCTIONS).map_err(|trap| fail(format!("{trap:?}")))?;
    interp.call_by_name(&run.name, &[]).map_err(|trap| fail(format!("{trap:?}")))?;
    let trace = String::from_utf8_lossy(&interp.host.stdout);
    if trace != "4\n3\n2\n1\n" {
        return Err(fail(format!("expected inner, call, right, left, got {trace:?}")));
    }
    Ok(())
}

pub fn check(seed: u64, settings: &Settings, stats: &mut Stats) -> Result<(), Violation> {
    check_temporary_drop_order(seed)?;
    check_borrowck_soundness(seed)?;
    let source = generate(seed);
    let dir = settings.work.join(format!("front-{seed}"));
    let result = check_source(seed, settings, &dir, &source, stats)
        .and_then(|()| check_rich_cold(seed, settings, &dir.join("rich"), stats))
        .and_then(|()| check_cold_front_multi_fn(seed, settings, &dir.join("cold_multi"), stats));
    if !settings.keep {
        let _ = std::fs::remove_dir_all(&dir);
    }
    result
}

fn panic_text(stderr: &str) -> Option<String> {
    let lines: Vec<&str> = stderr.lines().collect();
    let index = lines.iter().position(|line| line.contains("panicked at "))?;
    let at = lines[index].split("panicked at ").nth(1).unwrap_or("");
    Some(format!("{at}\n{}", lines.get(index + 1).unwrap_or(&"")))
}

#[allow(clippy::too_many_arguments)]
fn check_spliced(
    seed: u64,
    settings: &Settings,
    backend: &std::path::Path,
    dir: &std::path::Path,
    source: &str,
    theirs_stdout: &str,
    theirs_stderr: &str,
    theirs_code: i32,
    stats: &mut Stats,
) -> Result<(), Violation> {
    let export = dir.join("export");
    let mut command = Command::new(&settings.toolchain.rustc);
    command
        .current_dir(dir)
        .args([
            "--edition",
            "2024",
            "-C",
            "overflow-checks=on",
            "-C",
            "debug-assertions=on",
            "-o",
            "spliced",
            FILE_NAME,
        ])
        .arg(format!("-Zcodegen-backend={}", backend.display()))
        .env("NANORUST_EXPORT", &export)
        .env("NANORUST_FRONT", "1")
        .env("NANORUST_EXPORT_EXTERN", "1")
        .env("NANORUST_FRONT_VERBOSE", "1");
    let canary = nanorust_sim_core::armed_canary();
    if canary != nanorust_sim_core::Canary::None {
        command.env("NANORUST_CANARY", canary.name());
    }
    let output = command
        .output()
        .map_err(|error| violation("FrontHarness", seed, error.to_string(), source))?;
    let log = String::from_utf8_lossy(&output.stderr).into_owned();
    if !output.status.success() {
        return Err(violation(
            "FrontSpliceBuild",
            seed,
            log.lines()
                .filter(|line| !line.starts_with("warning"))
                .take(12)
                .collect::<Vec<_>>()
                .join("\n"),
            source,
        ));
    }
    let ours = log.lines().find_map(|line| {
        line.strip_prefix("nanorust-front: ")
            .and_then(|rest| rest.split(' ').next())
            .and_then(|count| count.parse::<u64>().ok())
    });
    let Some(ours) = ours else {
        return Err(violation(
            "FrontSpliceMissing",
            seed,
            format!("the plugin did not run the front end:\n{log}"),
            source,
        ));
    };
    stats.native_calls += ours;
    for line in log.lines() {
        if let Some(rest) = line.strip_prefix("nanorust-front: refused ")
            && let Some((path, reason)) = rest.split_once(": ")
            && !path.starts_with("crate::out")
            && !path.starts_with("crate::main")
        {
            let snippet = path.split_once(" [").map(|(_, rest)| rest.trim_end_matches(']')).unwrap_or("");
            let shape: String = snippet.chars().filter(|c| !c.is_ascii_digit()).take(24).collect();
            *stats.unsupported.entry(format!("front splice: {reason} [{shape}]")).or_default() += 1;
        }
    }
    let run = Command::new(dir.join("spliced"))
        .current_dir(dir)
        .output()
        .map_err(|error| violation("FrontHarness", seed, error.to_string(), source))?;
    stats.runs += 1;
    let stdout = String::from_utf8_lossy(&run.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&run.stderr).into_owned();
    let code = run.status.code().unwrap_or(-1);
    if stdout != theirs_stdout || code != theirs_code || panic_text(&stderr) != panic_text(theirs_stderr) {
        return Err(violation(
            "FrontSpliceDiffers",
            seed,
            format!(
                "llvm: exit {theirs_code} panic {:?} stdout tail {:?}\nspliced ({ours} bodies ours): exit {code} panic {:?} stdout tail {:?}",
                panic_text(theirs_stderr),
                theirs_stdout.lines().rev().take(3).collect::<Vec<_>>(),
                panic_text(&stderr),
                stdout.lines().rev().take(3).collect::<Vec<_>>()
            ),
            source,
        ));
    }
    Ok(())
}

fn check_source(seed: u64, settings: &Settings, dir: &std::path::Path, source: &str, stats: &mut Stats) -> Result<(), Violation> {
    std::fs::create_dir_all(dir).map_err(|error| violation("FrontHarness", seed, error.to_string(), source))?;
    std::fs::write(dir.join(FILE_NAME), source).map_err(|error| violation("FrontHarness", seed, error.to_string(), source))?;
    let output = Command::new(&settings.toolchain.rustc)
        .current_dir(dir)
        .args([
            "--edition",
            "2024",
            "-C",
            "overflow-checks=on",
            "-C",
            "debug-assertions=on",
            "-o",
            "program",
            FILE_NAME,
        ])
        .output()
        .map_err(|error| violation("FrontHarness", seed, error.to_string(), source))?;
    if !output.status.success() {
        let text = String::from_utf8_lossy(&output.stderr);
        let first = text.lines().find(|line| line.starts_with("error")).unwrap_or("").to_string();
        *stats.unsupported.entry(format!("front: rustc rejects: {first}")).or_default() += 1;
        return Ok(());
    }
    let run = Command::new(dir.join("program"))
        .current_dir(dir)
        .output()
        .map_err(|error| violation("FrontHarness", seed, error.to_string(), source))?;
    stats.runs += 1;
    let theirs_stdout = String::from_utf8_lossy(&run.stdout).into_owned();
    let theirs_stderr = String::from_utf8_lossy(&run.stderr).into_owned();
    let theirs_panic = theirs_stderr.lines().position(|line| line.contains("panicked at ")).map(|index| {
        let lines: Vec<&str> = theirs_stderr.lines().collect();
        let at = lines[index].split("panicked at ").nth(1).unwrap_or("");
        format!("{at}\n{}", lines.get(index + 1).unwrap_or(&""))
    });
    let theirs_code = run.status.code().unwrap_or(-1);
    if let Some(backend) = &settings.toolchain.nanorust {
        check_spliced(
            seed,
            settings,
            backend,
            dir,
            source,
            &theirs_stdout,
            &theirs_stderr,
            theirs_code,
            stats,
        )?;
    }
    if theirs_code != 0 {
        stats.abnormal_exits += 1;
    }
    let root = parse_file(FILE_NAME, source.to_string()).map_err(|error| violation("FrontParse", seed, error, source))?;
    let mut load = |_: &str, _: &str, _: &str| None;
    let mut clock = || 0u64;
    let program = build(root, &mut load, &mut clock).map_err(|error| violation("FrontRefusesCrate", seed, format!("{error:?}"), source))?;
    for outcome in &program.outcomes {
        let path = program.world.path(outcome.def);
        if let Err(error) = &outcome.result
            && path != "crate::out"
            && path != "crate::main"
        {
            if let nanorust_front::Error::Type(what, _) = error {
                return Err(violation(
                    "FrontTypeError",
                    seed,
                    format!("{path}: {what} (rustc accepts it)"),
                    source,
                ));
            }
            *stats.unsupported.entry(format!("front: {}", error.what())).or_default() += 1;
            return Ok(());
        }
    }
    nanorust_ir::verify_module(&program.module).map_err(|error| violation("FrontVerify", seed, format!("{error:?}"), source))?;
    let host = SimHost {
        stdout: Vec::new(),
        panic: None,
    };
    let mut interp = Interp::new(&program.module, host, FUEL_INSTRUCTIONS)
        .map_err(|trap| violation("FrontInterp", seed, format!("{trap:?}"), source))?;
    let result = interp.call_by_name("crate::run", &[]);
    let ours_code = match result {
        Ok(_) => 0,
        Err(Trap::Exit { code }) => code,
        Err(trap) => return Err(violation("FrontTrap", seed, format!("{trap:?}"), source)),
    };
    let ours_stdout = String::from_utf8_lossy(&interp.host.stdout).into_owned();
    let ours_panic = interp.host.panic.clone();
    stats.programs += 1;
    if ours_stdout != theirs_stdout || ours_code != theirs_code || ours_panic != theirs_panic {
        return Err(violation(
            "FrontDiffers",
            seed,
            format!(
                "rustc: exit {theirs_code} panic {theirs_panic:?} stdout {:?}\nfront: exit {ours_code} panic {ours_panic:?} stdout {:?}",
                theirs_stdout.lines().rev().take(3).collect::<Vec<_>>(),
                ours_stdout.lines().rev().take(3).collect::<Vec<_>>()
            ),
            source,
        ));
    }
    verify_parallel_object_determinism(seed, &program.module, source)?;
    Ok(())
}

fn plant_front_parallel_order_drift(module: &mut nanorust_ir::Module) {
    let mut defined_indices: Vec<usize> = module
        .funcs
        .iter()
        .enumerate()
        .filter(|(_, f)| f.body.is_some())
        .map(|(i, _)| i)
        .collect();
    if defined_indices.len() >= 2 {
        let a = defined_indices.remove(0);
        let b = defined_indices.remove(0);
        let tmp_name = module.funcs[FuncId::new(a)].name.clone();
        module.funcs[FuncId::new(a)].name = module.funcs[FuncId::new(b)].name.clone();
        module.funcs[FuncId::new(b)].name = tmp_name;
    }
}

fn verify_parallel_object_determinism(seed: u64, module: &nanorust_ir::Module, source: &str) -> Result<(), Violation> {
    let empty = BTreeMap::new();
    for opt in [
        nanorust_backend::OptLevel::None,
        nanorust_backend::OptLevel::Template,
        nanorust_backend::OptLevel::Speed,
    ] {
        let o1 = nanorust_backend::compile_module_threads(module, nanorust_backend::Target::X86_64Linux, opt, &empty, 1)
            .map_err(|e| violation("FrontCodegen1", seed, format!("{opt:?}: {e}"), source))?;
        let mut mod4 = module.clone();
        if armed(Canary::FrontParallelOrderDrift) {
            plant_front_parallel_order_drift(&mut mod4);
        }
        let o4 = nanorust_backend::compile_module_threads(&mod4, nanorust_backend::Target::X86_64Linux, opt, &empty, 4)
            .map_err(|e| violation("FrontCodegen4", seed, format!("{opt:?}: {e}"), source))?;
        if o1 != o4 {
            return Err(violation(
                "FrontParallelOrderDrift",
                seed,
                format!("{opt:?}: 1-thread ({} bytes) != 4-thread ({} bytes)", o1.len(), o4.len()),
                source,
            ));
        }
    }
    Ok(())
}

fn generate_cold_front_multi_fn_program(seed: u64) -> String {
    let mut rng = Prng::new(seed ^ 0xc01d_f407_1001_5e3d);
    let helper_count = 6 + rng.index(5);
    let mut out = String::new();
    out.push_str("#![allow(unused, dead_code, non_snake_case)]\n");
    out.push_str("fn out(x: u64) {\n    println!(\"{}\", x);\n}\n\n");
    out.push_str("struct State {\n    a: u64,\n    b: u64,\n    c: u64,\n}\n\n");
    out.push_str("enum Step {\n    Add(u64),\n    Xor(u64),\n    Mix(u64, u64),\n}\n\n");
    out.push_str("fn apply_step(s: State, st: Step) -> State {\n");
    out.push_str("    match st {\n");
    out.push_str("        Step::Add(v) => State { a: (s.a & 0xffff_ffff) + (v & 0xffff_ffff), b: s.b ^ v, c: s.c + 1 },\n");
    out.push_str("        Step::Xor(v) => State { a: s.a ^ v, b: (s.b & 0xffff_ffff) + (v & 0xffff), c: s.c + 2 },\n");
    out.push_str(
        "        Step::Mix(x, y) => State { a: (s.a ^ x) & 0xffff_ffff, b: ((s.b & 0xffff_ffff) + (y & 0xffff)) ^ x, c: s.c + 3 },\n",
    );
    out.push_str("    }\n}\n\n");
    for idx in 0..helper_count {
        let m = rng.between(3, 61);
        let k = rng.between(11, 251);
        let rounds = rng.between(2, 6);
        let _ = writeln!(out, "fn worker_{idx}(x: u64, y: u64) -> u64 {{");
        let _ = writeln!(out, "    let mut acc = (x & 0xffff_ffff) ^ {k};");
        let _ = writeln!(out, "    let mut i = 0u64;");
        let _ = writeln!(out, "    while i < {rounds} {{");
        if idx > 0 && rng.chance(600) {
            let prev = idx - 1;
            let _ = writeln!(out, "        let prev_val = worker_{prev}(acc & 0xffff, y ^ i);");
            let _ = writeln!(out, "        acc = ((acc & 0xffff_ffff) + (prev_val & 0xffff) * {m}) ^ (i << 2);");
        } else {
            let _ = writeln!(
                out,
                "        acc = ((acc & 0xffff_ffff) + ((y & 0xffff) + i) * {m}) ^ ((i + 1) << 3);"
            );
        }
        let _ = writeln!(out, "        i += 1;");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "    acc");
        let _ = writeln!(out, "}}\n");
    }
    let s0 = rng.between(1, 500);
    let s1 = rng.between(1, 500);
    out.push_str("fn run() {\n");
    let _ = writeln!(out, "    let mut st = State {{ a: {s0}, b: {s1}, c: 0 }};");
    for idx in 0..helper_count {
        let v = rng.between(7, 999);
        let _ = writeln!(out, "    let r{idx} = worker_{idx}(st.a, st.b ^ {v});");
        let _ = writeln!(out, "    out(r{idx});");
        match idx % 3 {
            0 => {
                let _ = writeln!(out, "    st = apply_step(st, Step::Add(r{idx}));");
            }
            1 => {
                let _ = writeln!(out, "    st = apply_step(st, Step::Xor(r{idx}));");
            }
            _ => {
                let _ = writeln!(out, "    st = apply_step(st, Step::Mix(r{idx}, {v}));");
            }
        }
    }
    out.push_str("    out(st.a ^ st.b ^ st.c);\n");
    out.push_str("}\n\nfn main() {\n    run();\n}\n");
    out
}

fn check_cold_front_multi_fn(seed: u64, settings: &Settings, dir: &std::path::Path, stats: &mut Stats) -> Result<(), Violation> {
    let source = generate_cold_front_multi_fn_program(seed);
    std::fs::create_dir_all(dir).map_err(|error| violation("ColdMultiHarness", seed, error.to_string(), &source))?;
    let src_path = dir.join("cold_multi.rs");
    let bin_path = dir.join("cold_multi");
    std::fs::write(&src_path, &source).map_err(|error| violation("ColdMultiIo", seed, error.to_string(), &source))?;
    let compile = Command::new(&settings.toolchain.rustc)
        .args(["--edition", "2024", "-C", "overflow-checks=on", "-C", "debug-assertions=on", "-o"])
        .arg(&bin_path)
        .arg(&src_path)
        .output()
        .map_err(|error| violation("ColdMultiRustc", seed, error.to_string(), &source))?;
    if !compile.status.success() {
        return Err(violation(
            "ColdMultiGeneratorBug",
            seed,
            String::from_utf8_lossy(&compile.stderr).into_owned(),
            &source,
        ));
    }
    let reference = Command::new(&bin_path)
        .output()
        .map_err(|error| violation("ColdMultiRun", seed, error.to_string(), &source))?;
    stats.runs += 1;
    let theirs_stdout = String::from_utf8_lossy(&reference.stdout).into_owned();
    let theirs_stderr = String::from_utf8_lossy(&reference.stderr).into_owned();
    let theirs_code = reference.status.code().unwrap_or(-1);
    let theirs_panic = theirs_stderr.lines().position(|line| line.contains("panicked at ")).map(|index| {
        let lines: Vec<&str> = theirs_stderr.lines().collect();
        let at = lines[index].split("panicked at ").nth(1).unwrap_or("");
        format!("{at}\n{}", lines.get(index + 1).unwrap_or(&""))
    });

    let parsed = parse_file("cold_multi.rs", source.clone()).map_err(|error| violation("ColdMultiParse", seed, error, &source))?;
    let mut load = |_: &str, _: &str, _: &str| None;
    let config = ColdConfig {
        crate_name: "cold_dst".to_string(),
        overflow_checks: true,
        ..ColdConfig::default()
    };
    let cold = build_crate_with_deps(parsed, &mut load, Vec::new(), config)
        .map_err(|error| violation("ColdMultiBuild", seed, format!("{error:?}"), &source))?;
    for (name, error) in &cold.refused {
        if !name.ends_with("::out") && name != "out" && !name.ends_with("::main") && name != "main" {
            return Err(violation("ColdMultiRefused", seed, format!("{name}: {error:?}"), &source));
        }
    }
    if let Err(errors) = nanorust_ir::verify_module(&cold.module) {
        return Err(violation("ColdMultiVerify", seed, format!("{errors:?}"), &source));
    }
    let run_symbol = cold
        .module
        .funcs
        .iter()
        .find(|f| f.body.is_some() && (f.name == "crate::run" || f.name.ends_with("::run") || f.name.ends_with("__run")))
        .map(|f| f.name.clone())
        .ok_or_else(|| violation("ColdMultiMissingRun", seed, "cold module missing run symbol".to_string(), &source))?;

    let host = SimHost {
        stdout: Vec::new(),
        panic: None,
    };
    let mut interp = Interp::new(&cold.module, host, FUEL_INSTRUCTIONS)
        .map_err(|trap| violation("ColdMultiInterp", seed, format!("{trap:?}"), &source))?;
    let ours_code = match interp.call_by_name(&run_symbol, &[]) {
        Ok(_) => 0,
        Err(Trap::Exit { code }) => code,
        Err(trap) => return Err(violation("ColdMultiTrap", seed, format!("{trap:?}"), &source)),
    };
    let ours_stdout = String::from_utf8_lossy(&interp.host.stdout).into_owned();
    let ours_panic = interp.host.panic.clone();
    if ours_stdout != theirs_stdout || ours_code != theirs_code || ours_panic != theirs_panic {
        return Err(violation(
            "ColdMultiMismatch",
            seed,
            format!(
                "rustc exit={theirs_code} panic={theirs_panic:?} stdout={theirs_stdout:?}\ncold-front exit={ours_code} panic={ours_panic:?} stdout={ours_stdout:?}"
            ),
            &source,
        ));
    }
    verify_parallel_object_determinism(seed, &cold.module, &source)?;
    stats.programs += 1;
    Ok(())
}
