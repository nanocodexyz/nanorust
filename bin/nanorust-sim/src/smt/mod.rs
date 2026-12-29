mod algebra;
mod bce;
mod div;
mod solver;

use crate::machine::{Tools, with_input};
use crate::{Stats, Violation};
use nanorust_ir::{BinaryOp, Body, CastOp, FuncId, InstData, IntCC, Module, OverflowOp, UnaryOp, Value, ValueDef};
use nanorust_sim_core::Check;
use std::fmt::Write;
use std::path::Path;

pub const BITWUZLA_NAME: &str = "bitwuzla";
pub const QUERY_TIMEOUT_MILLISECONDS: u64 = 60_000;

pub enum Verdict {
    Unsat,
    Sat(Vec<(String, u128)>),
    Unknown(String),
}

pub struct Terms {
    pub defs: String,
    pub names: Vec<Option<String>>,
    pub returns: Vec<String>,
    pub trap: String,
}

pub fn check(seed: u64, tools: &Tools, stats: &mut Stats) -> Result<(), Violation> {
    let bitwuzla = tools.bitwuzla.as_deref();
    div::check(seed, bitwuzla, stats)?;
    algebra::check(seed, bitwuzla, stats)?;
    bce::check(seed, bitwuzla, stats)
}

pub fn violation(kind: &str, seed: u64, detail: String, reproducer: Option<String>) -> Violation {
    Violation {
        check: Check::Smt,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer,
    }
}

pub fn solve(bitwuzla: Option<&Path>, body: &str, vars: &[&str]) -> Result<Verdict, String> {
    let Some(bitwuzla) = bitwuzla else {
        return solver::solve_in_process(body, vars);
    };
    let mut query = String::from("(set-logic QF_BV)\n(set-option :produce-models true)\n");
    query.push_str(body);
    query.push_str("(check-sat)\n");
    if !vars.is_empty() {
        let _ = writeln!(query, "(get-value ({}))", vars.join(" "));
    }
    let limit = QUERY_TIMEOUT_MILLISECONDS.to_string();
    let (stdout, stderr, _) = with_input(bitwuzla, &["-t", &limit], &query)?;
    let mut lines = stdout.lines();
    Ok(match lines.next() {
        Some("unsat") => Verdict::Unsat,
        Some("sat") => Verdict::Sat(model(&lines.collect::<Vec<_>>().join(" "))),
        other => Verdict::Unknown(
            format!("{} {}", other.unwrap_or(""), stderr.lines().next().unwrap_or(""))
                .trim()
                .to_string(),
        ),
    })
}

fn model(text: &str) -> Vec<(String, u128)> {
    let mut out = Vec::new();
    let tokens: Vec<&str> = text
        .split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .filter(|token| !token.is_empty())
        .collect();
    for pair in tokens.chunks(2) {
        let [name, value] = pair else { continue };
        let parsed = if let Some(digits) = value.strip_prefix("#b") {
            u128::from_str_radix(digits, 2).ok()
        } else if let Some(digits) = value.strip_prefix("#x") {
            u128::from_str_radix(digits, 16).ok()
        } else {
            None
        };
        if let Some(parsed) = parsed {
            out.push((name.to_string(), parsed));
        }
    }
    out
}

pub fn bv(value: u128, bits: u32) -> String {
    assert!(bits >= 128 || value >> bits == 0);
    format!("(_ bv{value} {bits})")
}

pub fn sort(bits: u32) -> String {
    format!("(_ BitVec {bits})")
}

pub fn declare(vars: &[(&str, u32)]) -> String {
    vars.iter()
        .map(|(name, bits)| format!("(declare-const {name} {})\n", sort(*bits)))
        .collect()
}

pub fn zext(term: &str, from: u32, to: u32) -> String {
    assert!(from <= to);
    if from == to {
        term.to_string()
    } else {
        format!("((_ zero_extend {}) {term})", to - from)
    }
}

pub fn sext(term: &str, from: u32, to: u32) -> String {
    assert!(from <= to);
    if from == to {
        term.to_string()
    } else {
        format!("((_ sign_extend {}) {term})", to - from)
    }
}

pub fn low(term: &str, bits: u32) -> String {
    format!("((_ extract {} 0) {term})", bits - 1)
}

pub fn mulhi(signed: bool, lhs: &str, rhs: &str, bits: u32) -> String {
    let wide = mul_wide(signed, lhs, rhs, bits);
    format!("((_ extract {} {bits}) {wide})", 2 * bits - 1)
}

pub fn mul_wide(signed: bool, lhs: &str, rhs: &str, bits: u32) -> String {
    let extend = if signed { sext } else { zext };
    format!("(bvmul {} {})", extend(lhs, bits, 2 * bits), extend(rhs, bits, 2 * bits))
}

fn resize(term: &str, from: u32, to: u32) -> String {
    if from > to { low(term, to) } else { zext(term, from, to) }
}

fn flag(condition: &str) -> String {
    format!("(ite {condition} (_ bv1 8) (_ bv0 8))")
}

fn count_zeros(arg: &str, bits: u32, leading: bool) -> String {
    let mut term = bv(u128::from(bits), bits);
    for step in 0..bits {
        let (bit, count) = if leading {
            (step, bits - 1 - step)
        } else {
            (bits - 1 - step, bits - 1 - step)
        };
        term = format!(
            "(ite (= ((_ extract {bit} {bit}) {arg}) #b1) {} {term})",
            bv(u128::from(count), bits)
        );
    }
    term
}

pub(crate) fn unary_term(op: UnaryOp, arg: &str, bits: u32) -> Option<String> {
    unary(op, arg, bits)
}

pub(crate) fn binary_term(op: BinaryOp, lhs: &str, rhs: &str, bits: u32, amount_bits: u32, traps: &mut Vec<String>) -> Option<String> {
    binary(op, lhs, rhs, bits, amount_bits, traps)
}

pub(crate) fn overflow_term(op: OverflowOp, lhs: &str, rhs: &str, bits: u32) -> (String, String) {
    overflow(op, lhs, rhs, bits)
}

pub(crate) fn icmp_term(cond: IntCC, lhs: &str, rhs: &str) -> String {
    icmp(cond, lhs, rhs)
}

fn unary(op: UnaryOp, arg: &str, bits: u32) -> Option<String> {
    Some(match op {
        UnaryOp::Ineg => format!("(bvneg {arg})"),
        UnaryOp::Bnot => format!("(bvnot {arg})"),
        UnaryOp::Clz => count_zeros(arg, bits, true),
        UnaryOp::Ctz => count_zeros(arg, bits, false),
        UnaryOp::Popcnt => {
            let ones: Vec<String> = (0..bits)
                .map(|bit| zext(&format!("((_ extract {bit} {bit}) {arg})"), 1, bits))
                .collect();
            format!("(bvadd {})", ones.join(" "))
        }
        UnaryOp::Bswap => {
            let bytes: Vec<String> = (0..bits / 8)
                .map(|byte| format!("((_ extract {} {}) {arg})", byte * 8 + 7, byte * 8))
                .collect();
            if bytes.len() == 1 {
                bytes[0].clone()
            } else {
                format!("(concat {})", bytes.join(" "))
            }
        }
        UnaryOp::Bitrev => {
            let single: Vec<String> = (0..bits).map(|bit| format!("((_ extract {bit} {bit}) {arg})")).collect();
            format!("(concat {})", single.join(" "))
        }
        _ => return None,
    })
}

fn binary(op: BinaryOp, lhs: &str, rhs: &str, bits: u32, amount_bits: u32, traps: &mut Vec<String>) -> Option<String> {
    let simple = |name: &str| format!("({name} {lhs} {rhs})");
    let zero = bv(0, bits);
    Some(match op {
        BinaryOp::Iadd => simple("bvadd"),
        BinaryOp::Isub => simple("bvsub"),
        BinaryOp::Imul => simple("bvmul"),
        BinaryOp::Umulhi => mulhi(false, lhs, rhs, bits),
        BinaryOp::Smulhi => mulhi(true, lhs, rhs, bits),
        BinaryOp::Udiv | BinaryOp::Urem => {
            traps.push(format!("(= {rhs} {zero})"));
            simple(if op == BinaryOp::Udiv { "bvudiv" } else { "bvurem" })
        }
        BinaryOp::Sdiv | BinaryOp::Srem => {
            let min = bv(1u128 << (bits - 1), bits);
            traps.push(format!("(= {rhs} {zero})"));
            traps.push(format!("(and (= {lhs} {min}) (= {rhs} (bvnot {zero})))"));
            simple(if op == BinaryOp::Sdiv { "bvsdiv" } else { "bvsrem" })
        }
        BinaryOp::Band => simple("bvand"),
        BinaryOp::Bor => simple("bvor"),
        BinaryOp::Bxor => simple("bvxor"),
        BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr => {
            let amount = format!("(bvand {} {})", resize(rhs, amount_bits, bits), bv(u128::from(bits - 1), bits));
            let back = format!("(bvsub {} {amount})", bv(u128::from(bits), bits));
            match op {
                BinaryOp::Ishl => format!("(bvshl {lhs} {amount})"),
                BinaryOp::Ushr => format!("(bvlshr {lhs} {amount})"),
                BinaryOp::Sshr => format!("(bvashr {lhs} {amount})"),
                BinaryOp::Rotl => format!("(bvor (bvshl {lhs} {amount}) (bvlshr {lhs} {back}))"),
                _ => format!("(bvor (bvlshr {lhs} {amount}) (bvshl {lhs} {back}))"),
            }
        }
        _ => return None,
    })
}

fn overflow(op: OverflowOp, lhs: &str, rhs: &str, bits: u32) -> (String, String) {
    let wider = |extend: fn(&str, u32, u32) -> String, name: &str| {
        format!("({name} {} {})", extend(lhs, bits, bits + 1), extend(rhs, bits, bits + 1))
    };
    let top_differ = |sum: String| {
        format!(
            "(distinct ((_ extract {bits} {bits}) {sum}) ((_ extract {} {}) {sum}))",
            bits - 1,
            bits - 1
        )
    };
    match op {
        OverflowOp::Uadd => (
            format!("(bvadd {lhs} {rhs})"),
            format!("(= ((_ extract {bits} {bits}) {}) #b1)", wider(zext, "bvadd")),
        ),
        OverflowOp::Usub => (format!("(bvsub {lhs} {rhs})"), format!("(bvult {lhs} {rhs})")),
        OverflowOp::Sadd => (format!("(bvadd {lhs} {rhs})"), top_differ(wider(sext, "bvadd"))),
        OverflowOp::Ssub => (format!("(bvsub {lhs} {rhs})"), top_differ(wider(sext, "bvsub"))),
        OverflowOp::Umul => (
            format!("(bvmul {lhs} {rhs})"),
            format!("(distinct {} {})", mulhi(false, lhs, rhs, bits), bv(0, bits)),
        ),
        OverflowOp::Smul => {
            let wide = mul_wide(true, lhs, rhs, bits);
            (
                format!("(bvmul {lhs} {rhs})"),
                format!("(distinct {wide} {})", sext(&low(&wide, bits), bits, 2 * bits)),
            )
        }
    }
}

fn icmp(cond: IntCC, lhs: &str, rhs: &str) -> String {
    let name = match cond {
        IntCC::Eq => "=",
        IntCC::Ne => "distinct",
        IntCC::Slt => "bvslt",
        IntCC::Sle => "bvsle",
        IntCC::Sgt => "bvsgt",
        IntCC::Sge => "bvsge",
        IntCC::Ult => "bvult",
        IntCC::Ule => "bvule",
        IntCC::Ugt => "bvugt",
        IntCC::Uge => "bvuge",
    };
    format!("({name} {lhs} {rhs})")
}

pub fn body_of(module: &Module) -> &Body {
    module.funcs[FuncId(0)].body.as_ref().expect("function body")
}

pub fn iconst_of(body: &Body, value: Value) -> Option<u128> {
    match body.values[body.resolve(value)].def {
        ValueDef::Result(inst, 0) => match body.insts[inst] {
            InstData::Iconst { imm, .. } => Some(imm),
            _ => None,
        },
        _ => None,
    }
}

pub fn terms(body: &Body, prefix: &str, params: &[&str], cuts: &[(Value, &str)]) -> Result<Terms, String> {
    if body.layout.len() != 1 {
        return Err("control flow".to_string());
    }
    let entry = body.entry();
    let mut names: Vec<Option<String>> = vec![None; body.values.len()];
    assert!(body.block_params(entry).len() == params.len());
    for (param, name) in body.block_params(entry).iter().zip(params) {
        if !body.value_type(*param).is_int() {
            return Err(format!("{} parameter", body.value_type(*param)));
        }
        names[param.index()] = Some((*name).to_string());
    }
    let mut defs = String::new();
    let mut traps: Vec<String> = Vec::new();
    let mut returns: Option<Vec<String>> = None;
    for inst in &body.blocks[entry].insts {
        let data = body.insts[*inst];
        let results = body.inst_results(*inst);
        let name = |value: Value| {
            names[body.resolve(value).index()]
                .clone()
                .ok_or_else(|| "use before definition".to_string())
        };
        let bits_of = |value: Value| body.value_type(value).bits();
        let mut defined: Vec<String> = Vec::new();
        match data {
            InstData::Iconst { ty, imm } if ty.is_int() => defined.push(bv(imm & ty.mask(), ty.bits())),
            InstData::Unary { op, arg } => {
                defined.push(unary(op, &name(arg)?, bits_of(arg)).ok_or_else(|| op.name().to_string())?);
            }
            InstData::Binary { op, args } => {
                let term = binary(op, &name(args[0])?, &name(args[1])?, bits_of(args[0]), bits_of(args[1]), &mut traps);
                defined.push(term.ok_or_else(|| op.name().to_string())?);
            }
            InstData::Overflow { op, args } => {
                let (value, overflowed) = overflow(op, &name(args[0])?, &name(args[1])?, bits_of(args[0]));
                defined.push(value);
                defined.push(flag(&overflowed));
            }
            InstData::Icmp { cond, args } => defined.push(flag(&icmp(cond, &name(args[0])?, &name(args[1])?))),
            InstData::Select { args } => {
                let zero = bv(0, bits_of(args[0]));
                defined.push(format!(
                    "(ite (distinct {} {zero}) {} {})",
                    name(args[0])?,
                    name(args[1])?,
                    name(args[2])?
                ));
            }
            InstData::Cast { op, to, arg } if to.is_int() && body.value_type(arg).is_int() => {
                let (from, to) = (bits_of(arg), to.bits());
                let arg = name(arg)?;
                defined.push(match op {
                    CastOp::Zext => zext(&arg, from, to),
                    CastOp::Sext => sext(&arg, from, to),
                    CastOp::Trunc => low(&arg, to),
                    CastOp::Bitcast if from == to => arg,
                    _ => return Err(op.name().to_string()),
                });
            }
            InstData::Return { args } => {
                returns = Some(body.list(args).iter().map(|value| name(*value)).collect::<Result<_, _>>()?);
            }
            other => {
                return Err(format!("{other:?}")
                    .split([' ', '{', '('])
                    .next()
                    .unwrap_or("instruction")
                    .to_string());
            }
        }
        assert!(defined.len() == results.len());
        for (result, term) in results.iter().zip(defined) {
            let term = cuts
                .iter()
                .find(|(value, _)| value == result)
                .map_or(term, |(_, cut)| (*cut).to_string());
            let ty = body.value_type(*result);
            if !ty.is_int() {
                return Err(format!("{ty} value"));
            }
            let symbol = format!("{prefix}{}", result.index());
            let _ = writeln!(defs, "(define-fun {symbol} () {} {term})", sort(ty.bits()));
            names[result.index()] = Some(symbol);
        }
    }
    let trap = match traps.len() {
        0 => "false".to_string(),
        1 => traps.remove(0),
        _ => format!("(or {})", traps.join(" ")),
    };
    Ok(Terms {
        defs,
        names,
        returns: returns.ok_or_else(|| "no return".to_string())?,
        trap,
    })
}

pub fn refinement(before: &Terms, after: &Terms) -> String {
    assert!(before.returns.len() == after.returns.len());
    let mut differ: Vec<String> = vec![after.trap.clone()];
    for (old, new) in before.returns.iter().zip(&after.returns) {
        differ.push(format!("(distinct {old} {new})"));
    }
    format!(
        "{}{}(assert (not {}))\n(assert (or {}))\n",
        before.defs,
        after.defs,
        before.trap,
        differ.join(" ")
    )
}
