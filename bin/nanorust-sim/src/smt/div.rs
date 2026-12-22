use super::{Terms, Verdict, body_of, bv, declare, iconst_of, low, mul_wide, refinement, sext, solve, terms, violation, zext};
use crate::ir::check::interpret;
use crate::{Stats, Violation};
use nanorust_ir::{BinaryOp, Body, InstData, Module, Type, Value, parse_module, print_module, verify_module};
use nanorust_opt::Pass;
use nanorust_sim_core::{Canary, Prng, armed};
use std::path::Path;

pub const EDGES_PER_SEED: usize = 2;
pub const RANDOM_PER_SEED: usize = 1;

const OPS: [BinaryOp; 4] = [BinaryOp::Udiv, BinaryOp::Urem, BinaryOp::Sdiv, BinaryOp::Srem];

#[derive(Clone, Copy)]
struct Case {
    ty: Type,
    op: BinaryOp,
    divisor: u128,
}

impl Case {
    fn label(self) -> String {
        format!("{}.{} by {:#x}", self.op, self.ty, self.divisor)
    }

    fn module(self) -> Module {
        let ty = self.ty;
        let text = format!(
            "func f0 \"f\" export default c ({ty}) -> ({ty}) {{\nblock0(v0: {ty}):\n    v1 = iconst.{ty} {}\n    v2 = {}.{ty} v0, v1\n    return v2\n}}\n",
            ty.sign_extend(self.divisor),
            self.op
        );
        parse_module(&text).expect("division module parses")
    }
}

struct Proof<'a> {
    seed: u64,
    bitwuzla: Option<&'a Path>,
    case: Case,
    before: &'a Module,
    after: &'a Module,
    queries: u64,
}

struct Ring {
    width: u32,
    divisor: String,
    scale: String,
    excess: String,
    shift: String,
    power: String,
}

fn edges(bits: u32) -> Vec<u128> {
    let mask = (1u128 << bits) - 1;
    let mut out: Vec<u128> = vec![
        1,
        2,
        3,
        5,
        6,
        7,
        9,
        10,
        11,
        12,
        13,
        25,
        100,
        641,
        1000,
        10_000,
        1_000_000,
        1_000_000_007,
    ];
    for shift in 2..bits {
        let power = 1u128 << shift;
        out.extend([power - 1, power, power + 1, 3 * power, 5 * power, 7 * power]);
    }
    out.extend([
        mask,
        mask - 1,
        mask - 2,
        mask / 3,
        mask / 5,
        mask / 7,
        mask / 2,
        mask / 2 - 1,
        mask / 2 - 2,
    ]);
    out.retain(|divisor| *divisor >= 1 && *divisor <= mask);
    out.sort_unstable();
    out.dedup();
    out
}

fn divisors(seed: u64, bits: u32) -> Vec<u128> {
    let all = edges(bits);
    let mut out = Vec::new();
    for slot in 0..EDGES_PER_SEED {
        let index = (usize::try_from(seed % (1 << 32)).expect("seed fits usize") * EDGES_PER_SEED + slot) % all.len();
        out.push(all[index]);
    }
    let mut prng = Prng::new(seed ^ 0x736d_745f_6469_7600 ^ u64::from(bits));
    for _ in 0..RANDOM_PER_SEED {
        let width = prng.between(2, u64::from(bits));
        let value = u128::from(prng.next_u64()) & ((1u128 << width) - 1);
        out.push(value | (1u128 << (width - 1)) | u128::from(prng.chance(700)));
    }
    out
}

fn plant_div_canary(after: &mut Module, op: BinaryOp) {
    let body = after.funcs.raw[0].body.as_mut().expect("body");
    if armed(Canary::SmtDivShiftOffByOne) && matches!(op, BinaryOp::Udiv | BinaryOp::Sdiv) {
        let entry = body.entry();
        for &inst in &body.blocks[entry].insts {
            if let InstData::Binary {
                op: BinaryOp::Ushr | BinaryOp::Sshr,
                args,
            } = body.insts[inst]
                && let Some(sh) = iconst_of(body, args[1])
                && sh > 0
            {
                let mut target_inst = None;
                for &i2 in &body.blocks[entry].insts {
                    if body.inst_results(i2).contains(&body.resolve(args[1])) {
                        target_inst = Some(i2);
                        break;
                    }
                }
                if let Some(ti) = target_inst
                    && let InstData::Iconst { ty, imm } = body.insts[ti]
                {
                    body.insts[ti] = InstData::Iconst {
                        ty,
                        imm: imm.wrapping_add(1),
                    };
                    return;
                }
            }
        }
    }
    if armed(Canary::SmtDivRemSignFlip) && matches!(op, BinaryOp::Urem | BinaryOp::Srem) {
        let entry = body.entry();
        for &inst in &body.blocks[entry].insts {
            if let InstData::Binary { op: BinaryOp::Isub, args } = body.insts[inst] {
                body.insts[inst] = InstData::Binary { op: BinaryOp::Iadd, args };
                return;
            }
        }
    }
}

pub fn check(seed: u64, bitwuzla: Option<&Path>, stats: &mut Stats) -> Result<(), Violation> {
    for ty in [Type::I32, Type::I64] {
        for divisor in divisors(seed, ty.bits()) {
            for op in OPS {
                let case = Case { ty, op, divisor };
                let before = case.module();
                let mut after = before.clone();
                nanorust_opt::run_pass(&mut after, Pass::Fold);
                plant_div_canary(&mut after, op);
                let mut proof = Proof {
                    seed,
                    bitwuzla,
                    case,
                    before: &before,
                    after: &after,
                    queries: 0,
                };
                if let Err(error) = verify_module(&after) {
                    return Err(proof.fail("SmtVerify", format!("folded module fails verification: {error}")));
                }
                if body_of(&before) == body_of(&after) {
                    continue;
                }
                proof.prove()?;
                stats.smt_proofs += 1;
                stats.smt_queries += proof.queries;
            }
        }
    }
    Ok(())
}

fn multiply_high(body: &Body) -> Option<(BinaryOp, Value, u128)> {
    let entry = body.entry();
    let mut found = None;
    for inst in &body.blocks[entry].insts {
        if let InstData::Binary { op, args } = body.insts[*inst]
            && matches!(op, BinaryOp::Umulhi | BinaryOp::Smulhi)
        {
            if found.is_some() || body.resolve(args[0]) != body.block_params(entry)[0] {
                return None;
            }
            found = Some((op, body.inst_results(*inst)[0], iconst_of(body, args[1])?));
        }
    }
    found
}

fn differ(lhs: &str, rhs: &str) -> String {
    format!("(assert (distinct {lhs} {rhs}))\n")
}

impl Ring {
    fn new(width: u32, divisor: u128, scale: u128, excess: u128, shift: u32) -> Ring {
        let amount = bv(u128::from(shift), width);
        Ring {
            width,
            divisor: bv(divisor, width),
            scale: bv(scale, width),
            excess: bv(excess, width),
            power: format!("(bvshl {} {amount})", bv(1, width)),
            shift: amount,
        }
    }

    fn rest(&self, q: &str, r: &str) -> String {
        format!("(bvadd (bvmul {q} {}) (bvmul {r} {}))", self.excess, self.scale)
    }

    fn lemmas(&self) -> [(&'static str, String); 3] {
        let (w, d, m, e, k) = (self.width, &self.divisor, &self.scale, &self.excess, &self.shift);
        [
            (
                "distribute",
                declare(&[("x", w), ("y", w)])
                    + &differ(&format!("(bvmul (bvadd x y) {m})"), &format!("(bvadd (bvmul x {m}) (bvmul y {m}))")),
            ),
            (
                "associate",
                declare(&[("x", w)]) + &differ(&format!("(bvmul (bvmul x {d}) {m})"), &format!("(bvmul x (bvmul {d} {m}))")),
            ),
            (
                "split-product",
                declare(&[("x", w), ("y", w)])
                    + &differ(
                        &format!("(bvadd (bvmul x (bvmul {d} {m})) y)"),
                        &format!("(bvadd (bvshl x {k}) (bvadd (bvmul x {e}) y))"),
                    ),
            ),
        ]
    }
}

impl Proof<'_> {
    fn fail(&self, kind: &str, detail: String) -> Violation {
        violation(
            kind,
            self.seed,
            format!("{}: {detail}\n{}", self.case.label(), print_module(self.after)),
            Some(print_module(self.before)),
        )
    }

    fn translate(&self, module: &Module, prefix: &str, cuts: &[(Value, &str)]) -> Result<Terms, Violation> {
        terms(body_of(module), prefix, &["a"], cuts)
            .map_err(|construct| self.fail("SmtUnsupported", format!("no bit-vector term for {construct}")))
    }

    fn dividend(&self, model: &[(String, u128)], negative: bool) -> Option<u128> {
        let value = |name: &str| model.iter().find(|(var, _)| var == name).map(|(_, value)| *value);
        let mask = self.case.ty.mask();
        if let Some(a) = value("a") {
            return Some(a);
        }
        let magnitude = value("q")?.wrapping_mul(self.case.divisor).wrapping_add(value("r")?);
        Some(if negative { magnitude.wrapping_neg() } else { magnitude } & mask)
    }

    fn lemma(&mut self, name: &str, query: &str, vars: &[&str], negative: bool) -> Result<(), Violation> {
        self.queries += 1;
        match solve(self.bitwuzla, query, vars).map_err(|error| self.fail("Harness", error))? {
            Verdict::Unsat => Ok(()),
            Verdict::Unknown(reason) => Err(self.fail("SmtUnknown", format!("lemma {name}: bitwuzla answers {reason:?}"))),
            Verdict::Sat(model) => {
                let shown: Vec<String> = model.iter().map(|(var, value)| format!("{var}={value:#x}")).collect();
                let (mask, d) = (self.case.ty.mask(), self.case.divisor);
                let half = mask / 2 + 1;
                let probes = [
                    0,
                    1,
                    d - 1,
                    d,
                    d + 1,
                    2 * d - 1,
                    half - 1,
                    half,
                    half + 1,
                    mask - 1,
                    mask,
                    mask - d + 1,
                    half + d,
                ];
                for a in self.dividend(&model, negative).into_iter().chain(probes) {
                    let call = [("f".to_string(), vec![a & mask])];
                    let want = interpret(self.before, &call).remove(0).result;
                    let got = interpret(self.after, &call).remove(0).result;
                    if want != got {
                        return Err(self.fail(
                            "SmtCounterexample",
                            format!(
                                "lemma {name} refuted with {}: f({:#x}) is {want:x?}, folded {got:x?}",
                                shown.join(" "),
                                a & mask
                            ),
                        ));
                    }
                }
                Err(self.fail("SmtLemma", format!("lemma {name} refuted with {}", shown.join(" "))))
            }
        }
    }

    fn prove(&mut self) -> Result<(), Violation> {
        let bits = self.case.ty.bits();
        match (self.case.op, multiply_high(body_of(self.after))) {
            (BinaryOp::Udiv, Some((BinaryOp::Umulhi, product, multiplier))) => self.unsigned_quotient(product, multiplier),
            (BinaryOp::Sdiv, Some((BinaryOp::Smulhi, product, multiplier))) => self.signed_quotient(product, multiplier),
            (BinaryOp::Urem, Some((BinaryOp::Umulhi, _, _))) => self.remainder(BinaryOp::Udiv),
            (BinaryOp::Srem, Some((BinaryOp::Smulhi, _, _))) => self.remainder(BinaryOp::Sdiv),
            _ => {
                let before = self.translate(self.before, "s", &[])?;
                let after = self.translate(self.after, "t", &[])?;
                let query = declare(&[("a", bits)]) + &refinement(&before, &after);
                self.lemma("direct", &query, &["a"], false)
            }
        }
    }

    fn remainder(&mut self, quotient_op: BinaryOp) -> Result<(), Violation> {
        let bits = self.case.ty.bits();
        let divisor = bv(self.case.divisor, bits);
        let quotient_case = Case {
            op: quotient_op,
            ..self.case
        };
        let mut quotient_module = quotient_case.module();
        nanorust_opt::run_pass(&mut quotient_module, Pass::Fold);
        let quotient = self.translate(&quotient_module, "q", &[])?;
        let after = self.translate(self.after, "t", &[])?;
        let shape = declare(&[("a", bits)])
            + &quotient.defs
            + &after.defs
            + &differ(&after.returns[0], &format!("(bvsub a (bvmul {} {divisor}))", quotient.returns[0]));
        self.lemma("remainder-shape", &shape, &["a"], false)?;
        let parts = declare(&[("q", bits), ("r", bits)]);
        let whole = format!("(bvadd (bvmul q {divisor}) r)");
        self.lemma(
            "remainder-cancel",
            &(parts.clone() + &differ(&format!("(bvsub {whole} (bvmul q {divisor}))"), "r")),
            &[],
            false,
        )?;
        if quotient_op == BinaryOp::Sdiv {
            let negated = format!("(bvadd (bvmul (bvneg q) {divisor}) (bvneg r))");
            self.lemma(
                "remainder-negate",
                &(parts + &differ(&format!("(bvneg {whole})"), &negated)),
                &[],
                false,
            )?;
        }
        Ok(())
    }

    fn ring(&mut self, ring: &Ring) -> Result<(), Violation> {
        for (name, query) in ring.lemmas() {
            self.lemma(name, &query, &[], false)?;
        }
        Ok(())
    }

    fn unsigned_quotient(&mut self, product: Value, multiplier: u128) -> Result<(), Violation> {
        let bits = self.case.ty.bits();
        let divisor = self.case.divisor;
        let wide = 3 * bits;
        let high = format!("((_ extract {} {bits}) p)", 2 * bits - 1);
        let cut = self.translate(self.after, "t", &[(product, &high)])?;
        let cut_high = cut.names[product.index()].clone().expect("product is defined");
        let mut shape = None;
        for add in [false, true] {
            let (scaled, carry) = (divisor * multiplier).overflowing_add(if add { divisor << bits } else { 0 });
            let shift = if carry { 128 } else { 127 - scaled.leading_zeros() };
            let in_range = if add {
                shift > bits && shift <= 2 * bits
            } else {
                shift >= bits && shift < 2 * bits
            };
            if !in_range {
                continue;
            }
            let full = if add {
                format!(
                    "(bvadd {} (bvshl {} {}))",
                    zext("p", 2 * bits, wide),
                    zext("a", bits, wide),
                    bv(u128::from(bits), wide)
                )
            } else {
                zext("p", 2 * bits, wide)
            };
            let bound = if add {
                format!("(assert (bvule {cut_high} a))\n")
            } else {
                String::new()
            };
            let query = declare(&[("a", bits), ("p", 2 * bits)])
                + &cut.defs
                + &bound
                + &differ(
                    &cut.returns[0],
                    &low(&format!("(bvlshr {full} {})", bv(u128::from(shift), wide)), bits),
                );
            self.queries += 1;
            if let Verdict::Unsat = solve(self.bitwuzla, &query, &[]).map_err(|error| self.fail("Harness", error))? {
                let excess = if shift == 128 { scaled } else { scaled - (1u128 << shift) };
                shape = Some((add, shift, excess));
                break;
            }
        }
        let Some((add, shift, excess)) = shape else {
            return Err(self.fail(
                "SmtLemma",
                format!("the folded body is not a multiply by {multiplier:#x} and a shift"),
            ));
        };
        let ring = Ring::new(wide, divisor, multiplier + if add { 1u128 << bits } else { 0 }, excess, shift);
        let real = mul_wide(false, "a", &bv(multiplier, bits), bits);
        let wide_a = zext("a", bits, wide);
        if add {
            let exact = self.translate(self.after, "t", &[])?;
            let exact_high = exact.names[product.index()].clone().expect("product is defined");
            self.lemma(
                "high-below-dividend",
                &(declare(&[("a", bits)]) + &exact.defs + &format!("(assert (not (bvule {exact_high} a)))\n")),
                &["a"],
                false,
            )?;
            self.lemma(
                "add-multiplier",
                &(declare(&[("x", wide)])
                    + &differ(
                        &format!(
                            "(bvadd (bvmul x {}) (bvshl x {}))",
                            bv(multiplier, wide),
                            bv(u128::from(bits), wide)
                        ),
                        &format!("(bvmul x {})", ring.scale),
                    )),
                &[],
                false,
            )?;
        }
        self.lemma(
            "widen-product",
            &(declare(&[("a", bits)]) + &differ(&zext(&real, 2 * bits, wide), &format!("(bvmul {wide_a} {})", bv(multiplier, wide)))),
            &["a"],
            false,
        )?;
        self.ring(&ring)?;
        let limit = bv((1u128 << bits) - 1, wide);
        self.lemma(
            "dividend-range",
            &(declare(&[("a", bits)]) + &format!("(assert (not (bvule {wide_a} {limit})))\n")),
            &["a"],
            false,
        )?;
        let (q, r) = (zext("q", bits, wide), zext("r", bits, wide));
        self.lemma(
            "remainder-bound",
            &(declare(&[("q", bits), ("r", bits)])
                + &format!(
                    "(assert (bvult r {}))\n(assert (bvule (bvadd (bvmul {q} {}) {r}) {limit}))\n(assert (not (bvult {} {})))\n",
                    bv(divisor, bits),
                    ring.divisor,
                    ring.rest(&q, &r),
                    ring.power
                )),
            &["q", "r"],
            false,
        )?;
        let shifted = low(&format!("(bvlshr (bvadd (bvshl {q} {0}) x) {0})", ring.shift), bits);
        self.lemma(
            "shift-out",
            &(declare(&[("q", bits), ("x", wide)]) + &format!("(assert (bvult x {}))\n", ring.power) + &differ("q", &shifted)),
            &["q", "x"],
            false,
        )
    }

    fn signed_quotient(&mut self, product: Value, multiplier: u128) -> Result<(), Violation> {
        let bits = self.case.ty.bits();
        let divisor = self.case.divisor;
        let wide = 2 * bits;
        let add = multiplier >> (bits - 1) != 0;
        let scaled = divisor * multiplier;
        let shift = 127 - scaled.leading_zeros();
        if multiplier == 0 || shift < bits || shift > 2 * bits - 2 {
            return Err(self.fail(
                "SmtLemma",
                format!("the folded body is not a multiply by {multiplier:#x} and a shift"),
            ));
        }
        let ring = Ring::new(wide, divisor, multiplier, scaled - (1u128 << shift), shift);
        let quotient_limit = bv(1u128 << (2 * bits - 1 - shift), bits);
        let high = format!("((_ extract {} {bits}) p)", wide - 1);
        let cut = self.translate(self.after, "t", &[(product, &high)])?;
        let wide_a = sext("a", bits, wide);
        let full = if add {
            format!("(bvadd p (bvshl {wide_a} {}))", bv(u128::from(bits), wide))
        } else {
            "p".to_string()
        };
        let correct = |value: &str| format!("(bvadd {value} (bvlshr {value} {}))", bv(u128::from(bits - 1), bits));
        let arithmetic = |value: &str| low(&format!("(bvashr {value} {})", ring.shift), bits);
        self.lemma(
            "shape",
            &(declare(&[("a", bits), ("p", wide)]) + &cut.defs + &differ(&cut.returns[0], &correct(&arithmetic(&full)))),
            &["a", "p"],
            false,
        )?;
        if add {
            self.lemma(
                "add-multiplier",
                &(declare(&[("x", wide)])
                    + &differ(
                        &format!(
                            "(bvadd (bvmul x {}) (bvshl x {}))",
                            sext(&bv(multiplier, bits), bits, wide),
                            bv(u128::from(bits), wide)
                        ),
                        &format!("(bvmul x {})", ring.scale),
                    )),
                &[],
                false,
            )?;
        }
        self.ring(&ring)?;
        self.lemma(
            "negate-product",
            &(declare(&[("x", wide)])
                + &differ(
                    &format!("(bvmul (bvneg x) {})", ring.scale),
                    &format!("(bvneg (bvmul x {}))", ring.scale),
                )),
            &[],
            false,
        )?;
        let half = 1u128 << (bits - 1);
        let magnitude = zext("(bvneg a)", bits, wide);
        self.lemma(
            "dividend-range-positive",
            &(declare(&[("a", bits)])
                + &format!(
                    "(assert (bvsle {} a))\n(assert (not (and (= {wide_a} {}) (bvule {} {}))))\n",
                    bv(0, bits),
                    zext("a", bits, wide),
                    zext("a", bits, wide),
                    bv(half - 1, wide)
                )),
            &["a"],
            false,
        )?;
        self.lemma(
            "dividend-range-negative",
            &(declare(&[("a", bits)])
                + &format!(
                    "(assert (bvslt a {}))\n(assert (not (and (= {wide_a} (bvneg {magnitude})) (bvule {} {magnitude}) (bvule {magnitude} {}))))\n",
                    bv(0, bits),
                    bv(1, wide),
                    bv(half, wide)
                )),
            &["a"],
            false,
        )?;
        let (q, r) = (zext("q", bits, wide), zext("r", bits, wide));
        let parts = declare(&[("q", bits), ("r", bits)]) + &format!("(assert (bvult r {}))\n", bv(divisor, bits));
        let whole = format!("(bvadd (bvmul {q} {}) {r})", ring.divisor);
        let rest = ring.rest(&q, &r);
        let small = format!("(assert (not (bvult q {quotient_limit})))\n");
        let positive = parts.clone() + &format!("(assert (bvule {whole} {}))\n", bv(half - 1, wide));
        let negative = parts
            + &format!(
                "(assert (bvule {} {whole}))\n(assert (bvule {whole} {}))\n",
                bv(1, wide),
                bv(half, wide)
            );
        self.lemma(
            "remainder-bound-positive",
            &(positive.clone() + &format!("(assert (not (bvult {rest} {})))\n", ring.power)),
            &["q", "r"],
            false,
        )?;
        self.lemma("quotient-bound-positive", &(positive + &small), &["q", "r"], false)?;
        self.lemma(
            "remainder-bound-negative",
            &(negative.clone()
                + &format!(
                    "(assert (not (and (bvule {} {rest}) (bvule {rest} {}))))\n",
                    bv(1, wide),
                    ring.power
                )),
            &["q", "r"],
            true,
        )?;
        self.lemma("quotient-bound-negative", &(negative + &small), &["q", "r"], true)?;
        let sum = format!("(bvadd (bvshl {q} {}) x)", ring.shift);
        let bounded = declare(&[("q", bits), ("x", wide)]) + &format!("(assert (bvult q {quotient_limit}))\n");
        self.lemma(
            "shift-out-positive",
            &(bounded.clone() + &format!("(assert (bvult x {}))\n", ring.power) + &differ(&correct(&arithmetic(&sum)), "q")),
            &["q", "x"],
            false,
        )?;
        self.lemma(
            "shift-out-negative",
            &(bounded
                + &format!("(assert (bvule {} x))\n(assert (bvule x {}))\n", bv(1, wide), ring.power)
                + &differ(&correct(&arithmetic(&format!("(bvneg {sum})"))), "(bvneg q)")),
            &["q", "x"],
            false,
        )
    }
}
