use super::{Terms, Verdict, body_of, bv, declare, refinement, solve, terms, violation};
use crate::ir::check::{Call, interpret};
use crate::ir::generate::arguments;
use crate::{Stats, Violation};
use nanorust_ir::{
    BinaryOp, Body, CastOp, FuncId, FunctionBuilder, InstData, IntCC, Linkage, Module, OverflowOp, Signature, Type, UnaryOp, Value,
    ValueDef, Visibility, print_module, verify_module,
};
use nanorust_opt::Pass;
use nanorust_sim_core::{Canary, Prng, armed};
use std::path::Path;

pub const BODIES_PER_TEMPLATE: usize = 12;
pub const FOLD_STEPS_MAX: usize = 4;
pub const PARAMS_MAX: usize = 3;
pub const OPERANDS_PER_BODY_MAX: usize = 24;
pub const TREE_DEPTH_MIN: u64 = 2;
pub const TREE_DEPTH_MAX: u64 = 3;
pub const CHAIN_LINKS_MAX: u64 = 3;
pub const CONCRETE_TUPLES_PER_BODY: usize = 3;
pub const HARD_OPERATOR_BITS_MAX: u32 = 16;
pub const DIVIDE_BITS_MAX: u32 = 64;
pub const PARAM_FRESH_PER_MILLE: u64 = 300;
pub const CONSTANT_REUSE_PER_MILLE: u64 = 800;
pub const OPERAND_SWAP_PER_MILLE: u64 = 150;
pub const SHIFT_CONSTANT_PER_MILLE: u64 = 800;
pub const CONDITION_FLAG_PER_MILLE: u64 = 700;

const SALT: u64 = 0x736d_745f_616c_6700;
const NAMES: [&str; PARAMS_MAX] = ["a", "b", "c"];
const ALL: [Type; 5] = [Type::I8, Type::I16, Type::I32, Type::I64, Type::I128];
const WORDS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
const WIDE: [Type; 4] = [Type::I16, Type::I32, Type::I64, Type::I128];
const BYTE: [Type; 1] = [Type::I8];
const SIMPLE: [BinaryOp; 5] = [BinaryOp::Iadd, BinaryOp::Isub, BinaryOp::Band, BinaryOp::Bor, BinaryOp::Bxor];
const SHIFTS: [BinaryOp; 5] = [BinaryOp::Ishl, BinaryOp::Ushr, BinaryOp::Sshr, BinaryOp::Rotl, BinaryOp::Rotr];
const SHIFT_WEIGHTS: [u64; 5] = [3, 3, 1, 1, 1];
const DIVIDES: [BinaryOp; 4] = [BinaryOp::Udiv, BinaryOp::Sdiv, BinaryOp::Urem, BinaryOp::Srem];
const UNARIES: [UnaryOp; 7] = [
    UnaryOp::Ineg,
    UnaryOp::Bnot,
    UnaryOp::Clz,
    UnaryOp::Ctz,
    UnaryOp::Popcnt,
    UnaryOp::Bswap,
    UnaryOp::Bitrev,
];
const UNSIGNED: [IntCC; 4] = [IntCC::Ult, IntCC::Ule, IntCC::Ugt, IntCC::Uge];

struct Template {
    name: &'static str,
    types: &'static [Type],
    build: fn(&mut Gen) -> Vec<Value>,
}

const TEMPLATES: [Template; 14] = [
    Template {
        name: "tree",
        types: &ALL,
        build: Gen::random_tree,
    },
    Template {
        name: "compare",
        types: &ALL,
        build: Gen::random_compare,
    },
    Template {
        name: "constants",
        types: &ALL,
        build: Gen::constants,
    },
    Template {
        name: "constant-chain",
        types: &ALL,
        build: Gen::constant_chain,
    },
    Template {
        name: "shared-operand",
        types: &ALL,
        build: Gen::shared_operand,
    },
    Template {
        name: "masked",
        types: &ALL,
        build: Gen::masked,
    },
    Template {
        name: "shift-pair",
        types: &ALL,
        build: Gen::shift_pair,
    },
    Template {
        name: "overflow",
        types: &ALL,
        build: Gen::overflow_results,
    },
    Template {
        name: "overflow-flag",
        types: &WORDS,
        build: Gen::overflow_flag,
    },
    Template {
        name: "compare-difference",
        types: &ALL,
        build: Gen::compare_difference,
    },
    Template {
        name: "compare-select",
        types: &ALL,
        build: Gen::compare_select,
    },
    Template {
        name: "compare-offset",
        types: &ALL,
        build: Gen::compare_offset,
    },
    Template {
        name: "compare-zext",
        types: &WIDE,
        build: Gen::compare_zext,
    },
    Template {
        name: "compare-flag",
        types: &BYTE,
        build: Gen::compare_flag,
    },
];

struct Gen {
    builder: FunctionBuilder,
    prng: Prng,
    ty: Type,
    shift: u32,
    params: Vec<Value>,
    pool: Vec<Value>,
    consts: Vec<(Type, u128, Value)>,
    operands: usize,
}

struct Proof<'a> {
    seed: u64,
    bitwuzla: Option<&'a Path>,
    template: &'static str,
    stats: &'a mut Stats,
}

impl Gen {
    fn param(&mut self, ty: Type) -> Value {
        let same: Vec<Value> = self
            .params
            .iter()
            .copied()
            .filter(|param| self.builder.body.value_type(*param) == ty)
            .collect();
        if self.params.len() < PARAMS_MAX && (same.is_empty() || self.prng.chance(PARAM_FRESH_PER_MILLE)) {
            let entry = self.builder.entry_block();
            let param = self.builder.append_block_param(entry, ty);
            self.params.push(param);
            return param;
        }
        if !same.is_empty() {
            return *self.prng.pick(&same);
        }
        let param = *self.prng.pick(&self.params);
        let op = if self.builder.body.value_type(param).bits() < ty.bits() {
            CastOp::Zext
        } else {
            CastOp::Trunc
        };
        self.builder.cast(op, ty, param)
    }

    fn narrower(&mut self) -> Type {
        let below: Vec<Type> = ALL.iter().copied().filter(|from| from.bits() < self.ty.bits()).collect();
        *self.prng.pick(&below)
    }

    fn iconst(&mut self, ty: Type, imm: u128) -> Value {
        let imm = imm & ty.mask();
        let known = self.consts.iter().find(|(known, value, _)| *known == ty && *value == imm);
        if let Some((_, _, value)) = known
            && self.prng.chance(CONSTANT_REUSE_PER_MILLE)
        {
            return *value;
        }
        let value = self.builder.iconst(ty, imm);
        self.consts.push((ty, imm, value));
        value
    }

    fn imm(&mut self, ty: Type) -> u128 {
        let mask = ty.mask();
        let power = 1u128 << self.prng.below(u64::from(ty.bits()));
        let used = if self.consts.is_empty() {
            u128::from(self.shift)
        } else {
            self.prng.pick(&self.consts).1
        };
        let imm = match self.prng.below(16) {
            0 => 0,
            1 => 1,
            2 => 2,
            3 => mask,
            4 => mask - 1,
            5 => mask / 2 + 1,
            6 => mask / 2,
            7 => power,
            8 => power - 1,
            9 => !(power - 1),
            10 => used,
            11 => !used,
            12 => used.wrapping_neg(),
            13 => used.wrapping_add(1),
            14 => u128::from(self.prng.below(16)),
            _ => (u128::from(self.prng.next_u64()) << 64) | u128::from(self.prng.next_u64()),
        };
        imm & mask
    }

    fn constant(&mut self, ty: Type) -> Value {
        let imm = self.imm(ty);
        self.iconst(ty, imm)
    }

    fn count(&mut self) -> u32 {
        let bits = self.ty.bits();
        assert!(self.shift >= 1 && self.shift < bits);
        [0, self.shift, bits - self.shift, bits - 1, bits, bits + self.shift][self.prng.weighted(&[1, 3, 3, 1, 1, 1])]
    }

    fn amount(&mut self, count: u32) -> Value {
        let ty = *self.prng.pick(&[Type::I8, self.ty, Type::I64]);
        self.iconst(ty, u128::from(count))
    }

    fn divisor(&mut self) -> Value {
        let ty = self.ty;
        let imm = if ty.bits() > HARD_OPERATOR_BITS_MAX {
            1u128 << self.prng.below(u64::from(ty.bits()))
        } else {
            self.imm(ty).max(1)
        };
        self.iconst(ty, imm)
    }

    fn widen(&mut self, flag: Value) -> Value {
        if self.ty == Type::I8 {
            return flag;
        }
        let op = if self.prng.chance(700) { CastOp::Zext } else { CastOp::Sext };
        self.builder.cast(op, self.ty, flag)
    }

    fn narrow(&mut self) -> Value {
        let param = self.param(Type::I8);
        self.builder.cast(CastOp::Zext, self.ty, param)
    }

    fn carrier(&mut self) -> Value {
        let ty = self.ty;
        let bits = ty.bits();
        match self.prng.weighted(&[4, 2, 2, 1, 1, 1]) {
            0 if bits > 8 => {
                let from = self.narrower();
                let param = self.param(from);
                self.builder.cast(CastOp::Zext, ty, param)
            }
            0 | 1 => {
                let (param, mask) = (self.param(ty), self.constant(ty));
                self.builder.binary(BinaryOp::Band, param, mask)
            }
            2 => {
                let (param, count) = (self.param(ty), self.count());
                let amount = self.amount(count);
                self.builder.binary(BinaryOp::Ushr, param, amount)
            }
            3 if bits <= DIVIDE_BITS_MAX => {
                let op = *self.prng.pick(&[BinaryOp::Urem, BinaryOp::Urem, BinaryOp::Udiv]);
                let (param, divisor) = (self.param(ty), self.divisor());
                self.builder.binary(op, param, divisor)
            }
            3 | 4 => {
                let lhs = self.operand(0);
                let flag = self.compare(lhs, 0);
                let (picked, other) = (self.constant(ty), self.constant(ty));
                self.builder.select(flag, picked, other)
            }
            _ => {
                let lhs = self.operand(0);
                let flag = self.compare(lhs, 0);
                self.widen(flag)
            }
        }
    }

    fn operand(&mut self, depth: u64) -> Value {
        self.operands += 1;
        let ty = self.ty;
        let value = match self.prng.weighted(&[3, 3, 2, 1, if depth > 0 { 6 } else { 0 }]) {
            _ if self.operands > OPERANDS_PER_BODY_MAX => self.param(ty),
            0 if !self.pool.is_empty() => *self.prng.pick(&self.pool),
            0 | 1 => self.param(ty),
            2 => self.carrier(),
            3 => self.constant(ty),
            _ => self.tree(depth - 1),
        };
        self.pool.push(value);
        value
    }

    fn operator(&mut self) -> BinaryOp {
        let bits = self.ty.bits();
        let mut ops = [SIMPLE, SIMPLE, SHIFTS].concat();
        if bits <= DIVIDE_BITS_MAX {
            ops.push(BinaryOp::Imul);
            ops.extend(DIVIDES);
        }
        if bits <= HARD_OPERATOR_BITS_MAX {
            ops.extend([BinaryOp::Umulhi, BinaryOp::Smulhi]);
        }
        *self.prng.pick(&ops)
    }

    fn apply(&mut self, op: BinaryOp, lhs: Value, rhs: Option<Value>) -> Value {
        let ordered = op.is_shift() || DIVIDES.contains(&op);
        let rhs = match rhs {
            Some(rhs) => rhs,
            None if op.is_shift() => {
                let count = self.count();
                self.amount(count)
            }
            None if ordered => self.divisor(),
            None => self.constant(self.ty),
        };
        if !ordered && self.prng.chance(OPERAND_SWAP_PER_MILLE) {
            self.builder.binary(op, rhs, lhs)
        } else {
            self.builder.binary(op, lhs, rhs)
        }
    }

    fn icmp(&mut self, cond: IntCC, lhs: Value, rhs: Value) -> Value {
        if self.prng.chance(OPERAND_SWAP_PER_MILLE) {
            self.builder.icmp(cond, rhs, lhs)
        } else {
            self.builder.icmp(cond, lhs, rhs)
        }
    }

    fn compare(&mut self, lhs: Value, depth: u64) -> Value {
        let cond = *self.prng.pick(IntCC::ALL);
        let rhs = match self.prng.weighted(&[5, 4, 1]) {
            0 => self.constant(self.ty),
            1 => self.operand(depth),
            _ => lhs,
        };
        self.icmp(cond, lhs, rhs)
    }

    fn condition(&mut self, depth: u64) -> Value {
        if self.prng.chance(CONDITION_FLAG_PER_MILLE) {
            let lhs = self.operand(depth);
            self.compare(lhs, depth)
        } else {
            let ty = *self.prng.pick(&WORDS);
            self.param(ty)
        }
    }

    fn tree(&mut self, depth: u64) -> Value {
        let lhs = self.operand(depth);
        match self.prng.weighted(&[10, 1, 1, 1]) {
            0 => {
                let op = self.operator();
                let hard = self.ty.bits() > HARD_OPERATOR_BITS_MAX;
                let fixed = hard && (op == BinaryOp::Imul || DIVIDES.contains(&op));
                let free = u64::from(!fixed);
                let rhs = match self.prng.weighted(&[5, 4 * free, u64::from(!fixed && !op.is_shift())]) {
                    0 => None,
                    1 if op.is_shift() && self.prng.chance(SHIFT_CONSTANT_PER_MILLE) => None,
                    1 if op.is_shift() => Some(self.param(Type::I8)),
                    1 => Some(self.operand(depth)),
                    _ => Some(lhs),
                };
                self.apply(op, lhs, rhs)
            }
            1 => {
                let op = *self.prng.pick(&UNARIES);
                self.builder.unary(op, lhs)
            }
            2 => {
                let (flag, other) = (self.condition(depth), self.operand(depth));
                if self.prng.chance(500) {
                    self.builder.select(flag, lhs, other)
                } else {
                    self.builder.select(flag, other, lhs)
                }
            }
            _ => {
                let flag = self.compare(lhs, depth);
                self.widen(flag)
            }
        }
    }

    fn depth(&mut self) -> u64 {
        self.prng.between(TREE_DEPTH_MIN, TREE_DEPTH_MAX) - 1
    }

    fn random_tree(&mut self) -> Vec<Value> {
        let depth = self.depth();
        vec![self.tree(depth)]
    }

    fn random_compare(&mut self) -> Vec<Value> {
        let depth = self.depth();
        let lhs = self.operand(depth);
        vec![self.compare(lhs, depth)]
    }

    fn constants(&mut self) -> Vec<Value> {
        let ty = self.ty;
        let lhs = self.constant(ty);
        match self.prng.below(4) {
            0 => {
                let (cond, rhs) = (*self.prng.pick(IntCC::ALL), self.constant(ty));
                vec![self.builder.icmp(cond, lhs, rhs)]
            }
            1 => {
                let (op, rhs) = (*self.prng.pick(OverflowOp::ALL), self.constant(ty));
                let (value, flag) = self.builder.overflow(op, lhs, rhs);
                vec![value, flag]
            }
            2 => {
                let op = *self.prng.pick(&UNARIES);
                vec![self.builder.unary(op, lhs)]
            }
            _ => {
                let op = self.operator();
                vec![self.apply(op, lhs, None)]
            }
        }
    }

    fn constant_chain(&mut self) -> Vec<Value> {
        let mut value = if self.prng.chance(300) { self.carrier() } else { self.operand(0) };
        let mut op = self.operator();
        for _ in 0..self.prng.between(2, CHAIN_LINKS_MAX) {
            value = self.apply(op, value, None);
            if self.prng.chance(300) {
                op = self.operator();
            }
        }
        vec![value]
    }

    fn shared_operand(&mut self) -> Vec<Value> {
        let ty = self.ty;
        let atoms = [self.param(ty), self.operand(0), self.operand(0), self.constant(ty)];
        let shared = *self.prng.pick(&SIMPLE);
        let mut sides = [atoms[0]; 2];
        for side in sides.iter_mut() {
            let (lhs, rhs) = (atoms[self.prng.weighted(&[2, 2, 2, 1])], atoms[self.prng.weighted(&[1, 1, 1, 2])]);
            *side = if self.prng.chance(700) {
                let op = if self.prng.chance(600) { shared } else { *self.prng.pick(&SIMPLE) };
                self.builder.binary(op, lhs, rhs)
            } else {
                lhs
            };
        }
        if self.prng.chance(800) {
            let op = if self.prng.chance(300) { shared } else { *self.prng.pick(&SIMPLE) };
            vec![self.builder.binary(op, sides[0], sides[1])]
        } else {
            let cond = *self.prng.pick(IntCC::ALL);
            vec![self.builder.icmp(cond, sides[0], sides[1])]
        }
    }

    fn masked(&mut self) -> Vec<Value> {
        let ty = self.ty;
        let mut value = if self.prng.chance(500) { self.carrier() } else { self.operand(0) };
        for _ in 0..self.prng.between(1, CHAIN_LINKS_MAX) {
            value = match self.prng.below(5) {
                0 => self.builder.unary(UnaryOp::Bnot, value),
                1 => {
                    let (op, other) = (*self.prng.pick(&[BinaryOp::Bor, BinaryOp::Band]), self.carrier());
                    self.apply(op, value, Some(other))
                }
                _ => {
                    let op = *self.prng.pick(&[BinaryOp::Bxor, BinaryOp::Bor, BinaryOp::Band]);
                    self.apply(op, value, None)
                }
            };
        }
        let count = self.count();
        vec![match self.prng.below(3) {
            0 => {
                let mask = self.constant(ty);
                self.builder.binary(BinaryOp::Band, value, mask)
            }
            1 => {
                let amount = self.amount(count);
                self.builder.binary(BinaryOp::Ushr, value, amount)
            }
            _ => {
                let up = self.amount(count);
                let shifted = self.builder.binary(BinaryOp::Ishl, value, up);
                let down = self.amount(count);
                self.builder.binary(BinaryOp::Ushr, shifted, down)
            }
        }]
    }

    fn shift_pair(&mut self) -> Vec<Value> {
        let bits = self.ty.bits();
        let value = self.operand(0);
        let (first_op, count) = (SHIFTS[self.prng.weighted(&SHIFT_WEIGHTS)], self.count());
        let first = if bits <= DIVIDE_BITS_MAX && self.prng.chance(150) {
            self.apply(BinaryOp::Imul, value, None)
        } else {
            let amount = self.amount(count);
            self.builder.binary(first_op, value, amount)
        };
        let op = if self.prng.chance(400) {
            first_op
        } else {
            SHIFTS[self.prng.weighted(&SHIFT_WEIGHTS)]
        };
        let count = if self.prng.chance(400) { bits - count % bits } else { self.count() };
        let amount = self.amount(count);
        if self.prng.chance(500) {
            let inner = if self.ty == Type::I64 && self.prng.chance(400) {
                self.builder.cast(CastOp::Bitcast, Type::Ptr, first)
            } else {
                first
            };
            return vec![self.builder.binary(op, inner, amount)];
        }
        let second = self.builder.binary(op, value, amount);
        let join = *self.prng.pick(&[BinaryOp::Bor, BinaryOp::Iadd, BinaryOp::Bxor, BinaryOp::Band]);
        vec![self.apply(join, first, Some(second))]
    }

    fn overflow_results(&mut self) -> Vec<Value> {
        let ty = self.ty;
        let ops: &[OverflowOp] = if ty.bits() > DIVIDE_BITS_MAX {
            &[OverflowOp::Uadd, OverflowOp::Sadd, OverflowOp::Usub, OverflowOp::Ssub]
        } else {
            OverflowOp::ALL
        };
        let op = *self.prng.pick(ops);
        let hard = matches!(op, OverflowOp::Umul | OverflowOp::Smul) && ty.bits() > HARD_OPERATOR_BITS_MAX;
        let (lhs, rhs) = if hard && self.prng.chance(500) {
            (self.narrow(), self.narrow())
        } else {
            let lhs = if self.prng.chance(500) { self.carrier() } else { self.operand(0) };
            let rhs = match self.prng.weighted(&[4, 3 * u64::from(!hard), 3 * u64::from(!hard)]) {
                0 => self.constant(ty),
                1 => self.carrier(),
                _ => self.operand(0),
            };
            if self.prng.chance(OPERAND_SWAP_PER_MILLE) {
                (rhs, lhs)
            } else {
                (lhs, rhs)
            }
        };
        let (value, flag) = self.builder.overflow(op, lhs, rhs);
        vec![value, flag]
    }

    fn overflow_flag(&mut self) -> Vec<Value> {
        let ty = self.ty;
        let value = self.param(ty);
        let op = *self.prng.pick(&[
            OverflowOp::Uadd,
            OverflowOp::Uadd,
            OverflowOp::Umul,
            OverflowOp::Umul,
            OverflowOp::Usub,
        ]);
        let free = u64::from(op != OverflowOp::Umul || ty.bits() <= HARD_OPERATOR_BITS_MAX);
        let other = match self.prng.weighted(&[5, 3 * free, free]) {
            0 => self.constant(ty),
            1 => value,
            _ => self.operand(0),
        };
        let (lhs, rhs) = if self.prng.chance(OPERAND_SWAP_PER_MILLE) {
            (other, value)
        } else {
            (value, other)
        };
        let (result, overflowed) = self.builder.overflow(op, lhs, rhs);
        let cond = if self.prng.chance(850) {
            *self.prng.pick(&UNSIGNED)
        } else {
            *self.prng.pick(IntCC::ALL)
        };
        let limit = self.constant(ty);
        let bound = self.icmp(cond, result, limit);
        let flag = match self.prng.below(4) {
            0 => overflowed,
            1 => {
                let zero = self.iconst(Type::I8, 0);
                self.icmp(IntCC::Ne, overflowed, zero)
            }
            2 => {
                let zero = self.iconst(Type::I8, 0);
                self.icmp(IntCC::Eq, overflowed, zero)
            }
            _ => {
                let one = self.iconst(Type::I8, 1);
                self.builder.binary(BinaryOp::Bxor, overflowed, one)
            }
        };
        let join = *self.prng.pick(&[BinaryOp::Band, BinaryOp::Bor]);
        if self.prng.chance(500) {
            vec![self.builder.binary(join, flag, bound)]
        } else {
            vec![self.builder.binary(join, bound, flag)]
        }
    }

    fn compare_difference(&mut self) -> Vec<Value> {
        let (a, b) = (self.operand(0), self.operand(0));
        let (above, below) = *self.prng.pick(&[(IntCC::Sgt, IntCC::Slt), (IntCC::Ugt, IntCC::Ult)]);
        let below = if self.prng.chance(900) {
            below
        } else {
            *self.prng.pick(IntCC::ALL)
        };
        let first = self.builder.icmp(above, a, b);
        let second = if self.prng.chance(300) {
            self.builder.icmp(above, b, a)
        } else {
            self.builder.icmp(below, a, b)
        };
        let (mut lhs, mut rhs) = if self.prng.chance(500) { (first, second) } else { (second, first) };
        let mut ty = Type::I8;
        if self.prng.chance(500) {
            ty = *self.prng.pick(&WIDE);
            lhs = self.builder.cast(CastOp::Zext, ty, lhs);
            rhs = self.builder.cast(CastOp::Zext, ty, rhs);
        }
        let mut value = self.builder.binary(BinaryOp::Isub, lhs, rhs);
        for _ in 0..self.prng.below(CHAIN_LINKS_MAX) {
            let to = *self.prng.pick(&ALL);
            if to != ty {
                let op = if to.bits() < ty.bits() {
                    CastOp::Trunc
                } else if self.prng.chance(850) {
                    CastOp::Sext
                } else {
                    CastOp::Zext
                };
                value = self.builder.cast(op, to, value);
                ty = to;
            }
        }
        let (cond, limit) = (*self.prng.pick(IntCC::ALL), self.constant(ty));
        vec![self.icmp(cond, value, limit)]
    }

    fn compare_select(&mut self) -> Vec<Value> {
        let ty = self.ty;
        let limit = self.constant(ty);
        let arm = |generator: &mut Gen| match generator.prng.weighted(&[3, 3, 3, 1]) {
            0 => limit,
            1 => generator.constant(ty),
            2 => generator.carrier(),
            _ => generator.operand(0),
        };
        let mut value = arm(self);
        for _ in 0..self.prng.between(1, 2) {
            let (flag, other) = (self.condition(0), arm(self));
            value = if self.prng.chance(500) {
                self.builder.select(flag, value, other)
            } else {
                self.builder.select(flag, other, value)
            };
        }
        let cond = if self.prng.chance(700) {
            *self.prng.pick(&[IntCC::Eq, IntCC::Ne])
        } else {
            *self.prng.pick(IntCC::ALL)
        };
        vec![self.icmp(cond, value, limit)]
    }

    fn compare_offset(&mut self) -> Vec<Value> {
        let ty = self.ty;
        let value = match self.prng.weighted(&[4, 4, 1]) {
            0 => self.param(ty),
            1 => self.carrier(),
            _ => self.operand(0),
        };
        let op = [BinaryOp::Iadd, BinaryOp::Isub, BinaryOp::Bxor][self.prng.weighted(&[4, 2, 1])];
        let offset = if self.prng.chance(850) { None } else { Some(self.operand(0)) };
        let sum = self.apply(op, value, offset);
        let limit = if self.prng.chance(850) {
            self.constant(ty)
        } else {
            self.operand(0)
        };
        let cond = match self.prng.weighted(&[4, 2, 1]) {
            0 => *self.prng.pick(&UNSIGNED),
            1 => *self.prng.pick(&[IntCC::Eq, IntCC::Ne]),
            _ => *self.prng.pick(IntCC::ALL),
        };
        vec![self.icmp(cond, sum, limit)]
    }

    fn compare_zext(&mut self) -> Vec<Value> {
        let ty = self.ty;
        let from = self.narrower();
        let op = if self.prng.chance(900) { CastOp::Zext } else { CastOp::Sext };
        let narrow = self.param(from);
        let lhs = self.builder.cast(op, ty, narrow);
        let rhs = match self.prng.weighted(&[3, 3, 4, 1]) {
            0 => self.constant(ty),
            1 => {
                let imm = self.imm(from);
                self.iconst(ty, imm)
            }
            2 => {
                let other = self.param(from);
                self.builder.cast(CastOp::Zext, ty, other)
            }
            _ => self.operand(0),
        };
        let cond = *self.prng.pick(IntCC::ALL);
        vec![self.icmp(cond, lhs, rhs)]
    }

    fn compare_flag(&mut self) -> Vec<Value> {
        let lhs = self.operand(0);
        let mut flag = self.compare(lhs, 0);
        if self.prng.chance(400) {
            let lhs = self.operand(0);
            let other = self.compare(lhs, 0);
            let op = *self.prng.pick(&[BinaryOp::Band, BinaryOp::Bor, BinaryOp::Bxor]);
            flag = self.builder.binary(op, flag, other);
        }
        let imm = u128::from(self.prng.below(3));
        let (cond, limit) = (*self.prng.pick(IntCC::ALL), self.iconst(Type::I8, imm));
        vec![self.icmp(cond, flag, limit)]
    }
}

impl Proof<'_> {
    fn fail(&self, kind: &str, detail: String, module: &Module) -> Violation {
        violation(
            kind,
            self.seed,
            format!("template {}: {detail}", self.template),
            Some(print_module(module)),
        )
    }

    fn translate(&self, module: &Module, prefix: &str, params: &[&str]) -> Result<Terms, Violation> {
        terms(body_of(module), prefix, params, &[])
            .map_err(|construct| self.fail("SmtUnsupported", format!("no bit-vector term for {construct}"), module))
    }

    fn ask(&mut self, query: &str, vars: &[&str], module: &Module) -> Result<Option<Vec<(String, u128)>>, Violation> {
        self.stats.smt_queries += 1;
        match solve(self.bitwuzla, query, vars).map_err(|error| self.fail("Harness", error, module))? {
            Verdict::Unsat => Ok(None),
            Verdict::Sat(model) => Ok(Some(model)),
            Verdict::Unknown(reason) => Err(self.fail("SmtUnknown", format!("bitwuzla answers {reason:?}"), module)),
        }
    }

    fn concrete(&mut self, module: &Module, runs: &[Call]) -> Result<(), Violation> {
        let sig = &module.funcs[FuncId(0)].sig;
        let mut query = String::new();
        let mut differ = vec!["false".to_string()];
        for (index, run) in runs.iter().enumerate() {
            let literals: Vec<String> = run
                .args
                .iter()
                .zip(sig.param_types())
                .map(|(value, ty)| bv(*value, ty.bits()))
                .collect();
            let literals: Vec<&str> = literals.iter().map(String::as_str).collect();
            let terms = self.translate(module, &format!("k{index}v"), &literals)?;
            query.push_str(&terms.defs);
            match &run.result {
                Ok(values) => {
                    for ((term, value), ty) in terms.returns.iter().zip(values).zip(sig.return_types()) {
                        differ.push(format!("(distinct {term} {})", bv(*value, ty.bits())));
                    }
                    differ.push(terms.trap);
                }
                Err(_) => differ.push(format!("(not {})", terms.trap)),
            }
        }
        query.push_str(&format!("(assert (or {}))\n", differ.join(" ")));
        if self.ask(&query, &[], module)?.is_some() {
            let shown: Vec<String> = runs.iter().map(|run| format!("f({:x?}) is {:x?}", run.args, run.result)).collect();
            return Err(self.fail(
                "SmtTranslator",
                format!("bit-vector terms disagree with the interpreter on one of {}", shown.join(", ")),
                module,
            ));
        }
        Ok(())
    }

    fn step(&mut self, before: &Module, after: &Module, witnessed: &mut bool) -> Result<bool, Violation> {
        let sig = &before.funcs[FuncId(0)].sig;
        assert!(sig.params.len() <= PARAMS_MAX);
        let names = &NAMES[..sig.params.len()];
        let vars: Vec<(&str, u32)> = names.iter().copied().zip(sig.param_types().iter().map(|ty| ty.bits())).collect();
        let old = self.translate(before, "s", names)?;
        let new = self.translate(after, "t", names)?;
        if !*witnessed && old.trap != "false" {
            let query = format!("{}{}(assert (not {}))\n", declare(&vars), old.defs, old.trap);
            if self.ask(&query, &[], before)?.is_none() {
                return Ok(false);
            }
        }
        *witnessed = true;
        let query = declare(&vars) + &refinement(&old, &new);
        let Some(model) = self.ask(&query, names, before)? else {
            return Ok(true);
        };
        let args: Vec<u128> = names
            .iter()
            .zip(sig.param_types())
            .map(|(name, ty)| model.iter().find(|(var, _)| var.as_str() == *name).map_or(0, |(_, value)| *value) & ty.mask())
            .collect();
        let call = [("f".to_string(), args)];
        let want = interpret(before, &call).remove(0).result;
        let got = interpret(after, &call).remove(0).result;
        let kind = if want.is_ok() && want != got {
            "SmtCounterexample"
        } else {
            "SmtTranslator"
        };
        let keys: Vec<String> = rewrites(before, body_of(after))
            .iter()
            .map(|(rewrite, ty)| format!("{rewrite} at {ty}"))
            .collect();
        Err(self.fail(
            kind,
            format!(
                "{}: f({:x?}) is {want:x?}, folded {got:x?}\n{}",
                keys.join("; "),
                call[0].1,
                print_module(after)
            ),
            before,
        ))
    }

    fn prove(&mut self, module: Module, prng: &mut Prng) -> Result<(), Violation> {
        self.stats.smt_templates.entry(self.template.to_string()).or_default().0 += 1;
        if let Err(error) = verify_module(&module) {
            return Err(self.fail("Harness", format!("generated module fails verification: {error}"), &module));
        }
        let params = module.funcs[FuncId(0)].sig.param_types();
        let calls: Vec<(String, Vec<u128>)> = (0..CONCRETE_TUPLES_PER_BODY)
            .map(|_| ("f".to_string(), arguments(prng, &params)))
            .collect();
        let runs = interpret(&module, &calls);
        self.concrete(&module, &runs)?;
        let mut witnessed = runs.iter().any(|run| run.result.is_ok());
        let mut before = module;
        for _ in 0..FOLD_STEPS_MAX {
            let mut after = before.clone();
            nanorust_opt::run_pass(&mut after, Pass::Fold);
            if let Err(error) = verify_module(&after) {
                return Err(self.fail(
                    "SmtVerify",
                    format!("folded module fails verification: {error}\n{}", print_module(&after)),
                    &before,
                ));
            }
            if body_of(&before) == body_of(&after) {
                break;
            }
            let keys = rewrites(&before, body_of(&after));
            let proven = u64::from(self.step(&before, &after, &mut witnessed)?);
            self.stats.smt_proofs += proven;
            let template = self.stats.smt_templates.entry(self.template.to_string()).or_default();
            template.1 += 1;
            template.2 += proven;
            for key in keys {
                let rewrite = self.stats.smt_rewrites.entry(key).or_default();
                rewrite.0 += 1;
                rewrite.1 += proven;
            }
            before = after;
        }
        Ok(())
    }
}

fn make_canary_pair(
    ty: Type,
    params: &[Type],
    rets: &[Type],
    build_before: impl FnOnce(&mut FunctionBuilder, &[Value]) -> Vec<Value>,
    build_after: impl FnOnce(&mut FunctionBuilder, &[Value]) -> Vec<Value>,
) -> (Module, Module) {
    let _ = ty;
    let sig = Signature::new(params, rets);
    type BodyMaker<'a> = Box<dyn FnOnce(&mut FunctionBuilder, &[Value]) -> Vec<Value> + 'a>;
    let make = |f: BodyMaker<'_>| {
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let ps = b.block_params(entry).to_vec();
        b.switch_to_block(entry);
        let out = f(&mut b, &ps);
        b.ret(&out);
        let mut m = Module::new();
        let fid = m.declare_func("f", sig.clone(), Linkage::Export, Visibility::Default);
        m.funcs[fid].body = Some(b.finish());
        m
    };
    (make(Box::new(build_before)), make(Box::new(build_after)))
}

fn check_alg_canaries(proof: &mut Proof<'_>) -> Result<(), Violation> {
    let pair: Option<(&'static str, Module, Module)> = if armed(Canary::SmtAlgAddSubWrongConst) {
        let (a, b) = make_canary_pair(
            Type::I32,
            &[Type::I32],
            &[Type::I32],
            |fb, ps| {
                let c = fb.iconst(Type::I32, 7);
                let s = fb.binary(BinaryOp::Iadd, ps[0], c);
                vec![fb.binary(BinaryOp::Isub, s, c)]
            },
            |fb, ps| {
                let c = fb.iconst(Type::I32, 1);
                vec![fb.binary(BinaryOp::Iadd, ps[0], c)]
            },
        );
        Some(("canary-add-sub", a, b))
    } else if armed(Canary::SmtAlgXorSelfNonZero) {
        let (a, b) = make_canary_pair(
            Type::I32,
            &[Type::I32],
            &[Type::I32],
            |fb, ps| vec![fb.binary(BinaryOp::Bxor, ps[0], ps[0])],
            |_fb, ps| vec![ps[0]],
        );
        Some(("canary-xor-self", a, b))
    } else if armed(Canary::SmtAlgAndMaskDropsBit) {
        let (a, b) = make_canary_pair(
            Type::I32,
            &[Type::I32],
            &[Type::I32],
            |fb, ps| {
                let m1 = fb.iconst(Type::I32, 0xff);
                let m2 = fb.iconst(Type::I32, 0x3f);
                let t = fb.binary(BinaryOp::Band, ps[0], m1);
                vec![fb.binary(BinaryOp::Band, t, m2)]
            },
            |fb, ps| {
                let m = fb.iconst(Type::I32, 0x1f);
                vec![fb.binary(BinaryOp::Band, ps[0], m)]
            },
        );
        Some(("canary-and-mask", a, b))
    } else if armed(Canary::SmtAlgShiftMergeOverflow) {
        let (a, b) = make_canary_pair(
            Type::I32,
            &[Type::I32],
            &[Type::I32],
            |fb, ps| {
                let s1 = fb.iconst(Type::I8, 20);
                let s2 = fb.iconst(Type::I8, 20);
                let t = fb.binary(BinaryOp::Ishl, ps[0], s1);
                vec![fb.binary(BinaryOp::Ishl, t, s2)]
            },
            |fb, ps| {
                let s = fb.iconst(Type::I8, 8);
                vec![fb.binary(BinaryOp::Ishl, ps[0], s)]
            },
        );
        Some(("canary-shift-merge", a, b))
    } else if armed(Canary::SmtAlgAshrToLshr) {
        let (a, b) = make_canary_pair(
            Type::I32,
            &[Type::I32],
            &[Type::I32],
            |fb, ps| {
                let s = fb.iconst(Type::I8, 4);
                vec![fb.binary(BinaryOp::Sshr, ps[0], s)]
            },
            |fb, ps| {
                let s = fb.iconst(Type::I8, 4);
                vec![fb.binary(BinaryOp::Ushr, ps[0], s)]
            },
        );
        Some(("canary-ashr-lshr", a, b))
    } else if armed(Canary::SmtAlgRotlWrongComplement) {
        let (a, b) = make_canary_pair(
            Type::I32,
            &[Type::I32],
            &[Type::I32],
            |fb, ps| {
                let s = fb.iconst(Type::I8, 5);
                vec![fb.binary(BinaryOp::Rotl, ps[0], s)]
            },
            |fb, ps| {
                let s1 = fb.iconst(Type::I8, 5);
                let s2 = fb.iconst(Type::I8, 26);
                let l = fb.binary(BinaryOp::Ishl, ps[0], s1);
                let r = fb.binary(BinaryOp::Ushr, ps[0], s2);
                vec![fb.binary(BinaryOp::Bor, l, r)]
            },
        );
        Some(("canary-rotl", a, b))
    } else if armed(Canary::SmtAlgUaddOverflowWrongFlag) {
        let (a, b) = make_canary_pair(
            Type::I32,
            &[Type::I32, Type::I32],
            &[Type::I32, Type::I8],
            |fb, ps| {
                let (v, flg) = fb.overflow(OverflowOp::Uadd, ps[0], ps[1]);
                vec![v, flg]
            },
            |fb, ps| {
                let v = fb.binary(BinaryOp::Iadd, ps[0], ps[1]);
                let flg = fb.icmp(IntCC::Ule, v, ps[0]);
                vec![v, flg]
            },
        );
        Some(("canary-uadd-ov", a, b))
    } else if armed(Canary::SmtAlgSaddOverflowUnsignedCmp) {
        let (a, b) = make_canary_pair(
            Type::I32,
            &[Type::I32],
            &[Type::I32, Type::I8],
            |fb, ps| {
                let c = fb.iconst(Type::I32, 1);
                let (v, flg) = fb.overflow(OverflowOp::Sadd, ps[0], c);
                vec![v, flg]
            },
            |fb, ps| {
                let c = fb.iconst(Type::I32, 1);
                let v = fb.binary(BinaryOp::Iadd, ps[0], c);
                let flg = fb.icmp(IntCC::Ult, v, ps[0]);
                vec![v, flg]
            },
        );
        Some(("canary-sadd-ov", a, b))
    } else if armed(Canary::SmtAlgSextToZext) {
        let (a, b) = make_canary_pair(
            Type::I32,
            &[Type::I8],
            &[Type::I32],
            |fb, ps| vec![fb.cast(CastOp::Sext, Type::I32, ps[0])],
            |fb, ps| vec![fb.cast(CastOp::Zext, Type::I32, ps[0])],
        );
        Some(("canary-sext-zext", a, b))
    } else if armed(Canary::SmtAlgSelectSwapsArms) {
        let (a, b) = make_canary_pair(
            Type::I32,
            &[Type::I8, Type::I32, Type::I32],
            &[Type::I32],
            |fb, ps| vec![fb.select(ps[0], ps[1], ps[2])],
            |fb, ps| vec![fb.select(ps[0], ps[2], ps[1])],
        );
        Some(("canary-select-swap", a, b))
    } else {
        None
    };
    if let Some((name, before, after)) = pair {
        proof.template = name;
        let mut witnessed = true;
        let _ = proof.step(&before, &after, &mut witnessed)?;
    }
    Ok(())
}

pub fn check(seed: u64, bitwuzla: Option<&Path>, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ SALT);
    let mut proof = Proof {
        seed,
        bitwuzla,
        template: "",
        stats,
    };
    check_alg_canaries(&mut proof)?;
    for _ in 0..BODIES_PER_TEMPLATE {
        for template in &TEMPLATES {
            let mut stream = prng.fork();
            proof.template = template.name;
            proof.prove(generate(template, stream.fork()), &mut stream)?;
        }
    }
    Ok(())
}

fn generate(template: &Template, mut prng: Prng) -> Module {
    let ty = *prng.pick(template.types);
    let shift = u32::try_from(prng.between(1, u64::from(ty.bits()) - 1)).expect("shift fits u32");
    let mut generator = Gen {
        builder: FunctionBuilder::new(&Signature::new(&[], &[])),
        prng,
        ty,
        shift,
        params: Vec::new(),
        pool: Vec::new(),
        consts: Vec::new(),
        operands: 0,
    };
    let roots = (template.build)(&mut generator);
    assert!(!roots.is_empty());
    generator.builder.ret(&roots);
    let body = generator.builder.finish();
    let types = |values: &[Value]| -> Vec<Type> { values.iter().map(|value| body.value_type(*value)).collect() };
    let sig = Signature::new(&types(body.block_params(body.entry())), &types(&roots));
    let mut module = Module::new();
    let func = module.declare_func("f", sig, Linkage::Export, Visibility::Default);
    module.funcs[func].body = Some(body);
    module
}

fn label(data: InstData) -> String {
    match data {
        InstData::Iconst { imm: 0, .. } => "const 0".to_string(),
        InstData::Iconst { imm: 1, .. } => "const 1".to_string(),
        InstData::Iconst { ty, imm } if imm == ty.mask() => "const -1".to_string(),
        InstData::Iconst { .. } => "const".to_string(),
        InstData::Icmp { cond, .. } => format!("icmp {cond}"),
        other => other.opcode_name().to_string(),
    }
}

fn live(body: &Body) -> Vec<bool> {
    let mut live = vec![false; body.insts.len()];
    for inst in body.blocks[body.entry()].insts.iter().rev() {
        if matches!(body.insts[*inst], InstData::Return { .. }) {
            live[inst.index()] = true;
        }
        if live[inst.index()] {
            body.for_each_arg(*inst, |value| {
                if let ValueDef::Result(def, _) = body.values[body.resolve(value)].def {
                    live[def.index()] = true;
                }
            });
        }
    }
    live
}

fn traced(before: &Module) -> (Body, Vec<(Value, Value)>) {
    let mut probe = before.clone();
    let body = probe.funcs[FuncId(0)].body.as_mut().expect("function body");
    let entry = body.entry();
    let terminator = body.terminator(entry).expect("return");
    let results: Vec<Value> = body.blocks[entry]
        .insts
        .iter()
        .flat_map(|inst| body.inst_results(*inst).to_vec())
        .collect();
    let args = body.make_list(&results);
    body.insts[terminator] = InstData::Return { args };
    nanorust_opt::run_pass(&mut probe, Pass::Fold);
    let folded = probe.funcs[FuncId(0)].body.take().expect("function body");
    let targets = folded.inst_args(terminator);
    assert!(targets.len() == results.len());
    (folded, results.into_iter().zip(targets).collect())
}

fn rewrites(module: &Module, after: &Body) -> Vec<(String, String)> {
    let before = body_of(module);
    let (folded, replaced) = traced(module);
    let kept = &after.blocks[after.entry()].insts;
    let live = live(before);
    let gone = |value: &Value| matches!(before.values[*value].def, ValueDef::Result(def, _) if !kept.contains(&def));
    let mut keys = Vec::new();
    for inst in &before.blocks[before.entry()].insts {
        let data = before.insts[*inst];
        let old = before.inst_args(*inst);
        if !live[inst.index()] || old.is_empty() || matches!(data, InstData::Return { .. }) {
            continue;
        }
        let ty = before.value_type(if matches!(data, InstData::Select { .. }) { old[1] } else { old[0] });
        if !kept.contains(inst) {
            let targets: Vec<String> = replaced
                .iter()
                .filter(|(result, _)| before.inst_results(*inst).contains(result))
                .map(|(_, value)| match folded.values[*value].def {
                    _ if old.contains(value) => "operand".to_string(),
                    ValueDef::Result(def, _) if def.index() >= before.insts.len() => format!("new {}", label(folded.insts[def])),
                    ValueDef::Result(def, _) => label(folded.insts[def]),
                    _ => "param".to_string(),
                })
                .collect();
            keys.push((format!("{} -> {}", label(data), targets.join(", ")), ty.to_string()));
            continue;
        }
        let now = after.insts[*inst];
        let new = after.inst_args(*inst);
        let renamed = label(now) == label(data)
            && old != new
            && old.len() == new.len()
            && old.iter().zip(&new).all(|(was, is)| was == is || gone(was));
        if now != data && !renamed {
            keys.push((format!("{} -> {}", label(data), label(now)), ty.to_string()));
        }
    }
    keys
}
