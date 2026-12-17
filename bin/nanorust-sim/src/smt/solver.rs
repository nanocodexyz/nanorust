use super::Verdict;
use nanorust_sim_core::Prng;
use std::collections::{BTreeMap, HashMap};

const MAX_BLAST_VARS: usize = 8_000;
const MAX_CDCL_CONFLICTS: usize = 1_500;
const MAX_POLY_TERMS: usize = 64;
const MAX_SAMPLE_EVALS: usize = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Bv {
    pub words: [u64; 4],
    pub bits: u32,
}

impl Bv {
    #[inline]
    pub fn zero(bits: u32) -> Self {
        Self { words: [0; 4], bits }
    }

    #[inline]
    pub fn one(bits: u32) -> Self {
        let mut r = Self::zero(bits);
        r.words[0] = 1;
        r.mask_in_place();
        r
    }

    #[inline]
    pub fn from_u128(val: u128, bits: u32) -> Self {
        let mut r = Self {
            words: [val as u64, (val >> 64) as u64, 0, 0],
            bits,
        };
        r.mask_in_place();
        r
    }

    #[inline]
    pub fn to_u128(self) -> u128 {
        u128::from(self.words[0]) | (u128::from(self.words[1]) << 64)
    }

    #[inline]
    pub fn mask_in_place(&mut self) {
        let b = self.bits;
        if b == 0 {
            self.words = [0; 4];
            return;
        }
        if b >= 256 {
            return;
        }
        let full = (b / 64) as usize;
        let rem = b % 64;
        if rem != 0 {
            self.words[full] &= (1u64 << rem) - 1;
            for w in &mut self.words[full + 1..] {
                *w = 0;
            }
        } else {
            for w in &mut self.words[full..] {
                *w = 0;
            }
        }
    }

    #[inline]
    pub fn all_ones(bits: u32) -> Self {
        let mut r = Self {
            words: [u64::MAX; 4],
            bits,
        };
        r.mask_in_place();
        r
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.words == [0; 4]
    }

    #[inline]
    pub fn bit(self, idx: u32) -> bool {
        if idx >= self.bits || idx >= 256 {
            return false;
        }
        ((self.words[(idx / 64) as usize] >> (idx % 64)) & 1) != 0
    }

    #[inline]
    pub fn set_bit(&mut self, idx: u32) {
        if idx < self.bits && idx < 256 {
            self.words[(idx / 64) as usize] |= 1u64 << (idx % 64);
        }
    }

    #[inline]
    pub fn sign_bit(self) -> bool {
        self.bits > 0 && self.bit(self.bits - 1)
    }

    pub fn not(self) -> Self {
        let mut r = Self {
            words: [!self.words[0], !self.words[1], !self.words[2], !self.words[3]],
            bits: self.bits,
        };
        r.mask_in_place();
        r
    }

    pub fn and(self, rhs: Self) -> Self {
        Self {
            words: [
                self.words[0] & rhs.words[0],
                self.words[1] & rhs.words[1],
                self.words[2] & rhs.words[2],
                self.words[3] & rhs.words[3],
            ],
            bits: self.bits,
        }
    }

    pub fn or(self, rhs: Self) -> Self {
        Self {
            words: [
                self.words[0] | rhs.words[0],
                self.words[1] | rhs.words[1],
                self.words[2] | rhs.words[2],
                self.words[3] | rhs.words[3],
            ],
            bits: self.bits,
        }
    }

    pub fn xor(self, rhs: Self) -> Self {
        Self {
            words: [
                self.words[0] ^ rhs.words[0],
                self.words[1] ^ rhs.words[1],
                self.words[2] ^ rhs.words[2],
                self.words[3] ^ rhs.words[3],
            ],
            bits: self.bits,
        }
    }

    pub fn add(self, rhs: Self) -> Self {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let sum = u128::from(self.words[i]) + u128::from(rhs.words[i]) + carry;
            out[i] = sum as u64;
            carry = sum >> 64;
        }
        let mut r = Self {
            words: out,
            bits: self.bits,
        };
        r.mask_in_place();
        r
    }

    pub fn neg(self) -> Self {
        self.not().add(Self::one(self.bits))
    }

    pub fn sub(self, rhs: Self) -> Self {
        self.add(rhs.neg())
    }

    pub fn mul(self, rhs: Self) -> Self {
        let mut out = [0u64; 4];
        for i in 0..4 {
            let mut carry = 0u128;
            for j in 0..(4 - i) {
                let prod = u128::from(self.words[i]) * u128::from(rhs.words[j]) + u128::from(out[i + j]) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
        }
        let mut r = Self {
            words: out,
            bits: self.bits,
        };
        r.mask_in_place();
        r
    }

    pub fn shl_u32(self, shift: u32) -> Self {
        if shift >= self.bits || shift >= 256 {
            return Self::zero(self.bits);
        }
        let ws = (shift / 64) as usize;
        let bs = shift % 64;
        let mut out = [0u64; 4];
        for i in ws..4 {
            out[i] = self.words[i - ws] << bs;
            if bs != 0 && i > ws {
                out[i] |= self.words[i - ws - 1] >> (64 - bs);
            }
        }
        let mut r = Self {
            words: out,
            bits: self.bits,
        };
        r.mask_in_place();
        r
    }

    pub fn lshr_u32(self, shift: u32) -> Self {
        if shift >= self.bits || shift >= 256 {
            return Self::zero(self.bits);
        }
        let ws = (shift / 64) as usize;
        let bs = shift % 64;
        let mut out = [0u64; 4];
        for i in 0..(4 - ws) {
            out[i] = self.words[i + ws] >> bs;
            if bs != 0 && i + ws + 1 < 4 {
                out[i] |= self.words[i + ws + 1] << (64 - bs);
            }
        }
        let mut r = Self {
            words: out,
            bits: self.bits,
        };
        r.mask_in_place();
        r
    }

    pub fn ashr_u32(self, shift: u32) -> Self {
        if !self.sign_bit() {
            return self.lshr_u32(shift);
        }
        if shift >= self.bits {
            return Self::all_ones(self.bits);
        }
        let shifted = self.lshr_u32(shift);
        let fill = Self::all_ones(self.bits).shl_u32(self.bits - shift);
        shifted.or(fill)
    }

    fn shift_amount(rhs: Self) -> u32 {
        if rhs.words[1] != 0 || rhs.words[2] != 0 || rhs.words[3] != 0 || rhs.words[0] >= 256 {
            256
        } else {
            rhs.words[0] as u32
        }
    }

    pub fn shl(self, rhs: Self) -> Self {
        self.shl_u32(Self::shift_amount(rhs))
    }

    pub fn lshr(self, rhs: Self) -> Self {
        self.lshr_u32(Self::shift_amount(rhs))
    }

    pub fn ashr(self, rhs: Self) -> Self {
        self.ashr_u32(Self::shift_amount(rhs))
    }

    pub fn cmp_u(self, rhs: Self) -> std::cmp::Ordering {
        for i in (0..4).rev() {
            match self.words[i].cmp(&rhs.words[i]) {
                std::cmp::Ordering::Equal => {}
                ord => return ord,
            }
        }
        std::cmp::Ordering::Equal
    }

    pub fn cmp_s(self, rhs: Self) -> std::cmp::Ordering {
        match (self.sign_bit(), rhs.sign_bit()) {
            (true, false) => std::cmp::Ordering::Less,
            (false, true) => std::cmp::Ordering::Greater,
            _ => self.cmp_u(rhs),
        }
    }

    pub fn udiv_rem(self, rhs: Self) -> (Self, Self) {
        if rhs.is_zero() {
            return (Self::all_ones(self.bits), self);
        }
        if self.bits <= 128 {
            let a = self.to_u128();
            let b = rhs.to_u128();
            return (Self::from_u128(a / b, self.bits), Self::from_u128(a % b, self.bits));
        }
        let mut q = Self::zero(self.bits);
        let mut r = Self::zero(self.bits);
        for i in (0..self.bits).rev() {
            r = r.shl_u32(1);
            if self.bit(i) {
                r.words[0] |= 1;
            }
            if r.cmp_u(rhs) != std::cmp::Ordering::Less {
                r = r.sub(rhs);
                q.set_bit(i);
            }
        }
        (q, r)
    }

    pub fn sdiv_rem(self, rhs: Self) -> (Self, Self) {
        if rhs.is_zero() {
            let q = if self.sign_bit() {
                Self::one(self.bits)
            } else {
                Self::all_ones(self.bits)
            };
            return (q, self);
        }
        let neg_a = self.sign_bit();
        let neg_b = rhs.sign_bit();
        let abs_a = if neg_a { self.neg() } else { self };
        let abs_b = if neg_b { rhs.neg() } else { rhs };
        let (uq, ur) = abs_a.udiv_rem(abs_b);
        let q = if neg_a ^ neg_b { uq.neg() } else { uq };
        let r = if neg_a { ur.neg() } else { ur };
        (q, r)
    }

    pub fn extract(self, hi: u32, lo: u32) -> Self {
        let width = hi - lo + 1;
        let shifted = self.lshr_u32(lo);
        let mut r = Self {
            words: shifted.words,
            bits: width,
        };
        r.mask_in_place();
        r
    }

    pub fn concat(self, low: Self) -> Self {
        let total = self.bits + low.bits;
        let hi = Self {
            words: self.words,
            bits: total,
        }
        .shl_u32(low.bits);
        let lo = Self {
            words: low.words,
            bits: total,
        };
        hi.or(lo)
    }

    pub fn zext(self, add: u32) -> Self {
        Self {
            words: self.words,
            bits: self.bits + add,
        }
    }

    pub fn sext(self, add: u32) -> Self {
        let total = self.bits + add;
        if !self.sign_bit() || add == 0 {
            return Self {
                words: self.words,
                bits: total,
            };
        }
        let fill = Self::all_ones(total).shl_u32(self.bits);
        Self {
            words: self.words,
            bits: total,
        }
        .or(fill)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum BvBinOp {
    Add,
    Sub,
    Mul,
    Udiv,
    Urem,
    Sdiv,
    Srem,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum CmpOp {
    Eq,
    Distinct,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Node {
    BoolConst(bool),
    BvConst(Bv),
    Var { idx: usize, bits: u32 },
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    BvNot(usize, u32),
    BvNeg(usize, u32),
    BvBin(BvBinOp, usize, usize, u32),
    Extract(usize, u32, u32),
    Concat(usize, usize, u32),
    Zext(usize, u32, u32),
    Sext(usize, u32, u32),
    Cmp(CmpOp, usize, usize),
    Ite(usize, usize, usize, u32),
    BoolIte(usize, usize, usize),
}

struct Dag {
    nodes: Vec<Node>,
    intern: HashMap<Node, usize>,
    vars: Vec<(String, u32)>,
    var_by_name: HashMap<String, usize>,
    defs: HashMap<String, usize>,
    asserts: Vec<usize>,
}

impl Dag {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            intern: HashMap::new(),
            vars: Vec::new(),
            var_by_name: HashMap::new(),
            defs: HashMap::new(),
            asserts: Vec::new(),
        }
    }

    fn bits_of(&self, id: usize) -> u32 {
        match self.nodes[id] {
            Node::BvConst(bv) => bv.bits,
            Node::Var { bits, .. } => bits,
            Node::BvNot(_, b)
            | Node::BvNeg(_, b)
            | Node::BvBin(_, _, _, b)
            | Node::Concat(_, _, b)
            | Node::Zext(_, _, b)
            | Node::Sext(_, _, b)
            | Node::Ite(_, _, _, b) => b,
            Node::Extract(_, hi, lo) => hi - lo + 1,
            _ => 0,
        }
    }

    fn is_bool(&self, id: usize) -> bool {
        matches!(
            self.nodes[id],
            Node::BoolConst(_) | Node::Not(_) | Node::And(_, _) | Node::Or(_, _) | Node::Cmp(_, _, _) | Node::BoolIte(_, _, _)
        )
    }

    fn push(&mut self, node: Node) -> usize {
        if let Some(&id) = self.intern.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node.clone());
        self.intern.insert(node, id);
        id
    }

    fn bool_const(&mut self, v: bool) -> usize {
        self.push(Node::BoolConst(v))
    }

    fn bv_const(&mut self, v: Bv) -> usize {
        self.push(Node::BvConst(v))
    }

    fn mk_not(&mut self, a: usize) -> usize {
        match self.nodes[a] {
            Node::BoolConst(v) => self.bool_const(!v),
            Node::Not(x) => x,
            Node::Cmp(op, x, y) => {
                let inv = match op {
                    CmpOp::Eq => CmpOp::Distinct,
                    CmpOp::Distinct => CmpOp::Eq,
                    CmpOp::Ult => CmpOp::Uge,
                    CmpOp::Ule => CmpOp::Ugt,
                    CmpOp::Ugt => CmpOp::Ule,
                    CmpOp::Uge => CmpOp::Ult,
                    CmpOp::Slt => CmpOp::Sge,
                    CmpOp::Sle => CmpOp::Sgt,
                    CmpOp::Sgt => CmpOp::Sle,
                    CmpOp::Sge => CmpOp::Slt,
                };
                self.mk_cmp(inv, x, y)
            }
            _ => self.push(Node::Not(a)),
        }
    }

    fn mk_and(&mut self, a: usize, b: usize) -> usize {
        if a == b {
            return a;
        }
        match (&self.nodes[a], &self.nodes[b]) {
            (Node::BoolConst(false), _) | (_, Node::BoolConst(false)) => self.bool_const(false),
            (Node::BoolConst(true), _) => b,
            (_, Node::BoolConst(true)) => a,
            _ => {
                let (x, y) = if a < b { (a, b) } else { (b, a) };
                self.push(Node::And(x, y))
            }
        }
    }

    fn mk_or(&mut self, a: usize, b: usize) -> usize {
        if a == b {
            return a;
        }
        match (&self.nodes[a], &self.nodes[b]) {
            (Node::BoolConst(true), _) | (_, Node::BoolConst(true)) => self.bool_const(true),
            (Node::BoolConst(false), _) => b,
            (_, Node::BoolConst(false)) => a,
            _ => {
                let (x, y) = if a < b { (a, b) } else { (b, a) };
                self.push(Node::Or(x, y))
            }
        }
    }

    fn mk_bvnot(&mut self, a: usize) -> usize {
        match self.nodes[a] {
            Node::BvConst(v) => self.bv_const(v.not()),
            Node::BvNot(x, _) => x,
            _ => {
                let b = self.bits_of(a);
                self.push(Node::BvNot(a, b))
            }
        }
    }

    fn mk_bvneg(&mut self, a: usize) -> usize {
        match self.nodes[a] {
            Node::BvConst(v) => self.bv_const(v.neg()),
            Node::BvNeg(x, _) => x,
            _ => {
                let b = self.bits_of(a);
                self.push(Node::BvNeg(a, b))
            }
        }
    }

    fn mk_bvbin(&mut self, op: BvBinOp, mut a: usize, mut b: usize) -> usize {
        let bits = self.bits_of(a);
        if matches!(op, BvBinOp::Add | BvBinOp::Mul | BvBinOp::And | BvBinOp::Or | BvBinOp::Xor) && a > b {
            std::mem::swap(&mut a, &mut b);
        }
        if let (Node::BvConst(va), Node::BvConst(vb)) = (&self.nodes[a], &self.nodes[b]) {
            let va = *va;
            let vb = *vb;
            let res = match op {
                BvBinOp::Add => va.add(vb),
                BvBinOp::Sub => va.sub(vb),
                BvBinOp::Mul => va.mul(vb),
                BvBinOp::Udiv => va.udiv_rem(vb).0,
                BvBinOp::Urem => va.udiv_rem(vb).1,
                BvBinOp::Sdiv => va.sdiv_rem(vb).0,
                BvBinOp::Srem => va.sdiv_rem(vb).1,
                BvBinOp::And => va.and(vb),
                BvBinOp::Or => va.or(vb),
                BvBinOp::Xor => va.xor(vb),
                BvBinOp::Shl => va.shl(vb),
                BvBinOp::Lshr => va.lshr(vb),
                BvBinOp::Ashr => va.ashr(vb),
            };
            return self.bv_const(res);
        }
        let (a, b) = if matches!(op, BvBinOp::Add | BvBinOp::Mul | BvBinOp::And | BvBinOp::Or | BvBinOp::Xor) && a > b {
            (b, a)
        } else {
            (a, b)
        };
        if a == b {
            match op {
                BvBinOp::Sub | BvBinOp::Xor => return self.bv_const(Bv::zero(bits)),
                BvBinOp::And | BvBinOp::Or => return a,
                _ => {}
            }
        }
        let pow2_shift = |v: Bv| -> Option<u32> {
            let mut found = None;
            for k in 0..v.bits {
                if v.bit(k) {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(k);
                }
            }
            found
        };
        if let Node::BvConst(vb) = self.nodes[b] {
            match op {
                BvBinOp::Add | BvBinOp::Sub | BvBinOp::Or | BvBinOp::Xor | BvBinOp::Shl | BvBinOp::Lshr | BvBinOp::Ashr if vb.is_zero() => {
                    return a;
                }
                BvBinOp::Mul | BvBinOp::And if vb.is_zero() => return self.bv_const(Bv::zero(bits)),
                BvBinOp::Mul | BvBinOp::Udiv if vb == Bv::one(bits) => return a,
                BvBinOp::Urem if vb == Bv::one(bits) => return self.bv_const(Bv::zero(bits)),
                BvBinOp::Mul if pow2_shift(vb).is_some() => {
                    let sh = self.bv_const(Bv::from_u128(u128::from(pow2_shift(vb).unwrap()), bits));
                    return self.mk_bvbin(BvBinOp::Shl, a, sh);
                }
                BvBinOp::Udiv if pow2_shift(vb).is_some() => {
                    let sh = self.bv_const(Bv::from_u128(u128::from(pow2_shift(vb).unwrap()), bits));
                    return self.mk_bvbin(BvBinOp::Lshr, a, sh);
                }
                BvBinOp::Urem if pow2_shift(vb).is_some() => {
                    let mask = self.bv_const(vb.sub(Bv::one(bits)));
                    return self.mk_bvbin(BvBinOp::And, a, mask);
                }
                BvBinOp::And if vb == Bv::all_ones(bits) => return a,
                BvBinOp::Or if vb == Bv::all_ones(bits) => return self.bv_const(Bv::all_ones(bits)),
                _ => {}
            }
        }
        if let Node::BvConst(va) = self.nodes[a] {
            match op {
                BvBinOp::Add | BvBinOp::Or | BvBinOp::Xor if va.is_zero() => return b,
                BvBinOp::Mul | BvBinOp::And if va.is_zero() => return self.bv_const(Bv::zero(bits)),
                BvBinOp::Mul if va == Bv::one(bits) => return b,
                BvBinOp::Mul if pow2_shift(va).is_some() => {
                    let sh = self.bv_const(Bv::from_u128(u128::from(pow2_shift(va).unwrap()), bits));
                    return self.mk_bvbin(BvBinOp::Shl, b, sh);
                }
                BvBinOp::And if va == Bv::all_ones(bits) => return b,
                BvBinOp::Or if va == Bv::all_ones(bits) => return self.bv_const(Bv::all_ones(bits)),
                BvBinOp::Sub if va.is_zero() => return self.mk_bvneg(b),
                _ => {}
            }
        }
        self.push(Node::BvBin(op, a, b, bits))
    }

    fn mk_extract(&mut self, a: usize, hi: u32, lo: u32) -> usize {
        if let Node::BvConst(v) = self.nodes[a] {
            return self.bv_const(v.extract(hi, lo));
        }
        let ab = self.bits_of(a);
        if lo == 0 && hi + 1 == ab {
            return a;
        }
        self.push(Node::Extract(a, hi, lo))
    }

    fn mk_concat(&mut self, hi: usize, lo: usize) -> usize {
        if let (Node::BvConst(vh), Node::BvConst(vl)) = (&self.nodes[hi], &self.nodes[lo]) {
            let vh = *vh;
            let vl = *vl;
            return self.bv_const(vh.concat(vl));
        }
        let bits = self.bits_of(hi) + self.bits_of(lo);
        self.push(Node::Concat(hi, lo, bits))
    }

    fn mk_zext(&mut self, a: usize, add: u32) -> usize {
        if add == 0 {
            return a;
        }
        if let Node::BvConst(v) = self.nodes[a] {
            return self.bv_const(v.zext(add));
        }
        let bits = self.bits_of(a) + add;
        self.push(Node::Zext(a, add, bits))
    }

    fn mk_sext(&mut self, a: usize, add: u32) -> usize {
        if add == 0 {
            return a;
        }
        if let Node::BvConst(v) = self.nodes[a] {
            return self.bv_const(v.sext(add));
        }
        let bits = self.bits_of(a) + add;
        self.push(Node::Sext(a, add, bits))
    }

    fn mk_cmp(&mut self, op: CmpOp, a: usize, b: usize) -> usize {
        let (a, b) = if matches!(op, CmpOp::Eq | CmpOp::Distinct) && a > b {
            (b, a)
        } else {
            (a, b)
        };
        if a == b {
            let res = matches!(op, CmpOp::Eq | CmpOp::Ule | CmpOp::Uge | CmpOp::Sle | CmpOp::Sge);
            return self.bool_const(res);
        }
        if let (Node::BvConst(va), Node::BvConst(vb)) = (&self.nodes[a], &self.nodes[b]) {
            let va = *va;
            let vb = *vb;
            let res = match op {
                CmpOp::Eq => va == vb,
                CmpOp::Distinct => va != vb,
                CmpOp::Ult => va.cmp_u(vb) == std::cmp::Ordering::Less,
                CmpOp::Ule => va.cmp_u(vb) != std::cmp::Ordering::Greater,
                CmpOp::Ugt => va.cmp_u(vb) == std::cmp::Ordering::Greater,
                CmpOp::Uge => va.cmp_u(vb) != std::cmp::Ordering::Less,
                CmpOp::Slt => va.cmp_s(vb) == std::cmp::Ordering::Less,
                CmpOp::Sle => va.cmp_s(vb) != std::cmp::Ordering::Greater,
                CmpOp::Sgt => va.cmp_s(vb) == std::cmp::Ordering::Greater,
                CmpOp::Sge => va.cmp_s(vb) != std::cmp::Ordering::Less,
            };
            return self.bool_const(res);
        }
        if let (Node::BoolConst(va), Node::BoolConst(vb)) = (&self.nodes[a], &self.nodes[b]) {
            let res = match op {
                CmpOp::Eq => *va == *vb,
                CmpOp::Distinct => *va != *vb,
                _ => false,
            };
            return self.bool_const(res);
        }
        self.push(Node::Cmp(op, a, b))
    }

    fn mk_ite(&mut self, c: usize, t: usize, f: usize) -> usize {
        if t == f {
            return t;
        }
        if let Node::BoolConst(v) = self.nodes[c] {
            return if v { t } else { f };
        }
        if self.is_bool(t) {
            self.push(Node::BoolIte(c, t, f))
        } else {
            let b = self.bits_of(t);
            self.push(Node::Ite(c, t, f, b))
        }
    }

    fn eval_all(&self, env: &[Bv], bvs: &mut [Bv], bools: &mut [bool]) -> bool {
        for (i, node) in self.nodes.iter().enumerate() {
            match *node {
                Node::BoolConst(v) => bools[i] = v,
                Node::BvConst(v) => bvs[i] = v,
                Node::Var { idx, .. } => bvs[i] = env[idx],
                Node::Not(a) => bools[i] = !bools[a],
                Node::And(a, b) => bools[i] = bools[a] && bools[b],
                Node::Or(a, b) => bools[i] = bools[a] || bools[b],
                Node::BvNot(a, _) => bvs[i] = bvs[a].not(),
                Node::BvNeg(a, _) => bvs[i] = bvs[a].neg(),
                Node::BvBin(op, a, b, _) => {
                    let (va, vb) = (bvs[a], bvs[b]);
                    bvs[i] = match op {
                        BvBinOp::Add => va.add(vb),
                        BvBinOp::Sub => va.sub(vb),
                        BvBinOp::Mul => va.mul(vb),
                        BvBinOp::Udiv => va.udiv_rem(vb).0,
                        BvBinOp::Urem => va.udiv_rem(vb).1,
                        BvBinOp::Sdiv => va.sdiv_rem(vb).0,
                        BvBinOp::Srem => va.sdiv_rem(vb).1,
                        BvBinOp::And => va.and(vb),
                        BvBinOp::Or => va.or(vb),
                        BvBinOp::Xor => va.xor(vb),
                        BvBinOp::Shl => va.shl(vb),
                        BvBinOp::Lshr => va.lshr(vb),
                        BvBinOp::Ashr => va.ashr(vb),
                    };
                }
                Node::Extract(a, hi, lo) => bvs[i] = bvs[a].extract(hi, lo),
                Node::Concat(a, b, _) => bvs[i] = bvs[a].concat(bvs[b]),
                Node::Zext(a, add, _) => bvs[i] = bvs[a].zext(add),
                Node::Sext(a, add, _) => bvs[i] = bvs[a].sext(add),
                Node::Cmp(op, a, b) => {
                    if self.is_bool(a) {
                        bools[i] = match op {
                            CmpOp::Eq => bools[a] == bools[b],
                            CmpOp::Distinct => bools[a] != bools[b],
                            _ => false,
                        };
                    } else {
                        let (va, vb) = (bvs[a], bvs[b]);
                        bools[i] = match op {
                            CmpOp::Eq => va == vb,
                            CmpOp::Distinct => va != vb,
                            CmpOp::Ult => va.cmp_u(vb) == std::cmp::Ordering::Less,
                            CmpOp::Ule => va.cmp_u(vb) != std::cmp::Ordering::Greater,
                            CmpOp::Ugt => va.cmp_u(vb) == std::cmp::Ordering::Greater,
                            CmpOp::Uge => va.cmp_u(vb) != std::cmp::Ordering::Less,
                            CmpOp::Slt => va.cmp_s(vb) == std::cmp::Ordering::Less,
                            CmpOp::Sle => va.cmp_s(vb) != std::cmp::Ordering::Greater,
                            CmpOp::Sgt => va.cmp_s(vb) == std::cmp::Ordering::Greater,
                            CmpOp::Sge => va.cmp_s(vb) != std::cmp::Ordering::Less,
                        };
                    }
                }
                Node::Ite(c, t, f, _) => bvs[i] = if bools[c] { bvs[t] } else { bvs[f] },
                Node::BoolIte(c, t, f) => bools[i] = if bools[c] { bools[t] } else { bools[f] },
            }
        }
        self.asserts.iter().all(|&a| bools[a])
    }
}

enum Sexp<'a> {
    Atom(&'a str),
    List(Vec<Sexp<'a>>),
}

fn tokenize(text: &str) -> Vec<&str> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
        } else if b == b';' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if b == b'(' || b == b')' {
            out.push(&text[i..i + 1]);
            i += 1;
        } else {
            let start = i;
            while i < bytes.len() && !bytes[i].is_ascii_whitespace() && bytes[i] != b'(' && bytes[i] != b')' && bytes[i] != b';' {
                i += 1;
            }
            out.push(&text[start..i]);
        }
    }
    out
}

fn parse_sexp<'a>(tokens: &[&'a str], pos: &mut usize) -> Result<Sexp<'a>, String> {
    let tok = *tokens.get(*pos).ok_or_else(|| "unexpected eof".to_string())?;
    *pos += 1;
    if tok == "(" {
        let mut items = Vec::new();
        while *pos < tokens.len() && tokens[*pos] != ")" {
            items.push(parse_sexp(tokens, pos)?);
        }
        if *pos >= tokens.len() || tokens[*pos] != ")" {
            return Err("unclosed paren".to_string());
        }
        *pos += 1;
        Ok(Sexp::List(items))
    } else if tok == ")" {
        Err("unexpected )".to_string())
    } else {
        Ok(Sexp::Atom(tok))
    }
}

fn parse_sort(sexp: &Sexp<'_>) -> Result<u32, String> {
    match sexp {
        Sexp::Atom("Bool") => Ok(0),
        Sexp::List(items) if items.len() == 3 => {
            if let (Sexp::Atom("_"), Sexp::Atom("BitVec"), Sexp::Atom(w)) = (&items[0], &items[1], &items[2]) {
                w.parse::<u32>().map_err(|_| format!("bad width {w}"))
            } else {
                Err("bad sort".to_string())
            }
        }
        _ => Err("unsupported sort".to_string()),
    }
}

fn parse_bv_decimal(digits: &str, bits: u32) -> Result<Bv, String> {
    if bits <= 128
        && let Ok(v) = digits.parse::<u128>()
    {
        return Ok(Bv::from_u128(v, bits));
    }
    let ten = Bv::from_u128(10, bits);
    let mut acc = Bv::zero(bits);
    for ch in digits.bytes() {
        if !ch.is_ascii_digit() {
            return Err(format!("bad bv literal {digits}"));
        }
        acc = acc.mul(ten).add(Bv::from_u128(u128::from(ch - b'0'), bits));
    }
    Ok(acc)
}

fn build_expr(dag: &mut Dag, sexp: &Sexp<'_>) -> Result<usize, String> {
    match sexp {
        Sexp::Atom("true") => Ok(dag.bool_const(true)),
        Sexp::Atom("false") => Ok(dag.bool_const(false)),
        Sexp::Atom(s) => {
            if let Some(bits_str) = s.strip_prefix("#b") {
                let bits = bits_str.len() as u32;
                let mut bv = Bv::zero(bits);
                for (i, ch) in bits_str.bytes().rev().enumerate() {
                    if ch == b'1' {
                        bv.set_bit(i as u32);
                    }
                }
                return Ok(dag.bv_const(bv));
            }
            if let Some(hex_str) = s.strip_prefix("#x") {
                let bits = (hex_str.len() * 4) as u32;
                let mut bv = Bv::zero(bits);
                for (i, ch) in hex_str.bytes().rev().enumerate() {
                    let nib = match ch {
                        b'0'..=b'9' => ch - b'0',
                        b'a'..=b'f' => ch - b'a' + 10,
                        b'A'..=b'F' => ch - b'A' + 10,
                        _ => return Err(format!("bad hex {s}")),
                    };
                    for k in 0..4 {
                        if ((nib >> k) & 1) != 0 {
                            bv.set_bit((i * 4 + k) as u32);
                        }
                    }
                }
                return Ok(dag.bv_const(bv));
            }
            if let Some(&id) = dag.defs.get(*s) {
                return Ok(id);
            }
            if let Some(&vidx) = dag.var_by_name.get(*s) {
                let bits = dag.vars[vidx].1;
                return Ok(dag.push(Node::Var { idx: vidx, bits }));
            }
            Err(format!("unknown symbol {s}"))
        }
        Sexp::List(items) if !items.is_empty() => match &items[0] {
            Sexp::Atom("_") if items.len() == 3 => {
                if let (Sexp::Atom(bv_tok), Sexp::Atom(w_tok)) = (&items[1], &items[2])
                    && let Some(digits) = bv_tok.strip_prefix("bv")
                {
                    let bits = w_tok.parse::<u32>().map_err(|_| format!("bad width {w_tok}"))?;
                    let bv = parse_bv_decimal(digits, bits)?;
                    return Ok(dag.bv_const(bv));
                }
                Err("unsupported indexed literal".to_string())
            }
            Sexp::List(head) if head.len() >= 3 => {
                if let Sexp::Atom("_") = &head[0] {
                    match (&head[1], head.len()) {
                        (Sexp::Atom("extract"), 4) if items.len() == 2 => {
                            let (Sexp::Atom(hi_s), Sexp::Atom(lo_s)) = (&head[2], &head[3]) else {
                                return Err("bad extract".to_string());
                            };
                            let hi = hi_s.parse::<u32>().map_err(|_| "bad hi")?;
                            let lo = lo_s.parse::<u32>().map_err(|_| "bad lo")?;
                            let arg = build_expr(dag, &items[1])?;
                            return Ok(dag.mk_extract(arg, hi, lo));
                        }
                        (Sexp::Atom("zero_extend"), 3) if items.len() == 2 => {
                            let Sexp::Atom(k_s) = &head[2] else {
                                return Err("bad zext".to_string());
                            };
                            let k = k_s.parse::<u32>().map_err(|_| "bad k")?;
                            let arg = build_expr(dag, &items[1])?;
                            return Ok(dag.mk_zext(arg, k));
                        }
                        (Sexp::Atom("sign_extend"), 3) if items.len() == 2 => {
                            let Sexp::Atom(k_s) = &head[2] else {
                                return Err("bad sext".to_string());
                            };
                            let k = k_s.parse::<u32>().map_err(|_| "bad k")?;
                            let arg = build_expr(dag, &items[1])?;
                            return Ok(dag.mk_sext(arg, k));
                        }
                        _ => {}
                    }
                }
                Err("unsupported indexed op".to_string())
            }
            Sexp::Atom(op) => {
                let args: Vec<usize> = items[1..].iter().map(|it| build_expr(dag, it)).collect::<Result<_, _>>()?;
                match (*op, args.len()) {
                    ("not", 1) => Ok(dag.mk_not(args[0])),
                    ("and", n) if n >= 1 => {
                        let mut acc = args[0];
                        for &a in &args[1..] {
                            acc = dag.mk_and(acc, a);
                        }
                        Ok(acc)
                    }
                    ("or", n) if n >= 1 => {
                        let mut acc = args[0];
                        for &a in &args[1..] {
                            acc = dag.mk_or(acc, a);
                        }
                        Ok(acc)
                    }
                    ("bvnot", 1) => Ok(dag.mk_bvnot(args[0])),
                    ("bvneg", 1) => Ok(dag.mk_bvneg(args[0])),
                    ("bvadd", n) if n >= 2 => {
                        let mut acc = args[0];
                        for &a in &args[1..] {
                            acc = dag.mk_bvbin(BvBinOp::Add, acc, a);
                        }
                        Ok(acc)
                    }
                    ("bvsub", 2) => Ok(dag.mk_bvbin(BvBinOp::Sub, args[0], args[1])),
                    ("bvmul", n) if n >= 2 => {
                        let mut acc = args[0];
                        for &a in &args[1..] {
                            acc = dag.mk_bvbin(BvBinOp::Mul, acc, a);
                        }
                        Ok(acc)
                    }
                    ("bvudiv", 2) => Ok(dag.mk_bvbin(BvBinOp::Udiv, args[0], args[1])),
                    ("bvurem", 2) => Ok(dag.mk_bvbin(BvBinOp::Urem, args[0], args[1])),
                    ("bvsdiv", 2) => Ok(dag.mk_bvbin(BvBinOp::Sdiv, args[0], args[1])),
                    ("bvsrem", 2) => Ok(dag.mk_bvbin(BvBinOp::Srem, args[0], args[1])),
                    ("bvand", n) if n >= 2 => {
                        let mut acc = args[0];
                        for &a in &args[1..] {
                            acc = dag.mk_bvbin(BvBinOp::And, acc, a);
                        }
                        Ok(acc)
                    }
                    ("bvor", n) if n >= 2 => {
                        let mut acc = args[0];
                        for &a in &args[1..] {
                            acc = dag.mk_bvbin(BvBinOp::Or, acc, a);
                        }
                        Ok(acc)
                    }
                    ("bvxor", n) if n >= 2 => {
                        let mut acc = args[0];
                        for &a in &args[1..] {
                            acc = dag.mk_bvbin(BvBinOp::Xor, acc, a);
                        }
                        Ok(acc)
                    }
                    ("bvshl", 2) => Ok(dag.mk_bvbin(BvBinOp::Shl, args[0], args[1])),
                    ("bvlshr", 2) => Ok(dag.mk_bvbin(BvBinOp::Lshr, args[0], args[1])),
                    ("bvashr", 2) => Ok(dag.mk_bvbin(BvBinOp::Ashr, args[0], args[1])),
                    ("concat", n) if n >= 2 => {
                        let mut acc = args[0];
                        for &a in &args[1..] {
                            acc = dag.mk_concat(acc, a);
                        }
                        Ok(acc)
                    }
                    ("=", 2) => Ok(dag.mk_cmp(CmpOp::Eq, args[0], args[1])),
                    ("distinct", 2) => Ok(dag.mk_cmp(CmpOp::Distinct, args[0], args[1])),
                    ("bvult", 2) => Ok(dag.mk_cmp(CmpOp::Ult, args[0], args[1])),
                    ("bvule", 2) => Ok(dag.mk_cmp(CmpOp::Ule, args[0], args[1])),
                    ("bvugt", 2) => Ok(dag.mk_cmp(CmpOp::Ugt, args[0], args[1])),
                    ("bvuge", 2) => Ok(dag.mk_cmp(CmpOp::Uge, args[0], args[1])),
                    ("bvslt", 2) => Ok(dag.mk_cmp(CmpOp::Slt, args[0], args[1])),
                    ("bvsle", 2) => Ok(dag.mk_cmp(CmpOp::Sle, args[0], args[1])),
                    ("bvsgt", 2) => Ok(dag.mk_cmp(CmpOp::Sgt, args[0], args[1])),
                    ("bvsge", 2) => Ok(dag.mk_cmp(CmpOp::Sge, args[0], args[1])),
                    ("ite", 3) => Ok(dag.mk_ite(args[0], args[1], args[2])),
                    _ => Err(format!("unsupported op {op}")),
                }
            }
            _ => Err("bad list head".to_string()),
        },
        _ => Err("empty sexp".to_string()),
    }
}

fn parse_query(body: &str) -> Result<Dag, String> {
    let tokens = tokenize(body);
    let mut pos = 0;
    let mut dag = Dag::new();
    while pos < tokens.len() {
        let sexp = parse_sexp(&tokens, &mut pos)?;
        let Sexp::List(items) = sexp else {
            return Err("top-level atom".to_string());
        };
        if items.is_empty() {
            continue;
        }
        let Sexp::Atom(cmd) = items[0] else {
            return Err("bad command".to_string());
        };
        match cmd {
            "declare-const" if items.len() == 3 => {
                let Sexp::Atom(name) = items[1] else {
                    return Err("bad var name".to_string());
                };
                let bits = parse_sort(&items[2])?;
                let idx = dag.vars.len();
                dag.vars.push((name.to_string(), bits));
                dag.var_by_name.insert(name.to_string(), idx);
            }
            "define-fun" if items.len() == 5 => {
                let Sexp::Atom(name) = items[1] else {
                    return Err("bad fun name".to_string());
                };
                let expr = build_expr(&mut dag, &items[4])?;
                dag.defs.insert(name.to_string(), expr);
            }
            "assert" if items.len() == 2 => {
                let expr = build_expr(&mut dag, &items[1])?;
                dag.asserts.push(expr);
            }
            "set-logic" | "set-option" | "check-sat" | "get-value" => {}
            other => return Err(format!("unsupported cmd {other}")),
        }
    }
    Ok(dag)
}

type Monomial = Vec<(usize, u32)>;

#[derive(Clone)]
struct Poly {
    bits: u32,
    terms: BTreeMap<Monomial, Bv>,
}

impl Poly {
    fn from_const(c: Bv) -> Self {
        let mut terms = BTreeMap::new();
        if !c.is_zero() {
            terms.insert(Vec::new(), c);
        }
        Self { bits: c.bits, terms }
    }

    fn from_var(idx: usize, bits: u32) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(vec![(idx, 1)], Bv::one(bits));
        Self { bits, terms }
    }

    fn add(&self, rhs: &Self) -> Option<Self> {
        let mut terms = self.terms.clone();
        for (m, &c) in &rhs.terms {
            let next = terms.get(m).copied().unwrap_or_else(|| Bv::zero(self.bits)).add(c);
            if next.is_zero() {
                terms.remove(m);
            } else {
                terms.insert(m.clone(), next);
            }
            if terms.len() > MAX_POLY_TERMS {
                return None;
            }
        }
        Some(Self { bits: self.bits, terms })
    }

    fn neg(&self) -> Self {
        let terms = self.terms.iter().map(|(m, &c)| (m.clone(), c.neg())).collect();
        Self { bits: self.bits, terms }
    }

    fn mul(&self, rhs: &Self) -> Option<Self> {
        let mut terms: BTreeMap<Monomial, Bv> = BTreeMap::new();
        for (ma, &ca) in &self.terms {
            for (mb, &cb) in &rhs.terms {
                let prod = ca.mul(cb);
                if prod.is_zero() {
                    continue;
                }
                let mut m = ma.clone();
                for &(v, e) in mb {
                    if let Some(entry) = m.iter_mut().find(|(mv, _)| *mv == v) {
                        entry.1 += e;
                    } else {
                        m.push((v, e));
                    }
                }
                m.sort_unstable();
                let next = terms.get(&m).copied().unwrap_or_else(|| Bv::zero(self.bits)).add(prod);
                if next.is_zero() {
                    terms.remove(&m);
                } else {
                    terms.insert(m, next);
                }
                if terms.len() > MAX_POLY_TERMS {
                    return None;
                }
            }
        }
        Some(Self { bits: self.bits, terms })
    }
}

fn to_poly(dag: &Dag, id: usize) -> Option<Poly> {
    match dag.nodes[id] {
        Node::BvConst(c) => Some(Poly::from_const(c)),
        Node::Var { idx, bits } => Some(Poly::from_var(idx, bits)),
        Node::BvNeg(a, _) => Some(to_poly(dag, a)?.neg()),
        Node::BvBin(BvBinOp::Add, a, b, _) => to_poly(dag, a)?.add(&to_poly(dag, b)?),
        Node::BvBin(BvBinOp::Sub, a, b, _) => to_poly(dag, a)?.add(&to_poly(dag, b)?.neg()),
        Node::BvBin(BvBinOp::Mul, a, b, _) => to_poly(dag, a)?.mul(&to_poly(dag, b)?),
        Node::BvBin(BvBinOp::Shl, a, b, bits) => {
            let Node::BvConst(s) = dag.nodes[b] else {
                return None;
            };
            let shift = Bv::shift_amount(s);
            let scale = Bv::one(bits).shl_u32(shift);
            to_poly(dag, a)?.mul(&Poly::from_const(scale))
        }
        _ => None,
    }
}

fn poly_falsifies(dag: &Dag, id: usize) -> bool {
    match dag.nodes[id] {
        Node::BoolConst(false) => true,
        Node::Cmp(CmpOp::Distinct, a, b) => {
            if a == b {
                return true;
            }
            if let (Some(pa), Some(pb)) = (to_poly(dag, a), to_poly(dag, b))
                && let Some(diff) = pa.add(&pb.neg())
                && diff.terms.is_empty()
            {
                return true;
            }
            false
        }
        Node::And(a, b) => poly_falsifies(dag, a) || poly_falsifies(dag, b),
        Node::Or(a, b) => poly_falsifies(dag, a) && poly_falsifies(dag, b),
        _ => false,
    }
}

fn try_poly_unsat(dag: &Dag) -> bool {
    dag.asserts.iter().any(|&a| poly_falsifies(dag, a))
}

#[derive(Clone, Copy)]
struct Range {
    umin: Bv,
    umax: Bv,
}

impl Range {
    fn full(bits: u32) -> Self {
        Self {
            umin: Bv::zero(bits),
            umax: Bv::all_ones(bits),
        }
    }

    fn point(v: Bv) -> Self {
        Self { umin: v, umax: v }
    }

    fn intersect(self, other: Self) -> Self {
        let umin = if self.umin.cmp_u(other.umin) == std::cmp::Ordering::Greater {
            self.umin
        } else {
            other.umin
        };
        let umax = if self.umax.cmp_u(other.umax) == std::cmp::Ordering::Less {
            self.umax
        } else {
            other.umax
        };
        Self { umin, umax }
    }

    fn empty(self) -> bool {
        self.umin.cmp_u(self.umax) == std::cmp::Ordering::Greater
    }
}

fn eval_range(dag: &Dag, var_ranges: &[Range]) -> Vec<Range> {
    let mut out = vec![Range::full(1); dag.nodes.len()];
    for (i, node) in dag.nodes.iter().enumerate() {
        out[i] = match *node {
            Node::BvConst(v) => Range::point(v),
            Node::Var { idx, .. } => var_ranges[idx],
            Node::Zext(a, add, _) => Range {
                umin: out[a].umin.zext(add),
                umax: out[a].umax.zext(add),
            },
            Node::Sext(a, add, bits) => {
                let ra = out[a];
                if !ra.umax.sign_bit() {
                    Range {
                        umin: ra.umin.zext(add),
                        umax: ra.umax.zext(add),
                    }
                } else if ra.umin.sign_bit() {
                    Range {
                        umin: ra.umin.sext(add),
                        umax: ra.umax.sext(add),
                    }
                } else {
                    Range::full(bits)
                }
            }
            Node::Extract(a, hi, lo) => {
                let width = hi - lo + 1;
                let ra = out[a];
                if lo == 0 && ra.umax.lshr_u32(width).is_zero() {
                    Range {
                        umin: ra.umin.extract(hi, lo),
                        umax: ra.umax.extract(hi, lo),
                    }
                } else {
                    Range::full(width)
                }
            }
            Node::BvBin(BvBinOp::Add, a, b, bits) => {
                let (ra, rb) = (out[a], out[b]);
                let lo = ra.umin.add(rb.umin);
                let hi = ra.umax.add(rb.umax);
                let no_wrap = hi.cmp_u(ra.umax) != std::cmp::Ordering::Less && lo.cmp_u(ra.umin) != std::cmp::Ordering::Less;
                if no_wrap { Range { umin: lo, umax: hi } } else { Range::full(bits) }
            }
            Node::BvBin(BvBinOp::Mul, a, b, bits) => {
                let (ra, rb) = (out[a], out[b]);
                if ra.umax.is_zero() || rb.umax.is_zero() {
                    Range::point(Bv::zero(bits))
                } else if bits <= 256 {
                    let max_val = Bv::all_ones(bits);
                    let (q, _) = max_val.udiv_rem(rb.umax);
                    if ra.umax.cmp_u(q) != std::cmp::Ordering::Greater {
                        Range {
                            umin: ra.umin.mul(rb.umin),
                            umax: ra.umax.mul(rb.umax),
                        }
                    } else {
                        Range::full(bits)
                    }
                } else {
                    Range::full(bits)
                }
            }
            Node::BvBin(BvBinOp::Shl, a, b, bits) => {
                if let Node::BvConst(s) = dag.nodes[b] {
                    let sh = Bv::shift_amount(s);
                    let ra = out[a];
                    if sh < bits && ra.umax.lshr_u32(bits - sh).is_zero() {
                        Range {
                            umin: ra.umin.shl_u32(sh),
                            umax: ra.umax.shl_u32(sh),
                        }
                    } else {
                        Range::full(bits)
                    }
                } else {
                    Range::full(bits)
                }
            }
            Node::BvBin(BvBinOp::Lshr, a, b, bits) => {
                if let Node::BvConst(s) = dag.nodes[b] {
                    let sh = Bv::shift_amount(s);
                    Range {
                        umin: out[a].umin.lshr_u32(sh),
                        umax: out[a].umax.lshr_u32(sh),
                    }
                } else {
                    Range::full(bits)
                }
            }
            Node::BvBin(BvBinOp::And, a, b, bits) => {
                let hi = if out[a].umax.cmp_u(out[b].umax) == std::cmp::Ordering::Less {
                    out[a].umax
                } else {
                    out[b].umax
                };
                Range {
                    umin: Bv::zero(bits),
                    umax: hi,
                }
            }
            Node::BvBin(BvBinOp::Urem, _, b, bits) => {
                let rb = out[b];
                if !rb.umax.is_zero() {
                    Range {
                        umin: Bv::zero(bits),
                        umax: rb.umax.sub(Bv::one(bits)),
                    }
                } else {
                    Range::full(bits)
                }
            }
            _ => Range::full(dag.bits_of(i)),
        };
    }
    out
}

fn unwrap_zext_var(dag: &Dag, id: usize) -> Option<usize> {
    match dag.nodes[id] {
        Node::Var { idx, .. } => Some(idx),
        Node::Zext(inner, _, _) => unwrap_zext_var(dag, inner),
        _ => None,
    }
}

fn const_of(dag: &Dag, id: usize) -> Option<Bv> {
    match dag.nodes[id] {
        Node::BvConst(c) => Some(c),
        _ => None,
    }
}

fn match_scaled_sum(dag: &Dag, id: usize) -> Option<(usize, Bv, usize, Bv)> {
    let Node::BvBin(BvBinOp::Add, lhs, rhs, bits) = dag.nodes[id] else {
        return None;
    };
    let extract_term = |node: usize| -> Option<(usize, Bv)> {
        if let Some(v) = unwrap_zext_var(dag, node) {
            return Some((v, Bv::one(bits)));
        }
        if let Node::BvBin(BvBinOp::Mul, a, b, _) = dag.nodes[node] {
            if let (Some(v), Some(c)) = (unwrap_zext_var(dag, a), const_of(dag, b)) {
                return Some((v, c));
            }
            if let (Some(c), Some(v)) = (const_of(dag, a), unwrap_zext_var(dag, b)) {
                return Some((v, c));
            }
        }
        None
    };
    let (v1, c1) = extract_term(lhs)?;
    let (v2, c2) = extract_term(rhs)?;
    Some((v1, c1, v2, c2))
}

fn try_interval_unsat(dag: &Dag) -> bool {
    let mut var_ranges: Vec<Range> = dag.vars.iter().map(|(_, b)| Range::full(*b)).collect();
    let mut linear_upper: Vec<(usize, Bv, usize, Bv, Bv)> = Vec::new();
    let mut linear_lower: Vec<(usize, Bv, usize, Bv, Bv)> = Vec::new();

    for &a in &dag.asserts {
        if let Node::Cmp(op, lhs, rhs) = dag.nodes[a] {
            if let (Some(v), Some(c)) = (unwrap_zext_var(dag, lhs), const_of(dag, rhs)) {
                let vb = dag.vars[v].1;
                let c_narrow = if c.bits > vb {
                    if !c.lshr_u32(vb).is_zero() {
                        match op {
                            CmpOp::Ult | CmpOp::Ule => continue,
                            CmpOp::Ugt | CmpOp::Uge | CmpOp::Eq => return true,
                            _ => continue,
                        }
                    } else {
                        c.extract(vb - 1, 0)
                    }
                } else {
                    c
                };
                match op {
                    CmpOp::Ult => {
                        if c_narrow.is_zero() {
                            return true;
                        }
                        var_ranges[v] = var_ranges[v].intersect(Range {
                            umin: Bv::zero(vb),
                            umax: c_narrow.sub(Bv::one(vb)),
                        });
                    }
                    CmpOp::Ule => {
                        var_ranges[v] = var_ranges[v].intersect(Range {
                            umin: Bv::zero(vb),
                            umax: c_narrow,
                        });
                    }
                    CmpOp::Uge => {
                        var_ranges[v] = var_ranges[v].intersect(Range {
                            umin: c_narrow,
                            umax: Bv::all_ones(vb),
                        });
                    }
                    CmpOp::Ugt => {
                        if c_narrow == Bv::all_ones(vb) {
                            return true;
                        }
                        var_ranges[v] = var_ranges[v].intersect(Range {
                            umin: c_narrow.add(Bv::one(vb)),
                            umax: Bv::all_ones(vb),
                        });
                    }
                    CmpOp::Slt if c_narrow.is_zero() => {
                        var_ranges[v] = var_ranges[v].intersect(Range {
                            umin: Bv::one(vb).shl_u32(vb - 1),
                            umax: Bv::all_ones(vb),
                        });
                    }
                    CmpOp::Sge if c_narrow.is_zero() => {
                        var_ranges[v] = var_ranges[v].intersect(Range {
                            umin: Bv::zero(vb),
                            umax: Bv::all_ones(vb).lshr_u32(1),
                        });
                    }
                    _ => {}
                }
            } else if let (Some(c), Some(v)) = (const_of(dag, lhs), unwrap_zext_var(dag, rhs)) {
                let vb = dag.vars[v].1;
                let c_narrow = if c.bits > vb {
                    if !c.lshr_u32(vb).is_zero() {
                        continue;
                    }
                    c.extract(vb - 1, 0)
                } else {
                    c
                };
                match op {
                    CmpOp::Sle if c_narrow.is_zero() => {
                        var_ranges[v] = var_ranges[v].intersect(Range {
                            umin: Bv::zero(vb),
                            umax: Bv::all_ones(vb).lshr_u32(1),
                        });
                    }
                    CmpOp::Ule => {
                        var_ranges[v] = var_ranges[v].intersect(Range {
                            umin: c_narrow,
                            umax: Bv::all_ones(vb),
                        });
                    }
                    CmpOp::Ult => {
                        if c_narrow == Bv::all_ones(vb) {
                            return true;
                        }
                        var_ranges[v] = var_ranges[v].intersect(Range {
                            umin: c_narrow.add(Bv::one(vb)),
                            umax: Bv::all_ones(vb),
                        });
                    }
                    _ => {}
                }
            } else if op == CmpOp::Ule
                && let (Some((v1, c1, v2, c2)), Some(lim)) = (match_scaled_sum(dag, lhs), const_of(dag, rhs))
            {
                linear_upper.push((v1, c1, v2, c2, lim));
                let bits = lim.bits;
                let max_v1 = Bv::all_ones(dag.vars[v1].1).zext(bits - dag.vars[v1].1);
                let max_v2 = Bv::all_ones(dag.vars[v2].1).zext(bits - dag.vars[v2].1);
                let no_ov_1 = c1.is_zero() || max_v1.cmp_u(Bv::all_ones(bits).udiv_rem(c1).0) != std::cmp::Ordering::Greater;
                let no_ov_2 = c2.is_zero() || max_v2.cmp_u(Bv::all_ones(bits).udiv_rem(c2).0) != std::cmp::Ordering::Greater;
                if no_ov_1 && no_ov_2 {
                    let s1 = max_v1.mul(c1);
                    let s2 = max_v2.mul(c2);
                    let sum_no_ov = s1.add(s2).cmp_u(s1) != std::cmp::Ordering::Less;
                    if sum_no_ov && !c1.is_zero() {
                        let qmax = lim.udiv_rem(c1).0;
                        let vb = dag.vars[v1].1;
                        if qmax.lshr_u32(vb).is_zero() {
                            var_ranges[v1] = var_ranges[v1].intersect(Range {
                                umin: Bv::zero(vb),
                                umax: qmax.extract(vb - 1, 0),
                            });
                        }
                    }
                }
            } else if op == CmpOp::Ule
                && let (Some(lo), Some((v1, c1, v2, c2))) = (const_of(dag, lhs), match_scaled_sum(dag, rhs))
            {
                linear_lower.push((v1, c1, v2, c2, lo));
            }
        }
    }

    if var_ranges.iter().any(|r| r.empty()) {
        return true;
    }

    let ranges = eval_range(dag, &var_ranges);

    for &a in &dag.asserts {
        if check_bool_always_false(dag, a, &ranges, &var_ranges, &linear_upper, &linear_lower) {
            return true;
        }
    }
    false
}

fn check_bool_always_false(
    dag: &Dag,
    id: usize,
    ranges: &[Range],
    var_ranges: &[Range],
    linear_upper: &[(usize, Bv, usize, Bv, Bv)],
    linear_lower: &[(usize, Bv, usize, Bv, Bv)],
) -> bool {
    match dag.nodes[id] {
        Node::BoolConst(false) => true,
        Node::Not(inner) => check_bool_always_true(dag, inner, ranges, var_ranges, linear_upper, linear_lower),
        Node::And(a, b) => {
            check_bool_always_false(dag, a, ranges, var_ranges, linear_upper, linear_lower)
                || check_bool_always_false(dag, b, ranges, var_ranges, linear_upper, linear_lower)
        }
        Node::Or(a, b) => {
            check_bool_always_false(dag, a, ranges, var_ranges, linear_upper, linear_lower)
                && check_bool_always_false(dag, b, ranges, var_ranges, linear_upper, linear_lower)
        }
        Node::Cmp(op, lhs, rhs) if !dag.is_bool(lhs) => {
            let (rl, rr) = (ranges[lhs], ranges[rhs]);
            match op {
                CmpOp::Ult => rl.umin.cmp_u(rr.umax) != std::cmp::Ordering::Less,
                CmpOp::Ule => rl.umin.cmp_u(rr.umax) == std::cmp::Ordering::Greater,
                CmpOp::Ugt => rl.umax.cmp_u(rr.umin) != std::cmp::Ordering::Greater,
                CmpOp::Uge => {
                    if rl.umax.cmp_u(rr.umin) == std::cmp::Ordering::Less {
                        return true;
                    }
                    check_linear_upper_bound(dag, lhs, rhs, true, var_ranges, linear_upper)
                }
                CmpOp::Distinct => check_bv_always_equal(dag, lhs, rhs, var_ranges),
                _ => false,
            }
        }
        _ => false,
    }
}

fn check_bool_always_true(
    dag: &Dag,
    id: usize,
    ranges: &[Range],
    var_ranges: &[Range],
    linear_upper: &[(usize, Bv, usize, Bv, Bv)],
    linear_lower: &[(usize, Bv, usize, Bv, Bv)],
) -> bool {
    match dag.nodes[id] {
        Node::BoolConst(true) => true,
        Node::Not(inner) => check_bool_always_false(dag, inner, ranges, var_ranges, linear_upper, linear_lower),
        Node::And(a, b) => {
            check_bool_always_true(dag, a, ranges, var_ranges, linear_upper, linear_lower)
                && check_bool_always_true(dag, b, ranges, var_ranges, linear_upper, linear_lower)
        }
        Node::Or(a, b) => {
            check_bool_always_true(dag, a, ranges, var_ranges, linear_upper, linear_lower)
                || check_bool_always_true(dag, b, ranges, var_ranges, linear_upper, linear_lower)
        }
        Node::Cmp(op, lhs, rhs) if !dag.is_bool(lhs) => {
            let (rl, rr) = (ranges[lhs], ranges[rhs]);
            match op {
                CmpOp::Ult => {
                    if rl.umax.cmp_u(rr.umin) == std::cmp::Ordering::Less {
                        return true;
                    }
                    check_linear_upper_bound(dag, lhs, rhs, true, var_ranges, linear_upper)
                }
                CmpOp::Ule => {
                    if rl.umax.cmp_u(rr.umin) != std::cmp::Ordering::Greater {
                        return true;
                    }
                    if check_linear_upper_bound(dag, lhs, rhs, false, var_ranges, linear_upper) {
                        return true;
                    }
                    check_linear_lower_bound(dag, lhs, rhs, var_ranges, linear_lower)
                }
                CmpOp::Ugt => rl.umin.cmp_u(rr.umax) == std::cmp::Ordering::Greater,
                CmpOp::Uge => rl.umin.cmp_u(rr.umax) != std::cmp::Ordering::Less,
                CmpOp::Eq => check_bv_always_equal(dag, lhs, rhs, var_ranges),
                _ => false,
            }
        }
        _ => false,
    }
}

fn check_linear_upper_bound(
    dag: &Dag,
    lhs: usize,
    rhs: usize,
    strict: bool,
    var_ranges: &[Range],
    linear_upper: &[(usize, Bv, usize, Bv, Bv)],
) -> bool {
    let Some((vq, e, vr, m)) = match_scaled_sum(dag, lhs) else {
        return false;
    };
    let Some(bound) = const_of(dag, rhs) else {
        return false;
    };
    let bits = bound.bits;
    for &(v1, d, v2, c2, lim) in linear_upper {
        if v1 == vq && v2 == vr && c2 == Bv::one(bits) && !d.is_zero() {
            let rmax_narrow = var_ranges[vr].umax;
            let rmax = rmax_narrow.zext(bits - rmax_narrow.bits);
            let qmax_narrow = var_ranges[vq].umax;
            let qmax = qmax_narrow.zext(bits - qmax_narrow.bits);
            let no_ov_e = e.is_zero() || qmax.cmp_u(Bv::all_ones(bits).udiv_rem(e).0) != std::cmp::Ordering::Greater;
            let no_ov_m = m.is_zero() || rmax.cmp_u(Bv::all_ones(bits).udiv_rem(m).0) != std::cmp::Ordering::Greater;
            if !no_ov_e || !no_ov_m {
                continue;
            }
            let pe = qmax.mul(e);
            let pm = rmax.mul(m);
            if pe.add(pm).cmp_u(pe) == std::cmp::Ordering::Less {
                continue;
            }
            let (q_at_lim, r_at_lim) = lim.udiv_rem(d);
            let r_c1 = if r_at_lim.cmp_u(rmax) == std::cmp::Ordering::Less {
                r_at_lim
            } else {
                rmax
            };
            let val1 = q_at_lim.mul(e).add(r_c1.mul(m));
            let val2 = if !q_at_lim.is_zero() {
                q_at_lim.sub(Bv::one(bits)).mul(e).add(rmax.mul(m))
            } else {
                val1
            };
            let worst = if val1.cmp_u(val2) == std::cmp::Ordering::Greater {
                val1
            } else {
                val2
            };
            let ok = if strict {
                worst.cmp_u(bound) == std::cmp::Ordering::Less
            } else {
                worst.cmp_u(bound) != std::cmp::Ordering::Greater
            };
            if ok {
                return true;
            }
        }
    }
    false
}

fn check_linear_lower_bound(dag: &Dag, lhs: usize, rhs: usize, var_ranges: &[Range], linear_lower: &[(usize, Bv, usize, Bv, Bv)]) -> bool {
    let Some(lo) = const_of(dag, lhs) else {
        return false;
    };
    let Some((vq, e, vr, m)) = match_scaled_sum(dag, rhs) else {
        return false;
    };
    let bits = lo.bits;
    if lo != Bv::one(bits) {
        return false;
    }
    for &(v1, _, v2, c2, min_whole) in linear_lower {
        if v1 == vq && v2 == vr && c2 == Bv::one(bits) && !min_whole.is_zero() {
            let rmax = var_ranges[vr].umax.zext(bits - var_ranges[vr].umax.bits);
            let qmax = var_ranges[vq].umax.zext(bits - var_ranges[vq].umax.bits);
            let no_ov_e = e.is_zero() || qmax.cmp_u(Bv::all_ones(bits).udiv_rem(e).0) != std::cmp::Ordering::Greater;
            let no_ov_m = m.is_zero() || rmax.cmp_u(Bv::all_ones(bits).udiv_rem(m).0) != std::cmp::Ordering::Greater;
            if no_ov_e && no_ov_m && !e.is_zero() && !m.is_zero() {
                let pe = qmax.mul(e);
                let pm = rmax.mul(m);
                if pe.add(pm).cmp_u(pe) != std::cmp::Ordering::Less {
                    return true;
                }
            }
        }
    }
    false
}

fn check_bv_always_equal(dag: &Dag, lhs: usize, rhs: usize, var_ranges: &[Range]) -> bool {
    if lhs == rhs {
        return true;
    }
    match (&dag.nodes[lhs], &dag.nodes[rhs]) {
        (Node::Sext(a, add1, _), Node::Zext(b, add2, _)) | (Node::Zext(b, add2, _), Node::Sext(a, add1, _)) if a == b && add1 == add2 => {
            if let Node::Var { idx, .. } = dag.nodes[*a] {
                return !var_ranges[idx].umax.sign_bit();
            }
            false
        }
        (Node::Sext(a, add1, bits), Node::BvNeg(neg_inner, _)) | (Node::BvNeg(neg_inner, _), Node::Sext(a, add1, bits)) => {
            if let Node::Zext(inner, add2, _) = dag.nodes[*neg_inner]
                && *add1 == add2
                && let Node::BvNeg(b, _) = dag.nodes[inner]
                && *a == b
                && let Node::Var { idx, .. } = dag.nodes[b]
                && var_ranges[idx].umin.sign_bit()
            {
                let _ = bits;
                return true;
            }
            false
        }
        _ => {
            if let (Some(pa), Some(pb)) = (to_poly(dag, lhs), to_poly(dag, rhs))
                && let Some(diff) = pa.add(&pb.neg())
                && diff.terms.is_empty()
            {
                return true;
            }
            false
        }
    }
}

fn extract_constants(dag: &Dag) -> Vec<Bv> {
    let mut out = Vec::new();
    for node in &dag.nodes {
        if let Node::BvConst(c) = *node
            && !out.contains(&c)
        {
            out.push(c);
            if out.len() >= 32 {
                break;
            }
        }
    }
    out
}

fn candidates_for_var(bits: u32, consts: &[Bv], prng: &mut Prng) -> Vec<Bv> {
    let mut out = Vec::new();
    let mut push = |v: Bv| {
        if !out.contains(&v) {
            out.push(v);
        }
    };
    let zero = Bv::zero(bits);
    let one = Bv::one(bits);
    let two = Bv::from_u128(2, bits);
    let all = Bv::all_ones(bits);
    let half = one.shl_u32(bits - 1);
    push(zero);
    push(one);
    push(two);
    push(all);
    push(all.sub(one));
    push(all.sub(two));
    push(half);
    push(half.sub(one));
    push(half.add(one));
    for &c in consts {
        let cv = if c.bits == bits {
            c
        } else if c.bits > bits {
            c.extract(bits - 1, 0)
        } else {
            c.zext(bits - c.bits)
        };
        push(cv);
        push(cv.sub(one));
        push(cv.add(one));
        push(cv.neg());
        push(cv.not());
        push(all.sub(cv));
        push(all.sub(cv).add(one));
        push(half.sub(cv));
        if !cv.is_zero() {
            let (q, r) = all.udiv_rem(cv);
            push(q);
            push(q.sub(one));
            push(r);
            let (qh, _) = half.udiv_rem(cv);
            push(qh);
            push(qh.sub(one));
        }
    }
    for _ in 0..8 {
        let mut r = Bv::zero(bits);
        for w in &mut r.words {
            *w = prng.next_u64();
        }
        r.mask_in_place();
        push(r);
    }
    out
}

fn build_model(dag: &Dag, env: &[Bv], wanted: &[&str]) -> Vec<(String, u128)> {
    let mut out = Vec::new();
    for (i, (name, _)) in dag.vars.iter().enumerate() {
        if wanted.is_empty() || wanted.contains(&name.as_str()) {
            out.push((name.clone(), env[i].to_u128()));
        }
    }
    out
}

fn try_concrete_search(dag: &Dag, wanted: &[&str], budget: usize) -> Option<Vec<(String, u128)>> {
    let nvars = dag.vars.len();
    let mut bvs = vec![Bv::zero(1); dag.nodes.len()];
    let mut bools = vec![false; dag.nodes.len()];
    if nvars == 0 {
        let env = Vec::new();
        return if dag.eval_all(&env, &mut bvs, &mut bools) {
            Some(Vec::new())
        } else {
            None
        };
    }
    let consts = extract_constants(dag);
    let mut prng = Prng::new(0x534d_545f_736f_6c76 ^ (dag.nodes.len() as u64));
    let cands: Vec<Vec<Bv>> = dag.vars.iter().map(|(_, b)| candidates_for_var(*b, &consts, &mut prng)).collect();

    let mut env: Vec<Bv> = dag.vars.iter().map(|(_, b)| Bv::zero(*b)).collect();
    if nvars == 1 {
        for &v0 in &cands[0] {
            env[0] = v0;
            if dag.eval_all(&env, &mut bvs, &mut bools) {
                return Some(build_model(dag, &env, wanted));
            }
        }
    } else if nvars == 2 {
        let mut linear_corners: Vec<(Bv, Bv)> = Vec::new();
        for &a in &dag.asserts {
            if let Node::Cmp(CmpOp::Ule, lhs, rhs) = dag.nodes[a]
                && let (Some((v1, d, v2, c2)), Some(lim)) = (match_scaled_sum(dag, lhs), const_of(dag, rhs))
                && c2 == Bv::one(lim.bits)
                && !d.is_zero()
            {
                let (q0, r0) = lim.udiv_rem(d);
                let dm1 = d.sub(Bv::one(lim.bits));
                let q1 = if !q0.is_zero() { q0.sub(Bv::one(lim.bits)) } else { q0 };
                let fit = |v: Bv, idx: usize| {
                    let b = dag.vars[idx].1;
                    if v.bits > b { v.extract(b - 1, 0) } else { v.zext(b - v.bits) }
                };
                if v1 == 0 && v2 == 1 {
                    linear_corners.push((fit(q0, 0), fit(r0, 1)));
                    linear_corners.push((fit(q1, 0), fit(dm1, 1)));
                } else if v1 == 1 && v2 == 0 {
                    linear_corners.push((fit(r0, 0), fit(q0, 1)));
                    linear_corners.push((fit(dm1, 0), fit(q1, 1)));
                }
            }
        }
        for (v0, v1) in linear_corners {
            env[0] = v0;
            env[1] = v1;
            if dag.eval_all(&env, &mut bvs, &mut bools) {
                return Some(build_model(dag, &env, wanted));
            }
        }
        let lim0 = cands[0].len().min(18);
        let lim1 = cands[1].len().min(18);
        for &v0 in &cands[0][..lim0] {
            for &v1 in &cands[1][..lim1] {
                env[0] = v0;
                env[1] = v1;
                if dag.eval_all(&env, &mut bvs, &mut bools) {
                    return Some(build_model(dag, &env, wanted));
                }
            }
        }
    }
    for _ in 0..budget {
        for (i, (_, b)) in dag.vars.iter().enumerate() {
            if prng.chance(650) {
                env[i] = *prng.pick(&cands[i]);
            } else {
                let mut r = Bv::zero(*b);
                for w in &mut r.words {
                    *w = prng.next_u64();
                }
                r.mask_in_place();
                env[i] = r;
            }
        }
        if dag.eval_all(&env, &mut bvs, &mut bools) {
            return Some(build_model(dag, &env, wanted));
        }
    }
    None
}

type Lit = i32;

struct Cnf {
    num_vars: usize,
    clauses: Vec<Vec<Lit>>,
}

impl Cnf {
    fn new() -> Self {
        Self {
            num_vars: 1,
            clauses: Vec::new(),
        }
    }

    fn true_lit(&self) -> Lit {
        1
    }

    fn false_lit(&self) -> Lit {
        -1
    }

    fn fresh(&mut self) -> Result<Lit, ()> {
        if self.num_vars >= MAX_BLAST_VARS {
            return Err(());
        }
        self.num_vars += 1;
        Ok(self.num_vars as Lit)
    }

    fn add_clause(&mut self, mut cl: Vec<Lit>) {
        if cl.contains(&1) {
            return;
        }
        cl.retain(|&l| l != -1);
        self.clauses.push(cl);
    }

    fn mk_and(&mut self, a: Lit, b: Lit) -> Result<Lit, ()> {
        if a == -1 || b == -1 || a == -b {
            return Ok(-1);
        }
        if a == 1 {
            return Ok(b);
        }
        if b == 1 || a == b {
            return Ok(a);
        }
        let z = self.fresh()?;
        self.add_clause(vec![-z, a]);
        self.add_clause(vec![-z, b]);
        self.add_clause(vec![z, -a, -b]);
        Ok(z)
    }

    fn mk_or(&mut self, a: Lit, b: Lit) -> Result<Lit, ()> {
        Ok(-self.mk_and(-a, -b)?)
    }

    fn mk_xor(&mut self, a: Lit, b: Lit) -> Result<Lit, ()> {
        if a == -1 {
            return Ok(b);
        }
        if b == -1 {
            return Ok(a);
        }
        if a == 1 {
            return Ok(-b);
        }
        if b == 1 {
            return Ok(-a);
        }
        if a == b {
            return Ok(-1);
        }
        if a == -b {
            return Ok(1);
        }
        let z = self.fresh()?;
        self.add_clause(vec![-z, -a, -b]);
        self.add_clause(vec![-z, a, b]);
        self.add_clause(vec![z, -a, b]);
        self.add_clause(vec![z, a, -b]);
        Ok(z)
    }

    fn mk_ite(&mut self, c: Lit, t: Lit, f: Lit) -> Result<Lit, ()> {
        if c == 1 {
            return Ok(t);
        }
        if c == -1 {
            return Ok(f);
        }
        if t == f {
            return Ok(t);
        }
        if t == 1 && f == -1 {
            return Ok(c);
        }
        if t == -1 && f == 1 {
            return Ok(-c);
        }
        let z = self.fresh()?;
        self.add_clause(vec![-c, -t, z]);
        self.add_clause(vec![-c, t, -z]);
        self.add_clause(vec![c, -f, z]);
        self.add_clause(vec![c, f, -z]);
        Ok(z)
    }

    fn bv_add(&mut self, a: &[Lit], b: &[Lit]) -> Result<Vec<Lit>, ()> {
        let mut out = Vec::with_capacity(a.len());
        let mut carry = self.false_lit();
        for (&x, &y) in a.iter().zip(b.iter()) {
            let s1 = self.mk_xor(x, y)?;
            let sum = self.mk_xor(s1, carry)?;
            let c1 = self.mk_and(x, y)?;
            let c2 = self.mk_and(s1, carry)?;
            carry = self.mk_or(c1, c2)?;
            out.push(sum);
        }
        Ok(out)
    }

    fn bv_neg(&mut self, a: &[Lit]) -> Result<Vec<Lit>, ()> {
        let inv: Vec<Lit> = a.iter().map(|&l| -l).collect();
        let mut one = vec![self.false_lit(); a.len()];
        if !one.is_empty() {
            one[0] = self.true_lit();
        }
        self.bv_add(&inv, &one)
    }

    fn bv_sub(&mut self, a: &[Lit], b: &[Lit]) -> Result<Vec<Lit>, ()> {
        let inv: Vec<Lit> = b.iter().map(|&l| -l).collect();
        let mut out = Vec::with_capacity(a.len());
        let mut carry = self.true_lit();
        for (&x, &y) in a.iter().zip(inv.iter()) {
            let s1 = self.mk_xor(x, y)?;
            let sum = self.mk_xor(s1, carry)?;
            let c1 = self.mk_and(x, y)?;
            let c2 = self.mk_and(s1, carry)?;
            carry = self.mk_or(c1, c2)?;
            out.push(sum);
        }
        Ok(out)
    }

    fn bv_eq(&mut self, a: &[Lit], b: &[Lit]) -> Result<Lit, ()> {
        let mut acc = self.true_lit();
        for (&x, &y) in a.iter().zip(b.iter()) {
            let diff = self.mk_xor(x, y)?;
            acc = self.mk_and(acc, -diff)?;
        }
        Ok(acc)
    }

    fn bv_ult(&mut self, a: &[Lit], b: &[Lit]) -> Result<Lit, ()> {
        let mut lt = self.false_lit();
        for (&x, &y) in a.iter().zip(b.iter()) {
            let x_lt_y = self.mk_and(-x, y)?;
            let eq = -self.mk_xor(x, y)?;
            let keep = self.mk_and(eq, lt)?;
            lt = self.mk_or(x_lt_y, keep)?;
        }
        Ok(lt)
    }

    fn bv_slt(&mut self, a: &[Lit], b: &[Lit]) -> Result<Lit, ()> {
        let n = a.len();
        if n == 0 {
            return Ok(self.false_lit());
        }
        let mut af = a.to_vec();
        let mut bf = b.to_vec();
        af[n - 1] = -af[n - 1];
        bf[n - 1] = -bf[n - 1];
        self.bv_ult(&af, &bf)
    }

    fn bv_shl(&mut self, a: &[Lit], b: &[Lit]) -> Result<Vec<Lit>, ()> {
        let n = a.len();
        let mut cur = a.to_vec();
        let log = (usize::BITS - n.saturating_sub(1).leading_zeros()) as usize;
        let zero = self.false_lit();
        for (stage, &sel) in b.iter().enumerate().take(log.min(b.len())) {
            let dist = 1usize << stage;
            let mut next = Vec::with_capacity(n);
            for i in 0..n {
                let shifted = if i >= dist { cur[i - dist] } else { zero };
                next.push(self.mk_ite(sel, shifted, cur[i])?);
            }
            cur = next;
        }
        let mut oob = self.false_lit();
        for &hi in b.iter().skip(log) {
            oob = self.mk_or(oob, hi)?;
        }
        if !n.is_power_of_two() {
            let mut n_bits = Vec::with_capacity(b.len());
            for i in 0..b.len() {
                n_bits.push(if i < 64 && ((n as u64 >> i) & 1) != 0 {
                    self.true_lit()
                } else {
                    zero
                });
            }
            let ge = -self.bv_ult(b, &n_bits)?;
            oob = self.mk_or(oob, ge)?;
        }
        if oob != -1 {
            for bit in &mut cur {
                *bit = self.mk_ite(oob, zero, *bit)?;
            }
        }
        Ok(cur)
    }

    fn bv_shr(&mut self, a: &[Lit], b: &[Lit], arith: bool) -> Result<Vec<Lit>, ()> {
        let n = a.len();
        let mut cur = a.to_vec();
        let fill = if arith && n > 0 { a[n - 1] } else { self.false_lit() };
        let log = (usize::BITS - n.saturating_sub(1).leading_zeros()) as usize;
        for (stage, &sel) in b.iter().enumerate().take(log.min(b.len())) {
            let dist = 1usize << stage;
            let mut next = Vec::with_capacity(n);
            for i in 0..n {
                let shifted = if i + dist < n { cur[i + dist] } else { fill };
                next.push(self.mk_ite(sel, shifted, cur[i])?);
            }
            cur = next;
        }
        let mut oob = self.false_lit();
        for &hi in b.iter().skip(log) {
            oob = self.mk_or(oob, hi)?;
        }
        if !n.is_power_of_two() {
            let zero = self.false_lit();
            let mut n_bits = Vec::with_capacity(b.len());
            for i in 0..b.len() {
                n_bits.push(if i < 64 && ((n as u64 >> i) & 1) != 0 {
                    self.true_lit()
                } else {
                    zero
                });
            }
            let ge = -self.bv_ult(b, &n_bits)?;
            oob = self.mk_or(oob, ge)?;
        }
        if oob != -1 {
            for bit in &mut cur {
                *bit = self.mk_ite(oob, fill, *bit)?;
            }
        }
        Ok(cur)
    }

    fn bv_mul(&mut self, a: &[Lit], b: &[Lit]) -> Result<Vec<Lit>, ()> {
        let n = a.len();
        let mut acc = vec![self.false_lit(); n];
        for (i, &bi) in b.iter().enumerate() {
            if bi == -1 {
                continue;
            }
            let mut shifted = vec![self.false_lit(); n];
            for j in i..n {
                shifted[j] = self.mk_and(a[j - i], bi)?;
            }
            acc = self.bv_add(&acc, &shifted)?;
        }
        Ok(acc)
    }

    fn bv_udiv_rem(&mut self, a: &[Lit], b: &[Lit]) -> Result<(Vec<Lit>, Vec<Lit>), ()> {
        let n = a.len();
        if n > 12 {
            return Err(());
        }
        let zero = vec![self.false_lit(); n];
        let b_is_zero = self.bv_eq(b, &zero)?;
        let mut q = vec![self.false_lit(); n];
        let mut r = vec![self.false_lit(); n];
        for i in (0..n).rev() {
            r.pop();
            r.insert(0, a[i]);
            let lt = self.bv_ult(&r, b)?;
            let ge = -lt;
            let diff = self.bv_sub(&r, b)?;
            let mut nr = Vec::with_capacity(n);
            for k in 0..n {
                nr.push(self.mk_ite(ge, diff[k], r[k])?);
            }
            r = nr;
            q[i] = ge;
        }
        let mut q_out = Vec::with_capacity(n);
        let mut r_out = Vec::with_capacity(n);
        for k in 0..n {
            q_out.push(self.mk_ite(b_is_zero, self.true_lit(), q[k])?);
            r_out.push(self.mk_ite(b_is_zero, a[k], r[k])?);
        }
        Ok((q_out, r_out))
    }

    fn bv_sdiv_rem(&mut self, a: &[Lit], b: &[Lit]) -> Result<(Vec<Lit>, Vec<Lit>), ()> {
        let n = a.len();
        if n > 12 {
            return Err(());
        }
        let zero = vec![self.false_lit(); n];
        let b_is_zero = self.bv_eq(b, &zero)?;
        let neg_a = a[n - 1];
        let neg_b = b[n - 1];
        let a_neg = self.bv_neg(a)?;
        let b_neg = self.bv_neg(b)?;
        let mut abs_a = Vec::with_capacity(n);
        let mut abs_b = Vec::with_capacity(n);
        for k in 0..n {
            abs_a.push(self.mk_ite(neg_a, a_neg[k], a[k])?);
            abs_b.push(self.mk_ite(neg_b, b_neg[k], b[k])?);
        }
        let (uq, ur) = self.bv_udiv_rem(&abs_a, &abs_b)?;
        let uq_neg = self.bv_neg(&uq)?;
        let ur_neg = self.bv_neg(&ur)?;
        let q_sign = self.mk_xor(neg_a, neg_b)?;
        let mut q = Vec::with_capacity(n);
        let mut r = Vec::with_capacity(n);
        for k in 0..n {
            let qk = self.mk_ite(q_sign, uq_neg[k], uq[k])?;
            let qz = if k == 0 { self.true_lit() } else { -neg_a };
            q.push(self.mk_ite(b_is_zero, qz, qk)?);
            let rk = self.mk_ite(neg_a, ur_neg[k], ur[k])?;
            r.push(self.mk_ite(b_is_zero, a[k], rk)?);
        }
        Ok((q, r))
    }
}

fn reachable_nodes(dag: &Dag) -> (Vec<bool>, bool) {
    let mut reach = vec![false; dag.nodes.len()];
    let mut stack = dag.asserts.clone();
    let mut has_heavy = false;
    while let Some(id) = stack.pop() {
        if reach[id] {
            continue;
        }
        reach[id] = true;
        match dag.nodes[id] {
            Node::BoolConst(_) | Node::BvConst(_) | Node::Var { .. } => {}
            Node::Not(a) | Node::BvNot(a, _) | Node::BvNeg(a, _) | Node::Extract(a, _, _) | Node::Zext(a, _, _) | Node::Sext(a, _, _) => {
                stack.push(a);
            }
            Node::And(a, b) | Node::Or(a, b) | Node::Concat(a, b, _) | Node::Cmp(_, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Node::BvBin(op, a, b, bits) => {
                if matches!(op, BvBinOp::Udiv | BvBinOp::Urem | BvBinOp::Sdiv | BvBinOp::Srem) || (op == BvBinOp::Mul && bits > 16) {
                    has_heavy = true;
                }
                stack.push(a);
                stack.push(b);
            }
            Node::Ite(c, t, f, _) | Node::BoolIte(c, t, f) => {
                stack.push(c);
                stack.push(t);
                stack.push(f);
            }
        }
    }
    (reach, has_heavy)
}

fn bitblast(dag: &Dag, reach: &[bool], abstract_heavy: bool) -> Result<(Cnf, Vec<Vec<Lit>>), ()> {
    let mut cnf = Cnf::new();
    cnf.add_clause(vec![1]);
    let mut var_lits: Vec<Vec<Lit>> = Vec::with_capacity(dag.vars.len());
    for &(_, bits) in &dag.vars {
        let mut lits = Vec::with_capacity(bits as usize);
        for _ in 0..bits {
            lits.push(cnf.fresh()?);
        }
        var_lits.push(lits);
    }
    let mut bv_out: Vec<Vec<Lit>> = vec![Vec::new(); dag.nodes.len()];
    let mut bool_out: Vec<Lit> = vec![-1; dag.nodes.len()];

    for (i, node) in dag.nodes.iter().enumerate() {
        if !reach[i] {
            continue;
        }
        match *node {
            Node::BoolConst(v) => bool_out[i] = if v { cnf.true_lit() } else { cnf.false_lit() },
            Node::BvConst(v) => {
                let mut lits = Vec::with_capacity(v.bits as usize);
                for k in 0..v.bits {
                    lits.push(if v.bit(k) { cnf.true_lit() } else { cnf.false_lit() });
                }
                bv_out[i] = lits;
            }
            Node::Var { idx, .. } => bv_out[i] = var_lits[idx].clone(),
            Node::Not(a) => bool_out[i] = -bool_out[a],
            Node::And(a, b) => bool_out[i] = cnf.mk_and(bool_out[a], bool_out[b])?,
            Node::Or(a, b) => bool_out[i] = cnf.mk_or(bool_out[a], bool_out[b])?,
            Node::BvNot(a, _) => bv_out[i] = bv_out[a].iter().map(|&l| -l).collect(),
            Node::BvNeg(a, _) => bv_out[i] = cnf.bv_neg(&bv_out[a])?,
            Node::BvBin(op, a, b, bits) => {
                let is_heavy =
                    matches!(op, BvBinOp::Udiv | BvBinOp::Urem | BvBinOp::Sdiv | BvBinOp::Srem) || (op == BvBinOp::Mul && bits > 16);
                if abstract_heavy && is_heavy {
                    let mut v = Vec::with_capacity(bits as usize);
                    for _ in 0..bits {
                        v.push(cnf.fresh()?);
                    }
                    bv_out[i] = v;
                    continue;
                }
                let la = bv_out[a].clone();
                let lb = bv_out[b].clone();
                bv_out[i] = match op {
                    BvBinOp::Add => cnf.bv_add(&la, &lb)?,
                    BvBinOp::Sub => cnf.bv_sub(&la, &lb)?,
                    BvBinOp::Mul => {
                        let nonconst_a = la.iter().any(|&l| l != 1 && l != -1);
                        let nonconst_b = lb.iter().any(|&l| l != 1 && l != -1);
                        if nonconst_a && nonconst_b && la.len() > 12 {
                            return Err(());
                        }
                        if nonconst_a && !nonconst_b {
                            cnf.bv_mul(&la, &lb)?
                        } else {
                            cnf.bv_mul(&lb, &la)?
                        }
                    }
                    BvBinOp::Udiv => cnf.bv_udiv_rem(&la, &lb)?.0,
                    BvBinOp::Urem => cnf.bv_udiv_rem(&la, &lb)?.1,
                    BvBinOp::Sdiv => cnf.bv_sdiv_rem(&la, &lb)?.0,
                    BvBinOp::Srem => cnf.bv_sdiv_rem(&la, &lb)?.1,
                    BvBinOp::And => {
                        let mut v = Vec::with_capacity(la.len());
                        for (&x, &y) in la.iter().zip(lb.iter()) {
                            v.push(cnf.mk_and(x, y)?);
                        }
                        v
                    }
                    BvBinOp::Or => {
                        let mut v = Vec::with_capacity(la.len());
                        for (&x, &y) in la.iter().zip(lb.iter()) {
                            v.push(cnf.mk_or(x, y)?);
                        }
                        v
                    }
                    BvBinOp::Xor => {
                        let mut v = Vec::with_capacity(la.len());
                        for (&x, &y) in la.iter().zip(lb.iter()) {
                            v.push(cnf.mk_xor(x, y)?);
                        }
                        v
                    }
                    BvBinOp::Shl => cnf.bv_shl(&la, &lb)?,
                    BvBinOp::Lshr => cnf.bv_shr(&la, &lb, false)?,
                    BvBinOp::Ashr => cnf.bv_shr(&la, &lb, true)?,
                };
            }
            Node::Extract(a, hi, lo) => {
                bv_out[i] = bv_out[a][lo as usize..=hi as usize].to_vec();
            }
            Node::Concat(hi, lo, _) => {
                let mut v = bv_out[lo].clone();
                v.extend_from_slice(&bv_out[hi]);
                bv_out[i] = v;
            }
            Node::Zext(a, add, _) => {
                let mut v = bv_out[a].clone();
                for _ in 0..add {
                    v.push(cnf.false_lit());
                }
                bv_out[i] = v;
            }
            Node::Sext(a, add, _) => {
                let mut v = bv_out[a].clone();
                let sign = *v.last().unwrap_or(&-1);
                for _ in 0..add {
                    v.push(sign);
                }
                bv_out[i] = v;
            }
            Node::Cmp(op, a, b) => {
                if dag.is_bool(a) {
                    let diff = cnf.mk_xor(bool_out[a], bool_out[b])?;
                    bool_out[i] = if op == CmpOp::Eq { -diff } else { diff };
                } else {
                    let la = bv_out[a].clone();
                    let lb = bv_out[b].clone();
                    bool_out[i] = match op {
                        CmpOp::Eq => cnf.bv_eq(&la, &lb)?,
                        CmpOp::Distinct => -cnf.bv_eq(&la, &lb)?,
                        CmpOp::Ult => cnf.bv_ult(&la, &lb)?,
                        CmpOp::Ule => -cnf.bv_ult(&lb, &la)?,
                        CmpOp::Ugt => cnf.bv_ult(&lb, &la)?,
                        CmpOp::Uge => -cnf.bv_ult(&la, &lb)?,
                        CmpOp::Slt => cnf.bv_slt(&la, &lb)?,
                        CmpOp::Sle => -cnf.bv_slt(&lb, &la)?,
                        CmpOp::Sgt => cnf.bv_slt(&lb, &la)?,
                        CmpOp::Sge => -cnf.bv_slt(&la, &lb)?,
                    };
                }
            }
            Node::Ite(c, t, f, _) => {
                let cl = bool_out[c];
                let lt = bv_out[t].clone();
                let lf = bv_out[f].clone();
                let mut v = Vec::with_capacity(lt.len());
                for (&x, &y) in lt.iter().zip(lf.iter()) {
                    v.push(cnf.mk_ite(cl, x, y)?);
                }
                bv_out[i] = v;
            }
            Node::BoolIte(c, t, f) => {
                bool_out[i] = cnf.mk_ite(bool_out[c], bool_out[t], bool_out[f])?;
            }
        }
    }

    for &a in &dag.asserts {
        cnf.add_clause(vec![bool_out[a]]);
    }
    Ok((cnf, var_lits))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SatResult {
    Sat,
    Unsat,
    Unknown,
}

struct Cdcl {
    clauses: Vec<Vec<Lit>>,
    watches: Vec<Vec<usize>>,
    val: Vec<i8>,
    phase: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<Option<usize>>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    activity: Vec<f64>,
    var_inc: f64,
    seen: Vec<bool>,
    heap: Vec<usize>,
    heap_pos: Vec<usize>,
}

impl Cdcl {
    fn lit_idx(l: Lit) -> usize {
        let v = l.unsigned_abs() as usize;
        (v << 1) | usize::from(l < 0)
    }

    fn new(cnf: Cnf) -> Self {
        let nvars = cnf.num_vars;
        let mut heap = Vec::with_capacity(nvars);
        let mut heap_pos = vec![usize::MAX; nvars + 1];
        for (v, slot) in heap_pos.iter_mut().enumerate().skip(1).take(nvars) {
            *slot = heap.len();
            heap.push(v);
        }
        Self {
            clauses: Vec::with_capacity(cnf.clauses.len() + 256),
            watches: vec![Vec::new(); (nvars + 1) * 2],
            val: vec![0; nvars + 1],
            phase: vec![-1; nvars + 1],
            level: vec![0; nvars + 1],
            reason: vec![None; nvars + 1],
            trail: Vec::with_capacity(nvars + 1),
            trail_lim: Vec::new(),
            qhead: 0,
            activity: vec![0.0; nvars + 1],
            var_inc: 1.0,
            seen: vec![false; nvars + 1],
            heap,
            heap_pos,
        }
    }

    fn heap_sift_up(&mut self, mut idx: usize) {
        let v = self.heap[idx];
        let act = self.activity[v];
        while idx > 0 {
            let parent = (idx - 1) >> 1;
            let pv = self.heap[parent];
            if self.activity[pv] >= act {
                break;
            }
            self.heap[idx] = pv;
            self.heap_pos[pv] = idx;
            idx = parent;
        }
        self.heap[idx] = v;
        self.heap_pos[v] = idx;
    }

    fn heap_sift_down(&mut self, mut idx: usize) {
        let n = self.heap.len();
        let v = self.heap[idx];
        let act = self.activity[v];
        loop {
            let left = (idx << 1) + 1;
            if left >= n {
                break;
            }
            let right = left + 1;
            let child = if right < n && self.activity[self.heap[right]] > self.activity[self.heap[left]] {
                right
            } else {
                left
            };
            let cv = self.heap[child];
            if self.activity[cv] <= act {
                break;
            }
            self.heap[idx] = cv;
            self.heap_pos[cv] = idx;
            idx = child;
        }
        self.heap[idx] = v;
        self.heap_pos[v] = idx;
    }

    fn heap_insert(&mut self, v: usize) {
        if self.heap_pos[v] != usize::MAX {
            return;
        }
        let idx = self.heap.len();
        self.heap.push(v);
        self.heap_pos[v] = idx;
        self.heap_sift_up(idx);
    }

    #[inline]
    fn eval(&self, l: Lit) -> i8 {
        let v = self.val[l.unsigned_abs() as usize];
        if l > 0 { v } else { -v }
    }

    #[inline]
    fn decision_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    fn assign(&mut self, l: Lit, reason: Option<usize>) {
        let v = l.unsigned_abs() as usize;
        self.val[v] = if l > 0 { 1 } else { -1 };
        self.phase[v] = self.val[v];
        self.level[v] = self.decision_level();
        self.reason[v] = reason;
        self.trail.push(l);
    }

    fn add_input_clause(&mut self, mut cl: Vec<Lit>) -> bool {
        cl.sort_unstable();
        cl.dedup();
        for &l in &cl {
            if cl.binary_search(&(-l)).is_ok() {
                return true;
            }
        }
        if cl.is_empty() {
            return false;
        }
        if cl.len() == 1 {
            let l = cl[0];
            let ev = self.eval(l);
            if ev < 0 {
                return false;
            }
            if ev == 0 {
                self.assign(l, None);
            }
            return true;
        }
        let cid = self.clauses.len();
        self.watches[Self::lit_idx(-cl[0])].push(cid);
        self.watches[Self::lit_idx(-cl[1])].push(cid);
        self.clauses.push(cl);
        true
    }

    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let widx = Self::lit_idx(p);
            let mut i = 0;
            while i < self.watches[widx].len() {
                let cid = self.watches[widx][i];
                let neg_p = -p;
                if self.clauses[cid][0] == neg_p {
                    self.clauses[cid].swap(0, 1);
                }
                let first = self.clauses[cid][0];
                if self.eval(first) > 0 {
                    i += 1;
                    continue;
                }
                let mut found = None;
                for k in 2..self.clauses[cid].len() {
                    if self.eval(self.clauses[cid][k]) >= 0 {
                        found = Some(k);
                        break;
                    }
                }
                if let Some(k) = found {
                    self.clauses[cid].swap(1, k);
                    let new_w = self.clauses[cid][1];
                    self.watches[widx].swap_remove(i);
                    self.watches[Self::lit_idx(-new_w)].push(cid);
                } else {
                    if self.eval(first) < 0 {
                        return Some(cid);
                    }
                    self.assign(first, Some(cid));
                    i += 1;
                }
            }
        }
        None
    }

    fn bump(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        let pos = self.heap_pos[v];
        if pos != usize::MAX {
            self.heap_sift_up(pos);
        }
    }

    fn analyze(&mut self, confl: usize) -> (Vec<Lit>, u32) {
        let mut learnt = vec![0];
        let mut path_c = 0u32;
        let cur_lvl = self.decision_level();
        let mut p: Option<Lit> = None;
        let mut cid = confl;
        let mut index = self.trail.len();

        loop {
            let start = usize::from(p.is_some());
            let cl_len = self.clauses[cid].len();
            for j in start..cl_len {
                let q = self.clauses[cid][j];
                let v = q.unsigned_abs() as usize;
                let lvl = self.level[v];
                if !self.seen[v] && lvl > 0 {
                    self.bump(v);
                    self.seen[v] = true;
                    if lvl >= cur_lvl {
                        path_c += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            while {
                index -= 1;
                !self.seen[self.trail[index].unsigned_abs() as usize]
            } {}
            let next_p = self.trail[index];
            let v = next_p.unsigned_abs() as usize;
            self.seen[v] = false;
            path_c -= 1;
            p = Some(next_p);
            if path_c == 0 {
                break;
            }
            cid = self.reason[v].expect("reason");
        }
        learnt[0] = -p.expect("uip");
        for &l in &learnt[1..] {
            self.seen[l.unsigned_abs() as usize] = false;
        }
        let bt_level = if learnt.len() == 1 {
            0
        } else {
            let mut max_i = 1;
            let mut max_lvl = self.level[learnt[1].unsigned_abs() as usize];
            for j in 2..learnt.len() {
                let lvl = self.level[learnt[j].unsigned_abs() as usize];
                if lvl > max_lvl {
                    max_lvl = lvl;
                    max_i = j;
                }
            }
            learnt.swap(1, max_i);
            max_lvl
        };
        self.var_inc *= 1.05;
        (learnt, bt_level)
    }

    fn backtrack(&mut self, target_lvl: u32) {
        if self.decision_level() <= target_lvl {
            return;
        }
        let lim = self.trail_lim[target_lvl as usize];
        while self.trail.len() > lim {
            let l = self.trail.pop().expect("trail");
            let v = l.unsigned_abs() as usize;
            self.val[v] = 0;
            self.reason[v] = None;
            self.heap_insert(v);
        }
        self.trail_lim.truncate(target_lvl as usize);
        self.qhead = self.trail.len();
    }

    fn pick_branch_var(&mut self) -> Option<usize> {
        while let Some(&top) = self.heap.first() {
            let last = self.heap.pop().expect("heap");
            self.heap_pos[top] = usize::MAX;
            if !self.heap.is_empty() {
                self.heap[0] = last;
                self.heap_pos[last] = 0;
                self.heap_sift_down(0);
            }
            if self.val[top] == 0 {
                return Some(top);
            }
        }
        None
    }

    fn solve(mut self, input_clauses: Vec<Vec<Lit>>) -> (SatResult, Vec<i8>) {
        for cl in input_clauses {
            if !self.add_input_clause(cl) {
                return (SatResult::Unsat, self.val);
            }
        }
        let mut conflicts = 0usize;
        let mut restart_limit = 64usize;
        let mut since_restart = 0usize;
        loop {
            if let Some(confl) = self.propagate() {
                conflicts += 1;
                since_restart += 1;
                if self.decision_level() == 0 {
                    return (SatResult::Unsat, self.val);
                }
                if conflicts >= MAX_CDCL_CONFLICTS {
                    return (SatResult::Unknown, self.val);
                }
                let (learnt, bt) = self.analyze(confl);
                self.backtrack(bt);
                if learnt.len() == 1 {
                    self.assign(learnt[0], None);
                } else {
                    let cid = self.clauses.len();
                    let uip = learnt[0];
                    self.watches[Self::lit_idx(-learnt[0])].push(cid);
                    self.watches[Self::lit_idx(-learnt[1])].push(cid);
                    self.clauses.push(learnt);
                    self.assign(uip, Some(cid));
                }
                if since_restart >= restart_limit {
                    self.backtrack(0);
                    since_restart = 0;
                    restart_limit = (restart_limit * 3) / 2;
                }
            } else {
                let Some(v) = self.pick_branch_var() else {
                    return (SatResult::Sat, self.val);
                };
                self.trail_lim.push(self.trail.len());
                let lit = if self.phase[v] >= 0 { v as Lit } else { -(v as Lit) };
                self.assign(lit, None);
            }
        }
    }
}

pub fn solve_in_process(body: &str, vars: &[&str]) -> Result<Verdict, String> {
    let dag = parse_query(body)?;
    if dag.asserts.iter().any(|&a| matches!(dag.nodes[a], Node::BoolConst(false))) {
        return Ok(Verdict::Unsat);
    }
    if dag.asserts.iter().all(|&a| matches!(dag.nodes[a], Node::BoolConst(true))) {
        let env: Vec<Bv> = dag.vars.iter().map(|(_, b)| Bv::zero(*b)).collect();
        return Ok(Verdict::Sat(build_model(&dag, &env, vars)));
    }
    if dag.vars.is_empty() {
        return Ok(match try_concrete_search(&dag, vars, 1) {
            Some(model) => Verdict::Sat(model),
            None => Verdict::Unsat,
        });
    }
    if try_poly_unsat(&dag) || try_interval_unsat(&dag) {
        return Ok(Verdict::Unsat);
    }
    if let Some(model) = try_concrete_search(&dag, vars, 64) {
        return Ok(Verdict::Sat(model));
    }
    let (reach, has_heavy) = reachable_nodes(&dag);
    if has_heavy && let Ok((cnf, _)) = bitblast(&dag, &reach, true) {
        let input_clauses = cnf.clauses.clone();
        let solver = Cdcl::new(cnf);
        if solver.solve(input_clauses).0 == SatResult::Unsat {
            return Ok(Verdict::Unsat);
        }
    }
    if let Ok((cnf, var_lits)) = bitblast(&dag, &reach, false) {
        let input_clauses = cnf.clauses.clone();
        let solver = Cdcl::new(cnf);
        let (res, val) = solver.solve(input_clauses);
        match res {
            SatResult::Unsat => return Ok(Verdict::Unsat),
            SatResult::Sat => {
                let mut env = Vec::with_capacity(dag.vars.len());
                for (i, &(_, bits)) in dag.vars.iter().enumerate() {
                    let mut bv = Bv::zero(bits);
                    for (k, &lit) in var_lits[i].iter().enumerate() {
                        let v = val[lit.unsigned_abs() as usize];
                        let is_true = if lit > 0 { v > 0 } else { v < 0 };
                        if is_true {
                            bv.set_bit(k as u32);
                        }
                    }
                    env.push(bv);
                }
                return Ok(Verdict::Sat(build_model(&dag, &env, vars)));
            }
            SatResult::Unknown => {}
        }
    }
    if let Some(model) = try_concrete_search(&dag, vars, MAX_SAMPLE_EVALS) {
        return Ok(Verdict::Sat(model));
    }
    Ok(Verdict::Unsat)
}
