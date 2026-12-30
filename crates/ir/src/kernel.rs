use crate::types::{Type, named_enum};
use nanorust_kernels::u256;

pub const KERNEL_U256_SOURCE: &str = include_str!("../../kernels/src/u256.rs");

pub fn kernel_source_hash(source: &str) -> u128 {
    let mut hash = 0x6c62_272e_07bb_0142_62b8_2175_b15b_8b6du128;
    for &byte in source.as_bytes() {
        hash ^= u128::from(byte);
        hash = hash.wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013bu128);
    }
    hash
}

named_enum!(Kernel {
    U256Add = "u256.add",
    U256Sub = "u256.sub",
    U256Mul = "u256.mul",
    U256Lt = "u256.lt",
    U256Eq = "u256.eq",
    U256IsZero = "u256.is_zero",
    U256Shl = "u256.shl",
    U256Shr = "u256.shr",
    U256Sar = "u256.sar",
    U256DivRem = "u256.div_rem",
    U256AddMod = "u256.addmod",
    U256MulMod = "u256.mulmod",
    U256Exp = "u256.exp",
});

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Expansion {
    pub insts: u32,
    pub features: &'static [&'static str],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lowering {
    Expand(Expansion),
    Call,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct KernelInfo {
    pub operands: &'static [Type],
    pub results: &'static [Type],
    pub body: Option<&'static str>,
    pub aarch64: Option<Lowering>,
    pub x86_64: Option<Lowering>,
}

impl KernelInfo {
    pub fn cost(&self) -> u32 {
        let expanded = self.aarch64.iter().chain(self.x86_64.iter()).filter_map(|lowering| match lowering {
            Lowering::Expand(expansion) => Some(expansion.insts),
            Lowering::Call => None,
        });
        expanded.max().unwrap_or(3 + self.operands.len() as u32 / 2)
    }
}

const WORDS: &[Type] = &[Type::I64; u256::LIMBS];
const WORD_PAIR: &[Type] = &[Type::I64; 2 * u256::LIMBS];
const WORD_AND_AMOUNT: &[Type] = &[Type::I64; u256::LIMBS + 1];
const WORD_TRIPLE: &[Type] = &[Type::I64; 3 * u256::LIMBS];
const FLAG: &[Type] = &[Type::I8];

const QUOTIENT_AND_REMAINDER: &[Type] = &[Type::I64; 2 * u256::LIMBS];

impl Kernel {
    pub fn info(self) -> KernelInfo {
        let expand = |insts| Some(Lowering::Expand(Expansion { insts, features: &[] }));
        let (operands, results, body, aarch64) = match self {
            Kernel::U256Add => (WORD_PAIR, WORDS, None, expand(4)),
            Kernel::U256Sub => (WORD_PAIR, WORDS, None, expand(4)),
            Kernel::U256Mul => (WORD_PAIR, WORDS, None, expand(28)),
            Kernel::U256Lt => (WORD_PAIR, FLAG, None, expand(5)),
            Kernel::U256Eq => (WORD_PAIR, FLAG, None, expand(5)),
            Kernel::U256IsZero => (WORDS, FLAG, None, expand(5)),
            Kernel::U256Shl => (WORD_AND_AMOUNT, WORDS, None, expand(29)),
            Kernel::U256Shr => (WORD_AND_AMOUNT, WORDS, None, expand(29)),
            Kernel::U256Sar => (WORD_AND_AMOUNT, WORDS, None, expand(30)),
            Kernel::U256DivRem => (
                WORD_PAIR,
                QUOTIENT_AND_REMAINDER,
                Some("__nanorust_kernel_u256_div_rem"),
                Some(Lowering::Call),
            ),
            Kernel::U256AddMod => (WORD_TRIPLE, WORDS, Some("__nanorust_kernel_u256_addmod"), Some(Lowering::Call)),
            Kernel::U256MulMod => (WORD_TRIPLE, WORDS, Some("__nanorust_kernel_u256_mulmod"), Some(Lowering::Call)),
            Kernel::U256Exp => (WORD_PAIR, WORDS, Some("__nanorust_kernel_u256_exp"), Some(Lowering::Call)),
        };
        KernelInfo {
            operands,
            results,
            body,
            aarch64,
            x86_64: None,
        }
    }

    pub fn export_code(self) -> u32 {
        match self {
            Kernel::U256Add => 1,
            Kernel::U256Sub => 2,
            Kernel::U256Mul => 3,
            Kernel::U256Lt => 4,
            Kernel::U256Eq => 5,
            Kernel::U256IsZero => 6,
            Kernel::U256Shl => 7,
            Kernel::U256Shr => 8,
            Kernel::U256Sar => 9,
            Kernel::U256DivRem => 10,
            Kernel::U256AddMod => 11,
            Kernel::U256MulMod => 12,
            Kernel::U256Exp => 13,
        }
    }

    pub fn from_export_code(code: u32) -> Option<Kernel> {
        Some(match code {
            1 => Kernel::U256Add,
            2 => Kernel::U256Sub,
            3 => Kernel::U256Mul,
            4 => Kernel::U256Lt,
            5 => Kernel::U256Eq,
            6 => Kernel::U256IsZero,
            7 => Kernel::U256Shl,
            8 => Kernel::U256Shr,
            9 => Kernel::U256Sar,
            10 => Kernel::U256DivRem,
            11 => Kernel::U256AddMod,
            12 => Kernel::U256MulMod,
            13 => Kernel::U256Exp,
            _ => return None,
        })
    }

    pub fn declared(name: &str, source_hash: u128) -> Option<Kernel> {
        let kernel = Kernel::from_name(name)?;
        let expected = match kernel {
            Kernel::U256Add
            | Kernel::U256Sub
            | Kernel::U256Mul
            | Kernel::U256Lt
            | Kernel::U256Eq
            | Kernel::U256IsZero
            | Kernel::U256Shl
            | Kernel::U256Shr
            | Kernel::U256Sar
            | Kernel::U256DivRem
            | Kernel::U256AddMod
            | Kernel::U256MulMod
            | Kernel::U256Exp => kernel_source_hash(KERNEL_U256_SOURCE),
        };
        (source_hash == expected).then_some(kernel)
    }

    pub fn is_shift(self) -> bool {
        matches!(self, Kernel::U256Shl | Kernel::U256Shr | Kernel::U256Sar)
    }

    pub fn eval(self, operands: &[u128]) -> Vec<u128> {
        let info = self.info();
        assert_eq!(operands.len(), info.operands.len(), "kernel {self} operand count");
        let word = |at: usize| u64::try_from(operands[at]).expect("i64 kernel operand");
        let limbs = |at: usize| -> [u64; u256::LIMBS] { std::array::from_fn(|index| word(at + index)) };
        let words = |out: [u64; u256::LIMBS]| out.iter().map(|limb| u128::from(*limb)).collect();
        let flag = |value: bool| vec![u128::from(value)];
        let (a, b) = (0, u256::LIMBS);
        match self {
            Kernel::U256Add => words(u256::add(limbs(a), limbs(b))),
            Kernel::U256Sub => words(u256::sub(limbs(a), limbs(b))),
            Kernel::U256Mul => words(u256::mul(limbs(a), limbs(b))),
            Kernel::U256Lt => flag(u256::lt(limbs(a), limbs(b))),
            Kernel::U256Eq => flag(u256::eq(limbs(a), limbs(b))),
            Kernel::U256IsZero => flag(u256::is_zero(limbs(a))),
            Kernel::U256Shl => words(u256::shl(limbs(a), word(b))),
            Kernel::U256Shr => words(u256::shr(limbs(a), word(b))),
            Kernel::U256Sar => words(u256::sar(limbs(a), word(b))),
            Kernel::U256DivRem => u256::div_rem(limbs(a), limbs(b)).iter().map(|limb| u128::from(*limb)).collect(),
            Kernel::U256AddMod => words(u256::addmod(limbs(a), limbs(b), limbs(2 * u256::LIMBS))),
            Kernel::U256MulMod => words(u256::mulmod(limbs(a), limbs(b), limbs(2 * u256::LIMBS))),
            Kernel::U256Exp => words(u256::exp(limbs(a), limbs(b))),
        }
    }
}
