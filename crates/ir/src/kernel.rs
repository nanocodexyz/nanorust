use crate::types::{Type, named_enum};
use nanorust_kernels::u256;

pub const KERNEL_CRATE: &str = "nanorust_kernels";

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
    pub path: &'static str,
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
const FLAG: &[Type] = &[Type::I8];

const QUOTIENT_AND_REMAINDER: &[Type] = &[Type::I64; 2 * u256::LIMBS];

impl Kernel {
    pub fn info(self) -> KernelInfo {
        let expand = |insts| Some(Lowering::Expand(Expansion { insts, features: &[] }));
        let (path, operands, results, body, aarch64) = match self {
            Kernel::U256Add => ("u256::add", WORD_PAIR, WORDS, None, expand(4)),
            Kernel::U256Sub => ("u256::sub", WORD_PAIR, WORDS, None, expand(4)),
            Kernel::U256Mul => ("u256::mul", WORD_PAIR, WORDS, None, expand(28)),
            Kernel::U256Lt => ("u256::lt", WORD_PAIR, FLAG, None, expand(5)),
            Kernel::U256Eq => ("u256::eq", WORD_PAIR, FLAG, None, expand(5)),
            Kernel::U256IsZero => ("u256::is_zero", WORDS, FLAG, None, expand(5)),
            Kernel::U256Shl => ("u256::shl", WORD_AND_AMOUNT, WORDS, None, expand(29)),
            Kernel::U256Shr => ("u256::shr", WORD_AND_AMOUNT, WORDS, None, expand(29)),
            Kernel::U256Sar => ("u256::sar", WORD_AND_AMOUNT, WORDS, None, expand(30)),
            Kernel::U256DivRem => (
                "u256::div_rem",
                WORD_PAIR,
                QUOTIENT_AND_REMAINDER,
                Some("__nanorust_kernel_u256_div_rem"),
                Some(Lowering::Call),
            ),
        };
        KernelInfo {
            path,
            operands,
            results,
            body,
            aarch64,
            x86_64: None,
        }
    }

    pub fn from_path(path: &str) -> Option<Kernel> {
        Kernel::ALL.iter().copied().find(|kernel| kernel.info().path == path)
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
        }
    }
}
