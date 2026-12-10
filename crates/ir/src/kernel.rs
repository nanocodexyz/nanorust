use crate::types::{Type, named_enum};

pub const KERNEL_CRATE: &str = "nanorust_kernels";

named_enum!(Kernel {
    U256Add = "u256.add",
});

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Expansion {
    pub insts: u32,
    pub features: &'static [&'static str],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct KernelInfo {
    pub path: &'static str,
    pub operands: &'static [Type],
    pub results: &'static [Type],
    pub aarch64: Option<Expansion>,
    pub x86_64: Option<Expansion>,
}

impl KernelInfo {
    pub fn cost(&self) -> u32 {
        let expanded = self.aarch64.iter().chain(self.x86_64.iter()).map(|expansion| expansion.insts).max();
        expanded.unwrap_or(3 + self.operands.len() as u32 / 2)
    }
}

impl Kernel {
    pub fn info(self) -> KernelInfo {
        match self {
            Kernel::U256Add => KernelInfo {
                path: "u256::add",
                operands: &[Type::I64; 8],
                results: &[Type::I64; 4],
                aarch64: Some(Expansion { insts: 4, features: &[] }),
                x86_64: None,
            },
        }
    }

    pub fn from_path(path: &str) -> Option<Kernel> {
        Kernel::ALL.iter().copied().find(|kernel| kernel.info().path == path)
    }

    pub fn eval(self, operands: &[u128]) -> Vec<u128> {
        let info = self.info();
        assert_eq!(operands.len(), info.operands.len(), "kernel {self} operand count");
        match self {
            Kernel::U256Add => {
                let limbs = |at: usize| -> [u64; nanorust_kernels::u256::LIMBS] {
                    std::array::from_fn(|index| u64::try_from(operands[at + index]).expect("i64 kernel operand"))
                };
                let sum = nanorust_kernels::u256::add(limbs(0), limbs(nanorust_kernels::u256::LIMBS));
                sum.iter().map(|limb| u128::from(*limb)).collect()
            }
        }
    }
}
