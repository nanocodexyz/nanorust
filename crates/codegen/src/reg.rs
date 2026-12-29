use nanorust_index::Idx;
use std::fmt;

pub const PREG_COUNT: usize = 64;
pub const PREGS_PER_CLASS: u8 = 32;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum RegClass {
    Int,
    Float,
}

pub const REG_CLASSES: [RegClass; 2] = [RegClass::Int, RegClass::Float];

impl RegClass {
    pub fn index(self) -> usize {
        self as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct VReg(pub u32);

impl VReg {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

impl Idx for VReg {
    #[inline]
    fn new(index: usize) -> VReg {
        VReg(index as u32)
    }

    #[inline]
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PReg(u8);

impl PReg {
    pub fn new(class: RegClass, hardware: u8) -> PReg {
        assert!(hardware < PREGS_PER_CLASS);
        PReg(class.index() as u8 * PREGS_PER_CLASS + hardware)
    }

    pub fn class(self) -> RegClass {
        if self.0 < PREGS_PER_CLASS { RegClass::Int } else { RegClass::Float }
    }

    pub fn hardware(self) -> u8 {
        self.0 % PREGS_PER_CLASS
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }

    pub fn from_index(index: usize) -> PReg {
        assert!(index < PREG_COUNT);
        PReg(index as u8)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Reg {
    Virtual(VReg),
    Physical(PReg),
}

impl Reg {
    pub fn as_virtual(self) -> Option<VReg> {
        match self {
            Reg::Virtual(vreg) => Some(vreg),
            Reg::Physical(_) => None,
        }
    }

    pub fn as_physical(self) -> Option<PReg> {
        match self {
            Reg::Physical(preg) => Some(preg),
            Reg::Virtual(_) => None,
        }
    }
}

impl fmt::Display for Reg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Reg::Virtual(vreg) => write!(f, "v{}", vreg.0),
            Reg::Physical(preg) => write!(f, "p{}", preg.0),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct PRegSet(pub u64);

impl PRegSet {
    pub const EMPTY: PRegSet = PRegSet(0);

    pub fn with(self, preg: PReg) -> PRegSet {
        PRegSet(self.0 | (1u64 << preg.index()))
    }

    pub fn insert(&mut self, preg: PReg) {
        self.0 |= 1u64 << preg.index();
    }

    pub fn contains(self, preg: PReg) -> bool {
        self.0 & (1u64 << preg.index()) != 0
    }

    pub fn union(self, other: PRegSet) -> PRegSet {
        PRegSet(self.0 | other.0)
    }

    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub fn iter(self) -> impl Iterator<Item = PReg> {
        let mut bits = self.0;
        std::iter::from_fn(move || {
            if bits == 0 {
                return None;
            }
            let index = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            Some(PReg::from_index(index))
        })
    }
}
