#![no_std]

pub struct X<const N: usize>;

impl<const N: usize> X<N> {
    pub const SIZE: usize = N;
    pub const OTHER: usize = X::<7>::SIZE;

    pub const fn size() -> usize {
        N
    }

    pub const OTHER_FN: usize = X::<7>::size();

    pub const fn sum() -> usize {
        N + 1
    }

    pub const OTHER_SUM: usize = X::<7>::sum();

    pub const fn size_plus() -> usize {
        Self::size() + 1
    }

    pub const OTHER_SIZE_PLUS: usize = X::<7>::size_plus();

    pub const fn with_self(self) -> usize {
        N
    }

    pub const OTHER_SELF: usize = X::<7>.with_self();

    pub const QSELF: usize = <X<7>>::SIZE;
    pub const QSELF_FN: usize = <X<7>>::size();

    pub const ALIASED: usize = DepAlias::<7>::SIZE;
}

pub type DepAlias<const N: usize> = X<N>;

