// RUN: rm -rf "%t" && mkdir -p "%t"
// RUN: cp "%S/Inputs/const_receiver_dep.rs" "%t/dep.rs"
// RUN: grep -v '^//' "%s" > "%t/app.rs"
// RUN: sh -c 'set -eu; nf="$(dirname "$1")/nanorust-front"; "$nf" compile-crate "$2/dep.rs" --crate const_receiver_dep --no-sysroot --edition 2024 --emit-nrx "$2/dep.nrx"; "$nf" compile-crate "$2/app.rs" --crate const_receiver_app --no-sysroot --edition 2024 --extern "const_receiver_dep=$2/dep.nrx" --emit-ir "$2/app.ir"' _ "%nanorust" "%t"
// RUN: FileCheck "%s" --check-prefix=IR < "%t/app.ir"

// IR-LABEL: func f{{[0-9]+}} "cross_aliased"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "cross_const"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "cross_const_fn"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "cross_const_size_plus"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 8
// IR-LABEL: func f{{[0-9]+}} "cross_const_sum"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 8
// IR-LABEL: func f{{[0-9]+}} "cross_instance"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "cross_qself"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "cross_qself_fn"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "same_const"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "same_const_fn"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "same_const_size_plus"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 8
// IR-LABEL: func f{{[0-9]+}} "same_const_sum"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 8
// IR-LABEL: func f{{[0-9]+}} "same_instance"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "same_pair37"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 73
// IR-LABEL: func f{{[0-9]+}} "same_pair73"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 37
// IR-LABEL: func f{{[0-9]+}} "same_qself"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "same_qself_fn"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 7
// IR-LABEL: func f{{[0-9]+}} "same_swap_fn37"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 37
// IR-LABEL: func f{{[0-9]+}} "same_swap_fn73"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 73
// IR-LABEL: func f{{[0-9]+}} "self_const"
// IR-NEXT: block0:
// IR-NEXT:   v{{[0-9]+}} = iconst.i64 3

#![no_std]

use const_receiver_dep::X as DepX;

struct X<const N: usize>;

impl<const N: usize> X<N> {
    const SIZE: usize = N;
    const OTHER: usize = X::<7>::SIZE;
    const SELF_OTHER: usize = Self::SIZE;

    const fn size() -> usize {
        N
    }

    const OTHER_FN: usize = X::<7>::size();

    const fn sum() -> usize {
        N + 1
    }

    const OTHER_SUM: usize = X::<7>::sum();

    const fn size_plus() -> usize {
        Self::size() + 1
    }

    const OTHER_SIZE_PLUS: usize = X::<7>::size_plus();

    const fn with_self(self) -> usize {
        N
    }

    const OTHER_SELF: usize = X::<7>.with_self();

    const QSELF: usize = <X<7>>::SIZE;
    const QSELF_FN: usize = <X<7>>::size();

    const ALIASED: usize = Alias::<7>::SIZE;
}

type Alias<const N: usize> = X<N>;

struct Pair<const A: usize, const B: usize>;

impl<const A: usize, const B: usize> Pair<A, B> {
    const VALUE: usize = A * 10 + B;
    const SWAP: usize = Pair::<B, A>::VALUE;

    const fn swapped() -> usize {
        Pair::<B, A>::VALUE
    }

    const SWAP_FN: usize = Pair::<B, A>::swapped();
}

#[no_mangle]
pub extern "C" fn cross_const_size_plus() -> usize {
    DepX::<3>::OTHER_SIZE_PLUS
}

#[no_mangle]
pub extern "C" fn cross_qself() -> usize {
    DepX::<3>::QSELF
}

#[no_mangle]
pub extern "C" fn cross_qself_fn() -> usize {
    DepX::<3>::QSELF_FN
}

#[no_mangle]
pub extern "C" fn cross_aliased() -> usize {
    DepX::<3>::ALIASED
}

#[no_mangle]
pub extern "C" fn same_const_size_plus() -> usize {
    X::<3>::OTHER_SIZE_PLUS
}

#[no_mangle]
pub extern "C" fn same_qself() -> usize {
    X::<3>::QSELF
}

#[no_mangle]
pub extern "C" fn same_qself_fn() -> usize {
    X::<3>::QSELF_FN
}

#[no_mangle]
pub extern "C" fn same_const() -> usize {
    X::<3>::OTHER
}

#[no_mangle]
pub extern "C" fn same_const_fn() -> usize {
    X::<3>::OTHER_FN
}

#[no_mangle]
pub extern "C" fn same_const_sum() -> usize {
    X::<3>::OTHER_SUM
}

#[no_mangle]
pub extern "C" fn cross_const() -> usize {
    DepX::<3>::OTHER
}

#[no_mangle]
pub extern "C" fn cross_const_fn() -> usize {
    DepX::<3>::OTHER_FN
}

#[no_mangle]
pub extern "C" fn cross_const_sum() -> usize {
    DepX::<3>::OTHER_SUM
}

#[no_mangle]
pub extern "C" fn self_const() -> usize {
    X::<3>::SELF_OTHER
}

#[no_mangle]
pub extern "C" fn same_instance() -> usize {
    X::<3>::OTHER_SELF
}

#[no_mangle]
pub extern "C" fn cross_instance() -> usize {
    DepX::<3>::OTHER_SELF
}

#[no_mangle]
pub extern "C" fn same_pair37() -> usize {
    Pair::<3, 7>::SWAP
}

#[no_mangle]
pub extern "C" fn same_pair73() -> usize {
    Pair::<7, 3>::SWAP
}



#[no_mangle]
pub extern "C" fn same_swap_fn37() -> usize {
    Pair::<3, 7>::SWAP_FN
}

#[no_mangle]
pub extern "C" fn same_swap_fn73() -> usize {
    Pair::<7, 3>::SWAP_FN
}


