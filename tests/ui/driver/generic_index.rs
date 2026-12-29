// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="generic_index"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/slots\[index\] = value/slots[index] = false/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use core::ops::{Index, IndexMut};

pub struct Slots<T>(pub Vec<T>);

impl<T> Index<usize> for Slots<T> {
    type Output = T;

    fn index(&self, index: usize) -> &T {
        &self.0[index]
    }
}

impl<T: Clone> IndexMut<usize> for Slots<T> {
    fn index_mut(&mut self, index: usize) -> &mut T {
        &mut self.0[index]
    }
}

pub fn place<T: Clone>(slots: &mut Slots<Option<T>>, index: usize, value: Option<T>) {
    slots[index] = value;
}

pub fn fetch<T>(slots: &Slots<T>, index: usize) -> &T {
    &slots[index]
}

pub fn replace(slots: &mut Slots<Option<u64>>, index: usize, value: u64) {
    place(slots, index, Some(value));
}
