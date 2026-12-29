// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate stdlib_collection_calls --edition 2024 --strict --emit-ir "$2/out.ir" --emit-obj "$2/out.o"' _ "%nanorust" "%t.dir" | %FileCheck "%s"
// CHECK: unresolved_ext=0 sig_err=0 refused=0

use std::collections::BTreeMap;
use std::fmt::{Debug, Formatter};
use std::slice::Iter;

pub fn append(dst: &mut BTreeMap<String, String>, src: &mut BTreeMap<String, String>) {
    dst.append(src);
}

pub fn debug(map: &BTreeMap<String, u32>, f: &mut Formatter<'_>) -> std::fmt::Result {
    map.fmt(f)
}

pub fn extend(bytes: &mut Vec<u8>, count: usize) {
    bytes.extend(std::iter::repeat(b'0').take(count));
}

pub fn hint(iter: &Iter<'_, u32>) -> (usize, Option<usize>) {
    iter.size_hint()
}

pub fn zero_sized_hint(iter: &Iter<'_, ()>) -> (usize, Option<usize>) {
    iter.size_hint()
}

fn validate(x: &u8) -> Result<(), u8> {
    if *x == 0 { Err(1) } else { Ok(()) }
}

pub fn check(iter: &mut Iter<'_, u8>) -> Result<(), u8> {
    Iterator::try_for_each(iter, validate)
}

pub fn visit(iter: &mut Iter<'_, u8>, seen: &mut u32) -> Option<()> {
    Iterator::try_for_each(iter, |item| {
        *seen += 1;
        if *item == 0 { None } else { Some(()) }
    })
}
