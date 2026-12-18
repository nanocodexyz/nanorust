// RUN: rm -rf "%t" && mkdir -p "%t"
// RUN: grep -v '^//' "%s" > "%t/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); nf="$bd/nanorust-front"; sysroot=$(find "${NANORUST_HOME:-$HOME/.nanorust}/sysroot-export" -name "std-*.nrx" -printf "%h\n" | head -n 1); out=$("$nf" compile-crate "$2/lib.rs" --crate c53_stdlib_iter_utf16_vecdeque --edition 2024 --deps "$sysroot" --emit-obj "$2/out.o" --strict -v); echo "$out" | grep -q "sig_err=0 refused=0"; echo "$out" | grep -q "unresolved_ext=0"; test -s "$2/out.o"; echo "c53-stdlib-iter-utf16-vecdeque-ok"' _ "%nanorust" "%t" | %FileCheck "%s"
// CHECK: c53-stdlib-iter-utf16-vecdeque-ok

use std::any::Any;
use std::borrow::{Borrow, ToOwned};

#[derive(PartialEq, Eq)]
pub struct PairKey {
    pub a: u64,
    pub b: u32,
}
use std::cell::Cell;
use std::collections::VecDeque;
use std::ffi::OsStr;
use std::fmt::Display;
use std::num::NonZero;
use std::rc::Rc;
use std::sync::Arc;

pub fn test_iter_adapters(xs: &[u32], ys: &[u32]) -> usize {
    let mut sw = xs.iter().copied().skip_while(|&x| x < 3);
    let (lo, _) = sw.size_hint();
    let first = sw.next().unwrap_or(0) as usize;
    let _ = sw.advance_by(1);
    let eq = xs.iter().copied().eq(ys.iter().copied());
    let ne = xs.iter().copied().ne(ys.iter().copied());
    let ord = xs.iter().copied().cmp(ys.iter().copied());
    let folded: Result<u32, u32> = xs.iter().copied().try_fold(0u32, |acc, v| Ok(acc.wrapping_add(v)));
    let (left, right): (Vec<u32>, Vec<u32>) = xs.iter().copied().map(|v| (v, v + 1)).unzip();
    let rev_b = "abc".bytes().rev().next().unwrap_or(0) as usize;
    let sw_ok = xs.starts_with(ys);
    let mut parts = 0usize;
    for chunk in b"a,b,c".split_inclusive(|&b| b == b',') {
        parts += chunk.len();
    }
    lo + first + usize::from(eq) + usize::from(ne) + usize::from(ord.is_eq())
        + folded.unwrap_or(0) as usize + left.len() + right.len() + rev_b + usize::from(sw_ok) + parts
}

pub fn test_utf16_and_strings(s: &str) -> usize {
    let mut units = Vec::new();
    for u in s.encode_utf16() {
        units.push(u);
    }
    let mut cbuf = [0u16; 2];
    let enc = 'A'.encode_utf16(&mut cbuf).len();
    let mut dec_count = 0usize;
    for r in char::decode_utf16(units.iter().copied()) {
        match r {
            Ok(_) => dec_count += 1,
            Err(e) => dec_count += usize::from(e.unpaired_surrogate() != 0),
        }
    }
    let mut words = 0usize;
    for w in s.split_ascii_whitespace() {
        words += w.len();
    }
    let trimmed = s.trim_ascii().trim_ascii_start().trim_ascii_end();
    let split_ok = trimmed.split_at_checked(0).is_some();
    let mut owned = String::new();
    "hello".clone_into(&mut owned);
    owned.insert(0, '!');
    let _removed = owned.remove(0);
    owned.shrink_to_fit();
    let mut bytes = vec![1u8, 2, 3];
    bytes.extend_from_within(..2);
    let _ptr = bytes.as_ptr();
    enc + dec_count + words + usize::from(split_ok) + owned.len() + bytes.len()
}

pub fn test_vecdeque_defaults_misc(d: &dyn Display, nz1: NonZero<usize>, nz2: NonZero<usize>) -> usize {
    let mut vd = VecDeque::<u8>::new();
    vd.extend(&[10u8, 20, 30, 40][..]);
    let (s1, s2) = vd.as_slices();
    let slice_tot = s1.len() + s2.len();
    let mut drained = 0usize;
    for b in vd.drain(..2) {
        drained += b as usize;
    }
    let rem = vd.remove(0).unwrap_or(0) as usize;
    let c: Cell<u32> = Cell::default();
    let bs: Box<str> = Box::default();
    let os: &OsStr = Default::default();
    let rc_s: Rc<[u8]> = Rc::default();
    let arc_s: Arc<str> = Arc::from("hi");
    let borrowed: &str = arc_s.borrow();
    let disp = d.to_string();
    let cmp_nz = nz1.partial_cmp(&nz2).is_some();
    let r = 1u32..=5u32;
    let st = *r.start() as usize;
    let e2 = 2.0f64.exp2() as usize;
    let v_from_arr: Vec<String> = Vec::from(["one".to_string()]);
    let ks1 = [PairKey { a: 1, b: 2 }, PairKey { a: 3, b: 4 }];
    let ks2 = [PairKey { a: 1, b: 2 }, PairKey { a: 3, b: 4 }];
    let keys_eq = ks1.iter().eq(ks2.iter());
    let any_val: &dyn Any = &42u64;
    let dc = any_val.downcast_ref::<u64>().copied().unwrap_or(0) as usize;
    slice_tot + drained + rem + c.get() as usize + bs.len() + os.len() + rc_s.len()
        + borrowed.len() + disp.len() + usize::from(cmp_nz) + st + e2 + v_from_arr.len()
        + usize::from(keys_eq) + dc
}
