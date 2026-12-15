// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/ext_dep/src" "%t.dir/app/src" "%t.dir/home"
// RUN: printf '[package]\nname = "ext_dep"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/ext_dep/Cargo.toml"
// RUN: sh -c 'for l in "$@"; do echo "$l"; done' _ \
// RUN:   '#[derive(Clone, Debug, PartialEq, Eq, Default)]' \
// RUN:   'pub struct Pair<A, B> {' \
// RUN:   '    pub first: A,' \
// RUN:   '    pub second: B,' \
// RUN:   '}' \
// RUN:   'impl<A, B> Pair<A, B> {' \
// RUN:   '    pub fn new(first: A, second: B) -> Self { Self { first, second } }' \
// RUN:   '    pub fn swap(self) -> Pair<B, A> { Pair { first: self.second, second: self.first } }' \
// RUN:   '}' \
// RUN:   '#[derive(Clone, Debug, PartialEq, Eq)]' \
// RUN:   'pub enum Outcome<T, E> { Good(T), Bad(E) }' \
// RUN:   'impl<T, E> Outcome<T, E> {' \
// RUN:   '    pub fn is_good(&self) -> bool { matches!(self, Outcome::Good(_)) }' \
// RUN:   '    pub fn good_or(self, fallback: T) -> T { match self { Outcome::Good(v) => v, Outcome::Bad(_) => fallback } }' \
// RUN:   '}' \
// RUN:   'pub trait Summarize { fn summary(&self) -> String; }' \
// RUN:   'impl Summarize for Pair<i32, i32> {' \
// RUN:   '    fn summary(&self) -> String { format!("{}:{}", self.first, self.second) }' \
// RUN:   '}' \
// RUN:   'pub fn make_items(n: usize) -> Result<Vec<String>, String> {' \
// RUN:   '    if n == 0 { return Err(String::from("empty")); }' \
// RUN:   '    let mut out = Vec::new();' \
// RUN:   '    for i in 0..n { out.push(format!("item-{i}")); }' \
// RUN:   '    Ok(out)' \
// RUN:   '}' \
// RUN:   'pub fn find_even(xs: &[i32]) -> Option<i32> {' \
// RUN:   '    for &x in xs { if x % 2 == 0 { return Some(x); } }' \
// RUN:   '    None' \
// RUN:   '}' \
// RUN:   'pub fn wrap_items<T: Clone>(xs: &[T]) -> Vec<Outcome<T, String>> {' \
// RUN:   '    let mut out = Vec::new();' \
// RUN:   '    for x in xs { out.push(Outcome::Good(x.clone())); }' \
// RUN:   '    out' \
// RUN:   '}' \
// RUN:   > "%t.dir/ext_dep/src/sub.rs"
// RUN: sh -c 'for l in "$@"; do echo "$l"; done' _ \
// RUN:   'use crate::sub::Pair;' \
// RUN:   'pub trait WireCodec { fn to_wire(&self) -> String; }' \
// RUN:   'macro_rules! impl_wire_scalar {' \
// RUN:   '    ($t:ty) => {' \
// RUN:   '        impl WireCodec for $t {' \
// RUN:   '            fn to_wire(&self) -> String { format!("{self}") }' \
// RUN:   '        }' \
// RUN:   '    };' \
// RUN:   '}' \
// RUN:   'impl_wire_scalar!(i32);' \
// RUN:   'impl_wire_scalar!(u64);' \
// RUN:   'impl<A: WireCodec, B: WireCodec> WireCodec for Pair<A, B> {' \
// RUN:   '    fn to_wire(&self) -> String {' \
// RUN:   '        format!("({},{})", self.first.to_wire(), self.second.to_wire())' \
// RUN:   '    }' \
// RUN:   '}' \
// RUN:   'pub fn encode_pair<A: WireCodec, B: WireCodec>(p: &Pair<A, B>) -> String { p.to_wire() }' \
// RUN:   > "%t.dir/ext_dep/src/codec.rs"
// RUN: printf 'pub mod sub;\npub mod codec;\npub use sub::*;\npub use sub::Pair as AliasedPair;\npub use codec::{WireCodec, encode_pair};\n' > "%t.dir/ext_dep/src/lib.rs"
// RUN: printf '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\next_dep = { path = "../ext_dep" }\n' > "%t.dir/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/app/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/app/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/app" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build -p ext_dep' _ %nanorust-ir "%t.dir"
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/app" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build -p app' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/app/target/debug/app" | FileCheck "%s"
// CHECK: EXT_RLIB_BRIDGE_OK

use ext_dep::*;

fn main() {
    let p: AliasedPair<i32, i32> = Pair::new(10, 20);
    let p2 = p.clone();
    assert_eq!(p, p2);
    assert_eq!(p.summary(), "10:20");

    let def_pair: Pair<i32, u64> = Pair::default();
    assert_eq!(def_pair.first, 0);
    assert_eq!(def_pair.second, 0);

    let wire = encode_pair(&Pair::new(7i32, 99u64));
    assert_eq!(wire, "(7,99)");

    let swapped = p.swap();
    assert_eq!(swapped.first, 20);
    assert_eq!(swapped.second, 10);

    let good: Outcome<i32, String> = Outcome::Good(42);
    assert!(good.is_good());
    assert_eq!(good.good_or(0), 42);

    let bad: Outcome<i32, String> = Outcome::Bad(String::from("nope"));
    assert!(!bad.is_good());
    assert_eq!(bad.good_or(7), 7);

    let items = make_items(3).unwrap();
    assert_eq!(items.len(), 3);
    assert_eq!(items[0], "item-0");
    assert_eq!(items[2], "item-2");
    assert!(make_items(0).is_err());

    assert_eq!(find_even(&[1, 3, 4, 5]), Some(4));
    assert_eq!(find_even(&[1, 3, 5]), None);

    let wrapped = wrap_items(&[10i32, 20i32]);
    assert_eq!(wrapped.len(), 2);
    assert!(wrapped[0].is_good());

    println!("EXT_RLIB_BRIDGE_OK");
}
