// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/mac_core/src" "%t.dir/mac_facade/src" "%t.dir/top/src" "%t.dir/empty"
// RUN: printf '[workspace]\nmembers = ["mac_core", "mac_facade", "top"]\nresolver = "2"\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname = "mac_core"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/mac_core/Cargo.toml"
// RUN: printf '[package]\nname = "mac_facade"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nmac_core = { path = "../mac_core" }\n' > "%t.dir/mac_facade/Cargo.toml"
// RUN: printf '[package]\nname = "top"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nmac_facade = { path = "../mac_facade" }\n' > "%t.dir/top/Cargo.toml"
// RUN: sed '/^\/\/ mac_facade/,$d' "%s" | grep -v '^//' > "%t.dir/mac_core/src/lib.rs"
// RUN: sed -n '/^\/\/ mac_facade/,/^\/\/ top/p' "%s" | grep -v '^//' > "%t.dir/mac_facade/src/lib.rs"
// RUN: sed '1,/^\/\/ top/d' "%s" | grep -v '^//' > "%t.dir/top/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -p top -j 1
// RUN: "%t.dir/target/debug/top" | %FileCheck "%s"
// CHECK: alias_chain=14
// CHECK: assoc_alias_impl=77
// CHECK: ext_alias_default=19
// CHECK: ext_alias_explicit=23
// CHECK: macro_reexport=84
// CHECK: codex_self_param=55
// CHECK: supertrait_self_item=30

pub mod __private {
    pub enum Outcome<T, E> {
        Good(T),
        Bad(E),
    }
    impl<T, E> Outcome<T, E> {
        pub fn get_or(self, fallback: T) -> T {
            match self {
                Outcome::Good(v) => v,
                Outcome::Bad(_) => fallback,
            }
        }
    }
    pub type Res<T, E = i32> = Outcome<T, E>;
}

pub mod de {
    pub trait Deser {
        type Error;
        fn any(&mut self) -> i32;
        fn d_seq(&mut self) -> crate::__private::Res<i32, Self::Error>;
        fn d_map(&mut self) -> crate::__private::Res<i32, Self::Error>;
    }
}

#[macro_export(local_inner_macros)]
macro_rules! forward_deser {
    ($($func:ident)*) => {
        $(forward_deser_helper!{$func})*
    };
}

#[macro_export(local_inner_macros)]
macro_rules! forward_deser_helper {
    (d_seq) => {
        forward_deser_method!{d_seq}
    };
    (d_map) => {
        forward_deser_method!{d_map}
    };
}

#[macro_export]
macro_rules! forward_deser_method {
    ($func:ident) => {
        fn $func(&mut self) -> $crate::__private::Res<i32, <Self as $crate::de::Deser>::Error> {
            $crate::__private::Outcome::Good(self.any())
        }
    };
}

// mac_facade
macro_rules! facade_root {
    () => {
        pub use mac_core::{de, forward_deser, __private::{Outcome, Res}};
    };
}
facade_root!();

// top
use crate as client;

pub type TopAlias<T> = mid::MidAlias<T>;

mod mid {
    pub type MidAlias<T> = super::leaf::LeafAlias<T>;
}

mod leaf {
    pub type LeafAlias<T> = (T, T);
}

struct AssocSrc;
trait HasOut {
    type Out;
}
impl HasOut for AssocSrc {
    type Out = u32;
}
struct Wrapper<T>(T);
type AssocOutAlias = <AssocSrc as HasOut>::Out;
type WrapAlias = Wrapper<AssocOutAlias>;
impl WrapAlias {
    fn val(&self) -> u32 {
        self.0
    }
}

fn use_alias_chain(p: TopAlias<u32>) -> u32 {
    p.0 + p.1
}

fn use_ext_alias_default(v: u32) -> mac_facade::Res<u32> {
    mac_facade::Outcome::Good(v + 10)
}

fn use_ext_alias_explicit(v: u32) -> mac_facade::Res<u32, u8> {
    mac_facade::Outcome::Good(v + 20)
}

struct MyReader(i32);

impl mac_facade::de::Deser for MyReader {
    type Error = i32;
    fn any(&mut self) -> i32 {
        self.0
    }
    mac_facade::forward_deser! { d_seq d_map }
}

pub mod stream {
    pub struct HttpStream(pub i32);
    pub trait EventSource {
        fn next_val(&mut self) -> i32;
    }
}

mod impl_via_crate_alias {
    use crate::client::stream::{EventSource, HttpStream};

    impl EventSource for HttpStream {
        fn next_val(&mut self) -> i32 {
            self.0
        }
    }

    pub fn read(s: &mut crate::client::stream::HttpStream) -> i32 {
        s.next_val()
    }
}

trait BaseIter {
    type Item;
    fn next_item(&mut self) -> Option<Self::Item>;
}

trait RevIter: BaseIter {
    fn next_back_item(&mut self) -> Option<Self::Item>;
}

struct SliceIter<'a, T> {
    slice: &'a [T],
    len: usize,
}

impl<'a, T> BaseIter for SliceIter<'a, T> {
    type Item = &'a T;
    fn next_item(&mut self) -> Option<Self::Item> {
        if self.len == 0 {
            None
        } else {
            self.len -= 1;
            Some(&self.slice[0])
        }
    }
}

impl<T> RevIter for SliceIter<'_, T> {
    fn next_back_item(&mut self) -> Option<Self::Item> {
        if self.len == 0 {
            None
        } else {
            self.len -= 1;
            Some(&self.slice[self.len])
        }
    }
}

fn main() {
    let pair: TopAlias<u32> = (6, 8);
    println!("alias_chain={}", use_alias_chain(pair));

    let w: WrapAlias = Wrapper(77);
    println!("assoc_alias_impl={}", w.val());

    let d = use_ext_alias_default(9).get_or(0);
    println!("ext_alias_default={d}");

    let e = use_ext_alias_explicit(3).get_or(0);
    println!("ext_alias_explicit={e}");

    let mut r = MyReader(42);
    let m = mac_facade::de::Deser::d_seq(&mut r).get_or(0) + mac_facade::de::Deser::d_map(&mut r).get_or(0);
    println!("macro_reexport={m}");

    let mut s = stream::HttpStream(55);
    println!("codex_self_param={}", impl_via_crate_alias::read(&mut s));

    let arr = [10i32, 20, 30];
    let mut it = SliceIter { slice: &arr, len: 3 };
    println!("supertrait_self_item={}", *it.next_back_item().unwrap());
}
