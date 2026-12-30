// RUN: rm -rf "%t" && mkdir -p "%t/dep/src/client" "%t/dep/src/low/generic" "%t/app/src"
// RUN: printf '[package]\nname = "w17_dep"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/dep/Cargo.toml"
// RUN: printf '[package]\nname = "c56_w17_lower_unblock_bin"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nw17_dep = { path = "../dep" }\n' > "%t/app/Cargo.toml"
// RUN: awk -v d="%t" '/^\/\/@ file / { out = d "/" $3; next } out != "" { print > out }' "%s"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w17_lower_unblock_bin" | FileCheck "%s"
// CHECK: Registry { names: RwLock { data: {"alpha": "one"}, poisoned: false, .. }, hits: RwLock { data: {"x": 3}, poisoned: false, .. } }
// CHECK: dyn RwLock { data: {"alpha": "one"}, poisoned: false, .. }
// CHECK: dyn RwLock { data: {"x": 3}, poisoned: false, .. }
// CHECK: verifier 2 depth 7
// CHECK: verifier 3 depth 1
// CHECK: wiped [0, 0, 0, 0] [0, 0, 0] 0
// CHECK: zeroized 0 [0, 0] [0, 0, 0]
// CHECK: c56-w17-lower-unblock-ok

//@ file dep/src/lib.rs
use std::marker::PhantomData;
use std::sync::Arc;

pub mod client {
    pub(super) mod builder;
}

mod low {
    mod generic {
        pub(super) mod zeroise;
    }
    pub(crate) use generic::zeroise::{zeroise, zeroise_value};
    pub use generic::zeroise::Zeroable;
}

pub use low::Zeroable;

pub struct RootStore {
    pub names: Vec<String>,
}

pub struct Verifier {
    pub count: usize,
}

impl Verifier {
    pub fn new(store: impl Into<Arc<RootStore>>) -> Arc<Verifier> {
        let store: Arc<RootStore> = store.into();
        Arc::new(Verifier { count: store.names.len() })
    }
}

pub struct ClientSide;

pub struct WantsVerifier {
    pub depth: u32,
}

pub struct WantsClientCert {
    pub depth: u32,
    pub verifier: Arc<Verifier>,
}

pub struct ConfigBuilder<S, State> {
    pub state: State,
    pub side: PhantomData<S>,
}

pub fn client_builder(depth: u32) -> ConfigBuilder<ClientSide, WantsVerifier> {
    ConfigBuilder {
        state: WantsVerifier { depth },
        side: PhantomData,
    }
}

pub fn wipe<T: Zeroable>(values: &mut [T]) {
    low::zeroise(values);
}

pub fn wipe_one<T: Zeroable>(value: &mut T) {
    low::zeroise_value(value);
}

//@ file dep/src/client/builder.rs
use std::marker::PhantomData;
use std::sync::Arc;

use crate::{ClientSide, ConfigBuilder, RootStore, Verifier, WantsClientCert, WantsVerifier};

impl ConfigBuilder<ClientSide, WantsVerifier> {
    pub fn with_root_certificates(
        self,
        root_store: impl Into<Arc<RootStore>>,
    ) -> ConfigBuilder<ClientSide, WantsClientCert> {
        self.with_webpki_verifier(Verifier::new(root_store))
    }

    pub fn with_webpki_verifier(self, verifier: Arc<Verifier>) -> ConfigBuilder<ClientSide, WantsClientCert> {
        ConfigBuilder {
            state: WantsClientCert {
                depth: self.state.depth,
                verifier,
            },
            side: PhantomData,
        }
    }
}

//@ file dep/src/low/generic/zeroise.rs
use core::mem::{size_of, size_of_val};

pub(crate) fn zeroise<T: Zeroable>(v: &mut [T]) {
    zero_bytes(v.as_mut_ptr().cast(), size_of_val(v));
}

pub(crate) fn zeroise_value<T: Zeroable>(v: &mut T) {
    zero_bytes((v as *mut T).cast(), size_of::<T>());
}

fn zero_bytes(ptr: *mut u8, len: usize) {
    unsafe { core::ptr::write_bytes(ptr, 0, len) }
}

pub trait Zeroable {}

impl Zeroable for u8 {}
impl Zeroable for u64 {}
impl Zeroable for usize {}

//@ file app/src/main.rs
use std::collections::HashMap;
use std::fmt::Debug;
use std::mem::MaybeUninit;
use std::slice::IterMut;
use std::sync::{Arc, RwLock};

use w17_dep::{RootStore, client_builder, wipe, wipe_one};

#[derive(Debug)]
struct Registry {
    names: RwLock<HashMap<Box<str>, Arc<str>>>,
    hits: RwLock<HashMap<String, u32>>,
}

trait Zeroize {
    fn zeroize(&mut self);
}

trait DefaultIsZeroes: Copy + Default {}

impl DefaultIsZeroes for u8 {}
impl DefaultIsZeroes for u64 {}

impl<Z> Zeroize for Z
where
    Z: DefaultIsZeroes,
{
    fn zeroize(&mut self) {
        *self = Z::default();
    }
}

impl<Z> Zeroize for IterMut<'_, Z>
where
    Z: Zeroize,
{
    fn zeroize(&mut self) {
        for elem in self {
            elem.zeroize();
        }
    }
}

impl<Z> Zeroize for [MaybeUninit<Z>] {
    fn zeroize(&mut self) {
        for slot in self.iter_mut() {
            *slot = MaybeUninit::zeroed();
        }
    }
}

impl<Z> Zeroize for [Z]
where
    Z: DefaultIsZeroes,
{
    fn zeroize(&mut self) {
        for slot in self.iter_mut() {
            *slot = Z::default();
        }
    }
}

impl<Z> Zeroize for Vec<Z>
where
    Z: Zeroize,
{
    fn zeroize(&mut self) {
        self.iter_mut().zeroize();
        self.clear();
        self.spare_capacity_mut().zeroize();
    }
}

fn main() {
    let registry = Registry {
        names: RwLock::new(HashMap::new()),
        hits: RwLock::new(HashMap::new()),
    };
    registry.names.write().unwrap().insert("alpha".into(), Arc::from("one"));
    registry.hits.write().unwrap().insert("x".to_string(), 3);
    println!("{:?}", registry);

    let names: &dyn Debug = &registry.names;
    let hits: &dyn Debug = &registry.hits;
    println!("dyn {:?}", names);
    println!("dyn {:?}", hits);

    let store = RootStore {
        names: vec!["a".to_string(), "b".to_string()],
    };
    let built = client_builder(7).with_root_certificates(store);
    println!("verifier {} depth {}", built.state.verifier.count, built.state.depth);
    let shared = Arc::new(RootStore {
        names: vec!["a".to_string(), "b".to_string(), "c".to_string()],
    });
    let again = client_builder(1).with_root_certificates(shared);
    println!("verifier {} depth {}", again.state.verifier.count, again.state.depth);

    let mut bytes = [1u8, 2, 3, 4];
    wipe(&mut bytes);
    let mut words = vec![5u64, 6, 7];
    wipe(&mut words[..]);
    let mut one = 9usize;
    wipe_one(&mut one);
    println!("wiped {:?} {:?} {}", bytes, words, one);

    let mut owned: Vec<u64> = vec![1, 2, 3];
    owned.zeroize();
    let mut small = [1u8, 2];
    small[..].zeroize();
    let mut tail = vec![4u64, 5, 6];
    tail.iter_mut().zeroize();
    println!("zeroized {} {:?} {:?}", owned.len(), small, tail);
    println!("c56-w17-lower-unblock-ok");
}
