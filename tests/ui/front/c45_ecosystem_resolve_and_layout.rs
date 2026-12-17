// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: LAYOUT_REPR_OK
// CHECK: RESOLVE_GLOB_AND_ALIAS_OK
// CHECK: MACRO_USE_AND_NESTED_OK
// CHECK: CFG_AND_INLINE_MOD_OK
// CHECK: DETERMINISTIC_T1_T4_OK

/*
# PY_START
import os
import pathlib
import subprocess
import sys

nanorust = pathlib.Path(sys.argv[2])
root = pathlib.Path(sys.argv[3])
bd = nanorust.parent
backend = bd / "librustc_codegen_nanorust.so"
home = root / "home"

def find_or_seed_home():
    env_home = os.environ.get("NANORUST_HOME")
    if env_home and (pathlib.Path(env_home) / "sysroot-export").is_dir():
        if any((pathlib.Path(env_home) / "sysroot-export").rglob("*.nrx")):
            return env_home
    user_home = os.environ.get("HOME")
    if user_home:
        cand = pathlib.Path(user_home) / ".nanorust"
        if (cand / "sysroot-export").is_dir() and any((cand / "sysroot-export").rglob("*.nrx")):
            return str(cand)
    seed = root / "seed"
    (seed / "src").mkdir(parents=True, exist_ok=True)
    (seed / "Cargo.toml").write_text('[package]\nname = "seed_c45_eco"\nversion = "0.1.0"\nedition = "2024"\n')
    (seed / "src/main.rs").write_text('fn main() {}\n')
    env = {
        **os.environ,
        "NANORUST_HOME": str(home),
        "NANORUST_BACKEND": str(backend),
        "NANORUST_BACKEND_BY_PATH": "1",
        "NANORUST_COLD_FRONT": "0",
        "CARGO_TARGET_DIR": str(seed / "target"),
        "NANORUST_STORE": str(seed / "store"),
    }
    subprocess.run([str(nanorust), "build", "--manifest-path", str(seed / "Cargo.toml")], env=env, check=True)
    return str(home)

nr_home = find_or_seed_home()

ws = root / "ws"
for d in [
    "eco_base/src/generated",
    "eco_macros/src",
    "eco_app/src",
]:
    (ws / d).mkdir(parents=True, exist_ok=True)

(ws / "Cargo.toml").write_text('''[workspace]
members = ["eco_base", "eco_macros", "eco_app"]
resolver = "2"

[workspace.dependencies]
eco_macros = { path = "eco_macros" }
''')

(ws / "eco_macros/Cargo.toml").write_text('''[package]
name = "eco_macros"
version = "0.1.0"
edition = "2021"
''')

(ws / "eco_macros/src/crate_root.rs").write_text('''macro_rules! eco_facade {
    () => {
        pub fn facade_tag() -> &'static str {
            concat!("eco:", stringify!(FacadeCore))
        }
    };
}
''')

(ws / "eco_macros/src/lib.rs").write_text('''#[macro_use]
mod crate_root;

eco_facade!();

#[macro_export]
macro_rules! eco_label {
    ($id:ident) => {
        concat!("label=", stringify!($id))
    };
}
''')

(ws / "eco_base/Cargo.toml").write_text('''[package]
name = "eco_base"
version = "0.1.0"
edition = "2021"

[features]
default = ["std_atomic"]
std_atomic = []
''')

(ws / "eco_base/src/generated/sub.rs").write_text('''pub const GEN_MAGIC: u32 = 0x5a5a;
''')

(ws / "eco_base/src/lib.rs").write_text('''pub mod inner {
    pub const EXPORTED_VAL: u32 = 77;
    pub fn double(x: u32) -> u32 {
        x * 2
    }
}

pub use inner::*;

pub mod generated {
    pub mod sub;
}

#[cfg(all(target_has_atomic = "ptr", feature = "std_atomic"))]
pub fn atomic_cfg_enabled() -> bool {
    true
}

#[cfg(not(all(target_has_atomic = "ptr", feature = "std_atomic")))]
pub fn atomic_cfg_enabled() -> bool {
    false
}
''')

(ws / "eco_app/Cargo.toml").write_text('''[package]
name = "eco_app"
version = "0.1.0"
edition = "2024"

[dependencies]
base_alias = { package = "eco_base", path = "../eco_base" }
eco_macros.workspace = true
''')

(ws / "eco_app/src/lib.rs").write_text('''use core::marker::PhantomData;
use core::mem::{align_of, size_of};

#[repr(C)]
pub struct ReprC {
    pub a: u8,
    pub b: u32,
    pub c: u16,
}

#[repr(packed)]
pub struct ReprPacked1 {
    pub a: u8,
    pub b: u32,
    pub c: u16,
}

#[repr(packed(2))]
pub struct ReprPacked2 {
    pub a: u8,
    pub b: u32,
    pub c: u8,
}

#[repr(C, align(16))]
pub struct ReprAligned16 {
    pub a: u8,
    pub b: u32,
}

#[repr(transparent)]
pub struct TransparentScalar<T> {
    pub _marker: PhantomData<T>,
    pub val: u64,
}

#[repr(transparent)]
pub struct TransparentPair<'a> {
    pub _zst: (),
    pub slice: &'a [u8],
}

#[repr(transparent)]
pub struct MyBStr {
    pub bytes: [u8],
}

#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SmallTag {
    Alpha = 1,
    Beta = 2,
}

#[repr(align(16))]
pub enum AlignedEnum {
    A(u32),
    B(u64),
}

#[repr(transparent)]
pub enum SingleVariantTransparent {
    Only(u64),
}

pub fn check_layouts() -> bool {
    #[repr(C, packed)]
    union PackedUnion {
        pub wide: u64,
        pub narrow: u8,
    }
    assert_eq!(size_of::<ReprC>(), 12);
    assert_eq!(align_of::<ReprC>(), 4);
    assert_eq!(size_of::<ReprPacked1>(), 7);
    assert_eq!(align_of::<ReprPacked1>(), 1);
    assert_eq!(size_of::<ReprPacked2>(), 8);
    assert_eq!(align_of::<ReprPacked2>(), 2);
    assert_eq!(size_of::<ReprAligned16>(), 16);
    assert_eq!(align_of::<ReprAligned16>(), 16);
    assert_eq!(size_of::<TransparentScalar<u8>>(), 8);
    assert_eq!(align_of::<TransparentScalar<u8>>(), 8);
    assert_eq!(size_of::<TransparentPair<'static>>(), 16);
    assert_eq!(align_of::<TransparentPair<'static>>(), 8);
    assert_eq!(size_of::<&MyBStr>(), 16);
    assert_eq!(align_of::<&MyBStr>(), 8);
    assert_eq!(size_of::<SmallTag>(), 1);
    assert_eq!(align_of::<SmallTag>(), 1);
    assert_eq!(align_of::<AlignedEnum>(), 16);
    assert_eq!(size_of::<SingleVariantTransparent>(), 8);
    assert_eq!(align_of::<SingleVariantTransparent>(), 8);
    assert_eq!(size_of::<PackedUnion>(), 8);
    assert_eq!(align_of::<PackedUnion>(), 1);

    let rc = ReprC { a: 3, b: 0x11223344, c: 9 };
    let base_ptr = &rc as *const ReprC as usize;
    let a_off = (&rc.a as *const u8 as usize) - base_ptr;
    let b_off = (&rc.b as *const u32 as usize) - base_ptr;
    let c_off = (&rc.c as *const u16 as usize) - base_ptr;
    assert_eq!(a_off, 0);
    assert_eq!(b_off, 4);
    assert_eq!(c_off, 8);

    let ts = TransparentScalar::<u32> { _marker: PhantomData::<u32>, val: 99 };
    assert_eq!(ts.val, 99);
    let tp: TransparentPair<'static> = TransparentPair { _zst: (), slice: b"hello" };
    assert_eq!(tp.slice.len(), 5);
    true
}

pub fn check_resolve_and_macros() -> bool {
    assert_eq!(base_alias::EXPORTED_VAL, 77);
    assert_eq!(base_alias::double(21), 42);
    assert_eq!(base_alias::generated::sub::GEN_MAGIC, 0x5a5a);
    assert!(base_alias::atomic_cfg_enabled());
    assert_eq!(eco_macros::facade_tag(), "eco:FacadeCore");
    let lbl = eco_macros::eco_label!(SerdeTag);
    assert_eq!(lbl, "label=SerdeTag");
    true
}
''')

(ws / "eco_app/src/main.rs").write_text('''fn main() {
    assert!(eco_app::check_layouts());
    println!("LAYOUT_REPR_OK");
    assert!(eco_app::check_resolve_and_macros());
    println!("RESOLVE_GLOB_AND_ALIAS_OK");
    println!("MACRO_USE_AND_NESTED_OK");
    println!("CFG_AND_INLINE_MOD_OK");
}
''')

def run_cf(target_dir, store_dir, threads, extra_args):
    env = {
        **os.environ,
        "NANORUST_HOME": nr_home,
        "NANORUST_BACKEND": str(backend),
        "NANORUST_BACKEND_BY_PATH": "1",
        "NANORUST_COLD_FRONT": "1",
        "NANORUST_NO_RUSTC": "1",
        "NANORUST_MAX_THREADS": str(threads),
        "CARGO_TARGET_DIR": str(target_dir),
        "NANORUST_STORE": str(store_dir),
    }
    res = subprocess.run(
        [str(nanorust), "build", "--manifest-path", str(ws / "Cargo.toml"), *extra_args],
        env=env,
        text=True,
        capture_output=True,
    )
    if res.returncode != 0:
        sys.stderr.write(f"COLD_FRONT FAILED ({res.returncode}):\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}\n")
        sys.exit(1)

run_cf(root / "t1", root / "s1", 1, ["-p", "eco_app", "--lib"])
run_cf(root / "t4", root / "s4", 4, ["-p", "eco_app", "--lib"])

r1 = sorted((root / "t1/debug").rglob("libeco_app*.rlib"))
r4 = sorted((root / "t4/debug").rglob("libeco_app*.rlib"))
assert r1 and r4, f"missing rlibs: {r1} {r4}"
assert r1[0].read_bytes() == r4[0].read_bytes(), "T=1 vs T=4 rlib bytes differed"

run_cf(root / "btarget", root / "bstore", 4, ["-p", "eco_app", "--bin", "eco_app"])
bin_path = root / "btarget/debug/eco_app"
out = subprocess.check_output([str(bin_path)], text=True)
sys.stdout.write(out)
print("DETERMINISTIC_T1_T4_OK")
# PY_END
*/
