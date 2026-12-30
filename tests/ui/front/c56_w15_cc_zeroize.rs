// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="c56_w15_cc_zeroize"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: sh -c 'cd "$1" && env PATH="$1/empty" NANORUST_SYSROOT="$(rustc --print sysroot)" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 "$2" build -j 1' _ "%t.dir" %nanorust
// RUN: "%t.dir/target/debug/c56_w15_cc_zeroize" | %FileCheck "%s" --match-full-lines
// CHECK: nonzero 1 1
// CHECK-NEXT: snapshot true
// CHECK-NEXT: archive true
// CHECK-NEXT: path count 2

use core::num::{NonZeroI32, NonZeroU8};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::sync::Arc;

trait Wipe {
    fn wipe(&mut self);
}

macro_rules! impl_wipe {
    ($($t:ty),+) => { $(
        impl Wipe for $t {
            fn wipe(&mut self) {
                const ONE: $t = match <$t>::new(1) {
                    Some(one) => one,
                    None => unreachable!(),
                };
                unsafe { core::ptr::write_volatile(self, ONE) };
            }
        }
    )+ };
}

impl_wipe!(NonZeroU8, NonZeroI32);

struct Snapshot {
    vars: Arc<[(Arc<OsStr>, Arc<OsStr>)]>,
}

impl Snapshot {
    fn capture() -> Self {
        Self {
            vars: std::env::vars_os().map(|(key, value)| (key.into(), value.into())).collect(),
        }
    }
}

struct Build {
    out: PathBuf,
}

impl Build {
    fn assemble(&self, dst: &Path, objs: &mut dyn Iterator<Item = &Path>) -> Result<usize, String> {
        let _ = dst;
        Ok(objs.count())
    }

    fn create_archive<P>(&self, output: &str, objects: P) -> Result<PathBuf, String>
    where
        P: IntoIterator,
        P::Item: AsRef<Path>,
    {
        let dst = self.out.join(output);
        let objects: Vec<P::Item> = objects.into_iter().collect();
        self.assemble(&dst, &mut objects.iter().map(AsRef::as_ref))?;
        Ok(dst)
    }
}

fn count_paths<P>(objects: P) -> usize
where
    P: IntoIterator,
    P::Item: AsRef<Path>,
{
    let objects: Vec<P::Item> = objects.into_iter().collect();
    objects.iter().map(AsRef::as_ref).count()
}

fn main() {
    let mut a = NonZeroU8::new(7).unwrap();
    let mut b = NonZeroI32::new(-5).unwrap();
    a.wipe();
    b.wipe();
    println!("nonzero {} {}", a.get(), b.get());
    let snap = Snapshot::capture();
    println!("snapshot {}", !snap.vars.is_empty());
    let build = Build { out: PathBuf::from("/tmp") };
    println!("archive {}", build.create_archive("x", vec![PathBuf::from("a.o")]).is_ok());
    println!("path count {}", count_paths(vec![PathBuf::from("a.o"), PathBuf::from("b.o")]));
}
