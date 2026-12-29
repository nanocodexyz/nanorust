// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="arc_generic_clone"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/let copy = shared.clone();/let copy: bool = shared.clone();/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::sync::Arc;

pub trait Resource {}

pub struct Handle<T: Resource>(Arc<T>);

pub fn pair<T: Resource>(value: T) -> (Handle<T>, Handle<T>) {
    let shared = Arc::new(value);
    let copy = shared.clone();
    (Handle(copy), Handle(shared))
}

impl<T: Resource> Handle<T> {
    pub fn duplicate(&self) -> Self {
        Self(self.0.clone())
    }
}

pub struct Device;

impl Resource for Device {}

pub fn open() -> Handle<Device> {
    let (first, _) = pair(Device);
    first.duplicate()
}
