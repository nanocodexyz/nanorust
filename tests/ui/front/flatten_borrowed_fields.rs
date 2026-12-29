// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="flatten_borrowed_fields"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/slot.handle/slot.missing/g' "%t.dir/src/lib.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: field not found on the type or through Deref

pub struct Slot<T> {
    handle: T,
}

pub struct Table<T> {
    slots: Vec<Option<Slot<T>>>,
}

impl<T> Table<T> {
    pub fn first(&self) -> Option<&T> {
        for slot in self.slots.iter().flatten() {
            return Some(&slot.handle);
        }
        None
    }

    pub fn visit_mut(&mut self, f: fn(&mut T)) {
        for slot in self.slots.iter_mut().flatten() {
            f(&mut slot.handle);
        }
    }
}
