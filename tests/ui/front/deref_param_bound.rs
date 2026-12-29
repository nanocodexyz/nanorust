// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate deref_param_bound --edition 2024 --strict --emit-ir "$2/out.ir" --emit-obj "$2/out.o"' _ "%nanorust" "%t.dir" | %FileCheck "%s"
// CHECK: unresolved_ext=0 sig_err=0 refused=0
// RUN: %FileCheck "%s" --check-prefix=IR < "%t.dir/out.ir"
// IR-LABEL: ::has_items<alloc::boxed::Box<
// IR: [[ENTRY:v[0-9]+]] = load.ptr
// IR-NEXT: load.i32 {{\[}}[[ENTRY]] + 0]
// RUN: sed 's/impl<T: core::ops::Deref<Target = Entry>>/impl<T>/' "%t.dir/src/lib.rs" > "%t.dir/src/unbound.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/unbound.rs" --crate deref_param_bound --edition 2024 -v' _ "%nanorust" "%t.dir" | %FileCheck "%s" --check-prefix=MISSING
// MISSING: overloaded deref
// RUN: sed 's/core::ops::Deref<Target = Entry>/Other<Target = Entry>/' "%t.dir/src/lib.rs" > "%t.dir/src/other.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/other.rs" --crate deref_param_bound --edition 2024 -v' _ "%nanorust" "%t.dir" | %FileCheck "%s" --check-prefix=OTHER
// OTHER: overloaded deref
// RUN: sed 's/DerefMut/Deref/' "%t.dir/src/lib.rs" > "%t.dir/src/immutable.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/immutable.rs" --crate deref_param_bound --edition 2024 -v' _ "%nanorust" "%t.dir" | %FileCheck "%s" --check-prefix=IMMUTABLE
// IMMUTABLE: refused crate::write
// IMMUTABLE-SAME: overloaded deref
// RUN: sed 's/Target = u8>>(value: T) -> u8/Target = String>>(value: T) -> String/' "%t.dir/src/lib.rs" > "%t.dir/src/move.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/move.rs" --crate deref_param_bound --edition 2024 -v' _ "%nanorust" "%t.dir" | %FileCheck "%s" --check-prefix=MOVE
// MOVE: refused crate::read
// MOVE-SAME: overloaded deref

pub trait Other {
    type Target;
}

pub struct Entry {
    pub count: u32,
}

pub struct Container<T> {
    pub value: T,
}

impl<T: core::ops::Deref<Target = Entry>> Container<T> {
    pub fn has_items(&self) -> bool {
        let entry = &*self.value;
        entry.count != 0
    }
}

pub fn inspect(value: &Container<Box<Entry>>) -> bool {
    value.has_items()
}

pub fn project<T, U>(value: &T) -> &U
where
    T: core::ops::Deref<Target = U>,
{
    &**value
}

pub fn read<T: core::ops::Deref<Target = u8>>(value: T) -> u8 {
    *value
}

pub fn write<T: core::ops::DerefMut<Target = u8>>(mut value: T) {
    *value = 1u8;
}
