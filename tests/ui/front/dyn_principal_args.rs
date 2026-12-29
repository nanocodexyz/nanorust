// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="dyn_principal_args"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs"
// RUN: cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/push(7u16)/push(false)/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::send: Type("mismatched types: expected u16, found bool"
// RUN: sed 's/-> u16/-> bool/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=RETURN
// RETURN: crate::read: Type("mismatched types: expected bool, found u16"

pub trait Listener<T> {
    fn notify(&self);
    fn push(&self, value: T);
    fn current(&self) -> T;
}

pub fn dispatch<T>(slot: Option<&dyn Listener<T>>) {
    if let Some(listener) = slot {
        listener.notify();
    }
}

pub fn send(listener: &dyn Listener<u16>) {
    listener.push(7u16);
}

pub fn read(listener: &dyn Listener<u16>) -> u16 {
    listener.current()
}
