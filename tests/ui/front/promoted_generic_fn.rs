// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="promoted_generic_fn"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: awk 'BEGIN { for (i = 0; i < 256; ++i) print "struct Marker" i ";" }' >> "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/promoted_generic_fn"

use std::marker::PhantomData;

struct Callback(fn(*mut ()) -> usize);

fn size<T>(_raw: *mut T) -> usize {
    std::mem::size_of::<T>()
}

fn erased<T>(raw: *mut ()) -> usize {
    size(raw.cast::<T>())
}

struct Provider<T>(PhantomData<T>);

impl<T> Provider<T> {
    const CALLBACK: &'static Callback = &Callback(erased::<T>);
}

fn get<T>() -> &'static Callback {
    Provider::<T>::CALLBACK
}

fn main() {
    let a = get::<u16>();
    let b = get::<u64>();
    assert_eq!((a.0)(std::ptr::null_mut()), 2);
    assert_eq!((b.0)(std::ptr::null_mut()), 8);
}
