// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/cache"
// RUN: env NANORUST_FNCACHE="%t.dir/cache" %rustc %backend --edition=2024 --crate-type=rlib --crate-name=dep -Copt-level=2 --cfg=stage_dep "%s" -o "%t.dir/libdep.rlib"
// RUN: env NANORUST_FNCACHE="%t.dir/cache" %rustc %backend --edition=2024 --crate-type=rlib --crate-name=crate1 -Copt-level=2 -Ccodegen-units=1 --cfg=stage_c1 --extern dep="%t.dir/libdep.rlib" "%s" -o "%t.dir/libcrate1.rlib"
// RUN: env NANORUST_FNCACHE="%t.dir/cache" %rustc %backend --edition=2024 --crate-type=rlib --crate-name=lib2 -Copt-level=2 -Ccodegen-units=1 --cfg=stage_lib2 --extern dep="%t.dir/libdep.rlib" "%s" -o "%t.dir/liblib2.rlib"
// RUN: env NANORUST_FNCACHE="%t.dir/cache" %rustc %backend --edition=2024 --crate-name=main -Copt-level=2 -L dependency="%t.dir" --extern dep="%t.dir/libdep.rlib" --extern lib2="%t.dir/liblib2.rlib" "%s" -o "%t.dir/main"
// RUN: "%t.dir/main" | %FileCheck "%s"
// CHECK: OK_TYPEID_AND_DEEP_CONST

#[cfg(stage_dep)]
pub mod api {
    use std::any::TypeId;

    pub struct TypeA(pub u64);
    pub struct TypeB(pub u64);

    pub trait Deep {
        const VAL: &'static &'static &'static &'static &'static &'static str;
    }

    impl Deep for TypeA {
        const VAL: &'static &'static &'static &'static &'static &'static str = &&&&&&"DEEP_A";
    }

    impl Deep for TypeB {
        const VAL: &'static &'static &'static &'static &'static &'static str = &&&&&&"DEEP_B";
    }

    #[inline(never)]
    pub fn sink(x: u64) -> u64 {
        std::hint::black_box(x)
    }

    pub fn generic_typeid_and_deep<T: 'static + Deep>(x: u64) -> (TypeId, &'static str, u64) {
        let tid = TypeId::of::<T>();
        let s: &'static str = *****T::VAL;
        let mut acc = x;
        acc = sink(acc.wrapping_add(1));
        acc = sink(acc.wrapping_add(2));
        acc = sink(acc.wrapping_add(3));
        acc = sink(acc.wrapping_add(4));
        acc = sink(acc.wrapping_add(5));
        acc = sink(acc.wrapping_add(6));
        acc = sink(acc.wrapping_add(7));
        acc = sink(acc.wrapping_add(8));
        (tid, s, acc)
    }
}

#[cfg(stage_c1)]
pub fn warm(x: u64) -> (std::any::TypeId, &'static str, u64) {
    dep::api::generic_typeid_and_deep::<dep::api::TypeB>(x)
}

#[cfg(stage_lib2)]
pub fn call_b(x: u64) -> (std::any::TypeId, &'static str, u64) {
    dep::api::generic_typeid_and_deep::<dep::api::TypeB>(x)
}

#[cfg(stage_lib2)]
pub fn call_any_a(x: &Option<dep::api::TypeA>) -> std::any::TypeId {
    std::any::Any::type_id(x)
}

#[cfg(stage_lib2)]
#[inline(never)]
pub fn call_deep_a() -> &'static str {
    *****<dep::api::TypeA as dep::api::Deep>::VAL
}

#[cfg(not(any(stage_dep, stage_c1, stage_lib2)))]
fn main() {
    use std::any::TypeId;
    let (tb, sb, _) = lib2::call_b(10);
    let a = Some(dep::api::TypeA(1));
    let ta_any = lib2::call_any_a(&a);
    let ta_direct = TypeId::of::<Option<dep::api::TypeA>>();
    let sa = lib2::call_deep_a();
    assert_eq!(tb, TypeId::of::<dep::api::TypeB>());
    assert_eq!(ta_any, ta_direct);
    assert_eq!(sb, "DEEP_B");
    assert_eq!(sa, "DEEP_A");
    println!("OK_TYPEID_AND_DEEP_CONST");
}
