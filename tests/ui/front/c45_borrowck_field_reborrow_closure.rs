// RUN: rm -rf "%t" && mkdir -p "%t/src"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); td=$(dirname "$bd"); root=$(dirname "$td"); printf "[package]\nname = \"c45_bc_ui\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nnanorust-front = { path = \"${root}/crates/front\" }\n" > "$2/Cargo.toml"; cp "$3" "$2/src/main.rs"; CARGO_BUILD_JOBS=2 CARGO_TARGET_DIR="$td" cargo run --release --manifest-path "$2/Cargo.toml"' _ "%nanorust" "%t" "%s" | FileCheck "%s"
// CHECK: c45-borrowck-field-reborrow-closure-ok

use nanorust_front::borrowck::{self, BorrowError, BorrowErrorKind};
use nanorust_front::check::Cx;
use nanorust_front::collect::{Items, collect, lower_signatures};
use nanorust_front::program;
use nanorust_front::world::World;

fn check_code(src: &str) -> (World, Vec<BorrowError>) {
    let sf = program::parse_file("c45_bc.rs", src.to_string()).expect("parse");
    let mut world = World::new();
    let mut items = Items {
        skip_keys: true,
        ..Items::default()
    };
    let root_node = sf.file.ast.root();
    items.push_file(sf, String::new());
    let mut no_load = |_: &str, _: &str, _: &str| None;
    collect(&mut world, &mut items, 0, root_node, 0, &mut no_load).expect("collect");
    lower_signatures(&mut world, &mut items).expect("lower_signatures");
    let mut checked = Vec::new();
    for def in items.bodies.clone() {
        let mut cx = Cx::new(&mut world, &items, def);
        let res = cx.check_fn();
        let (t, _) = cx.into_parts();
        if let Err(e) = res {
            panic!("typeck failed on {}: {:?}", world.name(def), e);
        }
        checked.push(t);
    }
    let errs_a = borrowck::check_world_bodies(&world, &items.files, &checked);
    let errs_b = borrowck::check_world_bodies(&world, &items.files, &checked);
    assert_eq!(errs_a, errs_b, "borrowck must be deterministic");
    for t in &checked {
        let single = borrowck::check_body(&world, items.files[t.file as usize].src(), t, t.body);
        let from_world: Vec<BorrowError> = errs_a.iter().filter(|e| e.def == t.def).cloned().collect();
        assert_eq!(single, from_world, "check_body and check_world_bodies must agree");
    }
    (world, errs_a)
}

fn assert_has_err(world: &World, errs: &[BorrowError], fn_name: &str, kind: BorrowErrorKind) {
    let found = errs.iter().any(|e| world.name(e.def) == fn_name && e.kind == kind);
    assert!(
        found,
        "expected {:?} in {}, got: {:?}",
        kind,
        fn_name,
        errs.iter().filter(|e| world.name(e.def) == fn_name).collect::<Vec<_>>()
    );
}

fn main() {
    let valid_src = r#"
mod core {
    pub mod marker {
        pub trait Copy {}
    }
}
use core::marker::Copy;
trait Clone {
    fn clone(&self) -> Self;
}
struct NonCopy { v: i32 }
struct Inner { x: NonCopy, y: NonCopy }
struct Outer { left: Inner, right: Inner }
struct SendPtr<T> { raw: *mut T }
impl<T> Copy for SendPtr<T> {}
impl<T> Clone for SendPtr<T> {
    fn clone(&self) -> Self { *self }
}

fn consume(_x: NonCopy) {}
fn read_ref(r: &i32) -> i32 { *r }
fn bump_mut(r: &mut i32, d: i32) { *r += d; }
fn call_mut_fn<F: FnMut(&mut i32)>(r: &mut i32, mut f: F) { f(r); }
fn take_shared_and_closure<F: Fn() -> i32>(r: &i32, f: F) -> i32 { *r + f() }
fn take_mut_and_closure<F: Fn() -> i32>(r: &mut NonCopy, f: F) -> i32 { r.v += f(); r.v }
fn pass_static<'a>(_m: &mut i32, s: &'a i32) -> &'a i32 { s }

fn ok_nested_disjoint_fields() -> i32 {
    let mut o = Outer {
        left: Inner { x: NonCopy { v: 1 }, y: NonCopy { v: 2 } },
        right: Inner { x: NonCopy { v: 3 }, y: NonCopy { v: 4 } },
    };
    let a = &mut o.left.x;
    let b = &mut o.left.y;
    let c = &mut o.right.x;
    let d = &mut o.right.y;
    a.v += 10;
    b.v += 20;
    c.v += 30;
    d.v += 40;
    o.left.x.v + o.left.y.v + o.right.x.v + o.right.y.v
}

fn ok_nested_partial_move() -> i32 {
    let o = Outer {
        left: Inner { x: NonCopy { v: 1 }, y: NonCopy { v: 2 } },
        right: Inner { x: NonCopy { v: 3 }, y: NonCopy { v: 4 } },
    };
    let moved_x = o.left.x;
    consume(moved_x);
    let yv = o.left.y.v;
    let rv = o.right.x.v;
    yv + rv
}

fn ok_nested_tuple_pat_move(pair: (NonCopy, NonCopy)) -> i32 {
    let (a, b) = pair;
    let sum = a.v + b.v;
    consume(a);
    consume(b);
    sum
}

fn ok_reborrow_mut_to_shared_with_closure(x: &mut i32) -> i32 {
    take_shared_and_closure(x, || *x)
}

fn ok_two_phase_free_fn_reborrow(x: &mut i32) {
    bump_mut(x, read_ref(x));
}

fn ok_fn_trait_reborrow(x: &mut i32, f: impl FnMut(&mut i32)) {
    call_mut_fn(x, f);
    *x += 1;
}

fn ok_closure_disjoint_field_capture(o: &mut Outer) -> i32 {
    take_mut_and_closure(&mut o.left.x, || o.right.y.v)
}

fn ok_closure_move_copy_and_noncopy() -> i32 {
    let a = 10i32;
    let s = NonCopy { v: 5 };
    let f = move || a + s.v;
    let r = f();
    r + a
}

fn ok_closure_fnmut_nll() -> i32 {
    let mut acc = 0;
    let mut f = || { acc += 1; };
    f();
    f();
    acc
}

fn ok_unconditional_copy_generic(p: SendPtr<NonCopy>) -> bool {
    let q = p;
    let r = p;
    q.raw == r.raw
}

fn ok_loop_scoped_reborrow(p: &mut i32) -> i32 {
    let mut i = 0;
    let mut sum = 0;
    while i < 4 {
        let r = &mut *p;
        *r += 1;
        sum += *r;
        i += 1;
    }
    sum + *p
}

fn ok_explicit_lifetime_param_not_locking_mut<'a>(m: &mut i32, s: &'a i32) -> i32 {
    let r = pass_static(m, s);
    *m += 1;
    *m + *r
}

fn ok_inner_block_non_escaping(p: &i32) -> i32 {
    let r = {
        let x = 7;
        let t = &x;
        let _ = *t;
        p
    };
    *r
}

fn ok_rebind_mut_param_local(mut p: &mut i32) -> i32 {
    let mut local = 9;
    p = &mut local;
    *p
}
"#;
    let (wv, verrs) = check_code(valid_src);
    assert!(
        verrs.is_empty(),
        "expected 0 false positives on valid_src, got: {:?}",
        verrs.iter().map(|e| (wv.name(e.def), e.kind, &e.message)).collect::<Vec<_>>()
    );

    let bad_src = r#"
struct NonCopy { v: i32 }
struct Inner { x: NonCopy, y: NonCopy }
struct Outer { left: Inner, right: Inner }
fn consume(_x: NonCopy) {}
fn take_mut_and_closure<F: Fn() -> i32>(r: &mut NonCopy, f: F) -> i32 { r.v += f(); r.v }

fn bad_same_nested_field_mut() {
    let mut o = Outer {
        left: Inner { x: NonCopy { v: 1 }, y: NonCopy { v: 2 } },
        right: Inner { x: NonCopy { v: 3 }, y: NonCopy { v: 4 } },
    };
    let a = &mut o.left.x;
    let b = &mut o.left.x;
    a.v = 1;
    b.v = 2;
}

fn bad_nested_partial_move_reuse() {
    let o = Outer {
        left: Inner { x: NonCopy { v: 1 }, y: NonCopy { v: 2 } },
        right: Inner { x: NonCopy { v: 3 }, y: NonCopy { v: 4 } },
    };
    let _x = o.left.x;
    consume(o.left.x);
}

fn bad_closure_same_field_conflict(o: &mut Outer) -> i32 {
    take_mut_and_closure(&mut o.left.x, || o.left.x.v)
}

fn bad_closure_move_use_after() {
    let s = NonCopy { v: 1 };
    let f = move || consume(s);
    consume(s);
    f();
}

fn bad_closure_fnonce_twice<F: FnOnce()>(f: F) {
    f();
    f();
}

fn bad_closure_immut_fnmut() {
    let mut x = 0;
    let f = || { x += 1; };
    f();
}

fn bad_closure_mutate_captured_while_live() -> i32 {
    let mut x = 1;
    let f = || x + 1;
    x = 2;
    f()
}

fn bad_closure_zero_param_dangling() {
    let _f = || -> &'static i32 {
        let y = 42;
        &y
    };
}

fn bad_inner_scope_dangling() -> i32 {
    let r: &i32;
    {
        let x = 42;
        r = &x;
    }
    *r
}

fn bad_block_tail_dangling() -> i32 {
    let r = {
        let x = 42;
        &x
    };
    *r
}

fn bad_if_branch_dangling(c: bool, p: &i32) -> i32 {
    let mut r = p;
    if c {
        let x = 10;
        r = &x;
    }
    *r
}

fn bad_loop_break_dangling() -> i32 {
    let r: &i32;
    loop {
        let x = 7;
        r = &x;
        break;
    }
    *r
}

fn bad_store_local_into_mut_param<'a>(out: &mut &'a i32) {
    let x = 99;
    *out = &x;
}

fn bad_loop_carried_borrow_conflict() -> i32 {
    let mut x = 1;
    let r = &x;
    let mut sum = 0;
    let mut i = 0;
    while i < 2 {
        sum += *r;
        x += 1;
        i += 1;
    }
    sum
}

fn bad_reborrow_parent_mutate(p: &mut i32) {
    let r = &mut *p;
    *p = 1;
    *r = 2;
}

fn bad_drop_while_borrowed() -> i32 {
    let s = NonCopy { v: 1 };
    let r = &s;
    consume(s);
    r.v
}
"#;
    let (wb, berrs) = check_code(bad_src);
    let expected: [(&str, BorrowErrorKind); 16] = [
        ("bad_same_nested_field_mut", BorrowErrorKind::ConflictingBorrow),
        ("bad_nested_partial_move_reuse", BorrowErrorKind::UseAfterMove),
        ("bad_closure_same_field_conflict", BorrowErrorKind::ConflictingBorrow),
        ("bad_closure_move_use_after", BorrowErrorKind::UseAfterMove),
        ("bad_closure_fnonce_twice", BorrowErrorKind::UseAfterMove),
        ("bad_closure_immut_fnmut", BorrowErrorKind::MutateImmutable),
        ("bad_closure_mutate_captured_while_live", BorrowErrorKind::ConflictingBorrow),
        ("bad_closure_zero_param_dangling", BorrowErrorKind::DanglingLocalRef),
        ("bad_inner_scope_dangling", BorrowErrorKind::DanglingLocalRef),
        ("bad_block_tail_dangling", BorrowErrorKind::DanglingLocalRef),
        ("bad_if_branch_dangling", BorrowErrorKind::DanglingLocalRef),
        ("bad_loop_break_dangling", BorrowErrorKind::DanglingLocalRef),
        ("bad_store_local_into_mut_param", BorrowErrorKind::DanglingLocalRef),
        ("bad_loop_carried_borrow_conflict", BorrowErrorKind::ConflictingBorrow),
        ("bad_reborrow_parent_mutate", BorrowErrorKind::ConflictingBorrow),
        ("bad_drop_while_borrowed", BorrowErrorKind::ConflictingBorrow),
    ];
    for (fname, kind) in expected {
        assert_has_err(&wb, &berrs, fname, kind);
    }
    println!("c45-borrowck-field-reborrow-closure-ok");
}
