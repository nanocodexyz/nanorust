// RUN: rm -rf "%t" && mkdir -p "%t/src"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); td=$(dirname "$bd"); root=$(dirname "$td"); printf "[package]\nname = \"c44_bc_ui\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nnanorust-front = { path = \"${root}/crates/front\" }\n" > "$2/Cargo.toml"; cp "$3" "$2/src/main.rs"; CARGO_BUILD_JOBS=2 CARGO_TARGET_DIR="$td" cargo run --release --manifest-path "$2/Cargo.toml"' _ "%nanorust" "%t" "%s" | FileCheck "%s"
// CHECK: c44-native-borrowck-soundness-ok

use nanorust_front::borrowck::{self, BorrowError, BorrowErrorKind};
use nanorust_front::check::Cx;
use nanorust_front::collect::{Items, collect, lower_signatures};
use nanorust_front::program;
use nanorust_front::world::World;

fn check_code(src: &str) -> (World, Vec<BorrowError>) {
    let sf = program::parse_file("borrowck_test.rs", src.to_string()).expect("parse");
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
struct NonCopy { v: i32 }
struct Pair { a: NonCopy, b: NonCopy }
#[derive(Copy, Clone)]
struct CopyPt { x: i32, y: i32 }
enum MyOpt { Some(NonCopy), None }
enum Sink { Overlay { base: NonCopy, extra: NonCopy }, Empty }
fn consume(_x: NonCopy) {}
fn consume_pair(_p: Pair) {}
fn consume_opt(_o: MyOpt) {}
fn transform(x: NonCopy) -> NonCopy { x }
fn take_mut(r: &mut i32) { *r += 1; }
fn take_two_refs(a: &i32, b: &i32) -> i32 { *a + *b }

fn ok_copy_prims(a: i32, b: bool) -> i32 {
    let c = a;
    let d = a + c;
    if b { d + a } else { c }
}
fn ok_copy_adt(p: CopyPt) -> i32 {
    let q = p;
    p.x + q.y
}
fn ok_nll_non_overlapping() -> i32 {
    let mut x = 1;
    let r1 = &mut x;
    *r1 = 10;
    let r2 = &x;
    let y = *r2;
    x = 20;
    x + y
}
fn ok_multiple_shared() -> i32 {
    let x = 7;
    let r1 = &x;
    let r2 = &x;
    take_two_refs(r1, r2)
}
fn ok_disjoint_fields() -> i32 {
    let mut p = Pair { a: NonCopy { v: 1 }, b: NonCopy { v: 2 } };
    let ra = &mut p.a;
    let rb = &mut p.b;
    ra.v += 10;
    rb.v += 20;
    p.a.v + p.b.v
}
fn ok_disjoint_fields_ref(p: &mut Pair) {
    let ra = &mut p.a;
    let rb = &mut p.b;
    ra.v = 3;
    rb.v = 4;
}
fn ok_enum_variant_disjoint(s: &mut Sink) -> i32 {
    match s {
        Sink::Overlay { base, extra } => {
            extra.v += base.v;
            extra.v
        }
        Sink::Empty => 0,
    }
}
fn ok_reborrow_calls(r: &mut i32) {
    take_mut(r);
    take_mut(r);
    *r += 1;
}
fn ok_delayed_init(c: bool) -> i32 {
    let x: i32;
    if c { x = 1; } else { x = 2; }
    x
}
fn ok_reinit_after_move() {
    let mut s = NonCopy { v: 1 };
    consume(s);
    s = NonCopy { v: 2 };
    consume(s);
}
fn ok_reinit_in_loop() {
    let mut s = NonCopy { v: 1 };
    let mut i = 0;
    while i < 3 {
        consume(s);
        s = NonCopy { v: i };
        i += 1;
    }
    consume(s);
}
fn ok_move_in_diverging_branch(c: bool) {
    let s = NonCopy { v: 1 };
    if c {
        consume(s);
        return;
    }
    consume(s);
}
fn ok_if_let_else() {
    let o = MyOpt::Some(NonCopy { v: 1 });
    if let MyOpt::Some(x) = o {
        consume(x);
    } else {
        consume_opt(o);
    }
}
fn ok_partial_move_and_reinit() {
    let mut p = Pair { a: NonCopy { v: 1 }, b: NonCopy { v: 2 } };
    let x = p.a;
    consume(x);
    let y = p.b.v;
    p.a = NonCopy { v: y };
    consume_pair(p);
}
fn ok_reassign_ref_to_param(p: &i32) -> &i32 {
    let x = 1;
    let mut r = &x;
    r = p;
    r
}
fn ok_return_param_field(p: &Pair) -> &NonCopy {
    &p.a
}
fn ok_return_param_mut_field(p: &mut Pair) -> &mut NonCopy {
    &mut p.b
}
fn ok_loop_scoped_borrow() -> i32 {
    let mut x = 0;
    let mut i = 0;
    while i < 5 {
        let r = &x;
        let v = *r;
        x = v + 1;
        i += 1;
    }
    x
}
fn ok_self_transform() {
    let mut s = NonCopy { v: 1 };
    s = transform(s);
    consume(s);
}
fn ok_fn_ptr_reborrow(x: &mut i32, f: fn(&mut i32)) {
    f(x);
    f(x);
    *x += 1;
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
struct Pair { a: NonCopy, b: NonCopy }
fn consume(_x: NonCopy) {}
fn take_two_mut(_a: &mut i32, _b: &mut i32) {}

fn bad_uam_call() {
    let s = NonCopy { v: 1 };
    consume(s);
    consume(s);
}
fn bad_uam_assign() {
    let a = NonCopy { v: 1 };
    let _b = a;
    consume(a);
}
fn bad_uam_branch(c: bool) {
    let s = NonCopy { v: 1 };
    if c { consume(s); }
    consume(s);
}
fn bad_uam_loop() {
    let s = NonCopy { v: 1 };
    let mut i = 0;
    while i < 3 {
        consume(s);
        i += 1;
    }
}
fn bad_uam_partial() {
    let p = Pair { a: NonCopy { v: 1 }, b: NonCopy { v: 2 } };
    let _x = p.a;
    consume(p.a);
}
fn bad_uam_struct_init() {
    let s = NonCopy { v: 1 };
    let _p = Pair { a: s, b: s };
}
fn bad_cb_mut_while_shared() {
    let mut x = 1;
    let r1 = &x;
    let r2 = &mut x;
    *r2 = *r1 + 1;
}
fn bad_cb_two_mut() {
    let mut x = 1;
    let r1 = &mut x;
    let r2 = &mut x;
    *r1 = 1;
    *r2 = 2;
}
fn bad_cb_call_two_mut() {
    let mut x = 1;
    take_two_mut(&mut x, &mut x);
}
fn bad_cb_read_while_mut() -> i32 {
    let mut x = 1;
    let r = &mut x;
    let y = x;
    *r = 2;
    y
}
fn bad_cb_write_while_shared() -> i32 {
    let mut x = 1;
    let r = &x;
    x = 2;
    *r
}
fn bad_cb_reborrow() {
    let mut x = 1;
    let r1 = &mut x;
    let r2 = &mut *r1;
    *r1 = 1;
    *r2 = 2;
}
fn bad_mut_local() {
    let x = 1;
    x = 2;
}
fn bad_mut_borrow_immut() {
    let x = 1;
    let r = &mut x;
    *r = 2;
}
fn bad_mut_through_ref(r: &i32) {
    *r = 5;
}
fn bad_mut_field_through_ref(p: &Pair) {
    p.a.v = 5;
}
fn bad_mut_double_ref(r: &&mut i32) {
    **r = 5;
}
fn bad_mut_delayed_twice() {
    let x: i32;
    x = 1;
    x = 2;
}
fn bad_dangling_direct() -> &i32 {
    let x = 1;
    &x
}
fn bad_dangling_mut() -> &mut i32 {
    let mut x = 1;
    &mut x
}
fn bad_dangling_return() -> &i32 {
    let x = 1;
    return &x;
}
fn bad_dangling_indirect() -> &i32 {
    let x = 1;
    let r = &x;
    r
}
fn bad_dangling_reborrow() -> &i32 {
    let x = 1;
    let r1 = &x;
    let r2 = &*r1;
    r2
}
fn bad_dangling_field() -> &NonCopy {
    let p = Pair { a: NonCopy { v: 1 }, b: NonCopy { v: 2 } };
    &p.a
}
fn bad_dangling_param(x: i32) -> &i32 {
    &x
}
fn bad_dangling_branch(p: &i32, c: bool) -> &i32 {
    let x = 1;
    if c { &x } else { p }
}
"#;
    let (wb, berrs) = check_code(bad_src);
    for (f, k) in [
        ("bad_uam_call", BorrowErrorKind::UseAfterMove),
        ("bad_uam_assign", BorrowErrorKind::UseAfterMove),
        ("bad_uam_branch", BorrowErrorKind::UseAfterMove),
        ("bad_uam_loop", BorrowErrorKind::UseAfterMove),
        ("bad_uam_partial", BorrowErrorKind::UseAfterMove),
        ("bad_uam_struct_init", BorrowErrorKind::UseAfterMove),
        ("bad_cb_mut_while_shared", BorrowErrorKind::ConflictingBorrow),
        ("bad_cb_two_mut", BorrowErrorKind::ConflictingBorrow),
        ("bad_cb_call_two_mut", BorrowErrorKind::ConflictingBorrow),
        ("bad_cb_read_while_mut", BorrowErrorKind::ConflictingBorrow),
        ("bad_cb_write_while_shared", BorrowErrorKind::ConflictingBorrow),
        ("bad_cb_reborrow", BorrowErrorKind::ConflictingBorrow),
        ("bad_mut_local", BorrowErrorKind::MutateImmutable),
        ("bad_mut_borrow_immut", BorrowErrorKind::MutateImmutable),
        ("bad_mut_through_ref", BorrowErrorKind::MutateImmutable),
        ("bad_mut_field_through_ref", BorrowErrorKind::MutateImmutable),
        ("bad_mut_double_ref", BorrowErrorKind::MutateImmutable),
        ("bad_mut_delayed_twice", BorrowErrorKind::MutateImmutable),
        ("bad_dangling_direct", BorrowErrorKind::DanglingLocalRef),
        ("bad_dangling_mut", BorrowErrorKind::DanglingLocalRef),
        ("bad_dangling_return", BorrowErrorKind::DanglingLocalRef),
        ("bad_dangling_indirect", BorrowErrorKind::DanglingLocalRef),
        ("bad_dangling_reborrow", BorrowErrorKind::DanglingLocalRef),
        ("bad_dangling_field", BorrowErrorKind::DanglingLocalRef),
        ("bad_dangling_param", BorrowErrorKind::DanglingLocalRef),
        ("bad_dangling_branch", BorrowErrorKind::DanglingLocalRef),
    ] {
        assert_has_err(&wb, &berrs, f, k);
    }
    println!("c44-native-borrowck-soundness-ok");
}
