// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate box_mut_move_cleanup --edition 2024 --strict --emit-ir "$2/out.ir"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// CHECK: func [[FREE:f[0-9]+]] "{{[^"]*}}__rust_dealloc" import
// CHECK: func [[RESUME:f[0-9]+]] "_Unwind_Resume" import
// CHECK: func [[BOX:f[0-9]+]] "__front_drop_glue_
// CHECK: [[PTR:v[0-9]+]] = load.ptr
// CHECK: call [[VEC:f[0-9]+]]([[PTR]])
// CHECK: call [[FREE]]([[PTR]],
// CHECK: func [[VEC]] "__front_drop_glue_
// CHECK-LABEL: "box_mut_move_cleanup::around_move"
// CHECK: invoke [[OBSERVE:f[0-9]+]]({{.*}}), [[TAKE:block[0-9]+]], [[PRE:block[0-9]+]]
// CHECK: [[UNWIND:block[0-9]+]]({{.*}}) cold:
// CHECK-NEXT: call [[RESUME]](
// CHECK: [[FULL:block[0-9]+]]({{.*}}) cold:
// CHECK-NEXT: call [[BOX]]([[OWNER:v[0-9]+]])
// CHECK-NEXT: jump [[UNWIND]](
// CHECK: [[PRE]](
// CHECK-NEXT: jump [[FULL]](
// CHECK: [[TAKE]]:
// CHECK: [[ADDR:v[0-9]+]] = load.ptr {{\[}}[[OWNER]] +
// CHECK: [[ZERO:v[0-9]+]] = iconst.i8 0
// CHECK-NEXT: store [[ZERO]],
// CHECK: memcpy [[VALUE:v[0-9]+]], [[ADDR]], [[SIZE:v[0-9]+]]
// CHECK: call [[FREE]]([[ADDR]], [[SIZE]],
// CHECK-NOT: {{call|invoke}}
// CHECK: invoke [[OBSERVE]]({{.*}}), [[DONE:block[0-9]+]], [[POST:block[0-9]+]]
// CHECK: [[INNER:block[0-9]+]]({{.*}}) cold:
// CHECK-NEXT: call [[VEC]]([[VALUE]])
// CHECK-NEXT: jump [[UNWIND]](
// CHECK: [[POST]](
// CHECK-NEXT: jump [[INNER]](
// CHECK: [[DONE]]:
// CHECK-NOT: {{call|invoke}}
// CHECK: return
// CHECK-LABEL: "box_mut_move_cleanup::borrow"
// CHECK-NOT: {{call|invoke}}
// CHECK: invoke [[OBSERVE]]({{.*}}), [[NORMAL:block[0-9]+]], [[COLD:block[0-9]+]]
// CHECK: call [[RESUME]](
// CHECK: [[CLEANUP:block[0-9]+]]({{.*}}) cold:
// CHECK-NEXT: call [[BOX]]([[BORROWED:v[0-9]+]])
// CHECK: [[COLD]](
// CHECK-NEXT: jump [[CLEANUP]](
// CHECK: [[NORMAL]]:
// CHECK-NEXT: call [[BOX]]([[BORROWED]])
// CHECK-NEXT: return
// CHECK-LABEL: "box_mut_move_cleanup::borrowed_mut"
// CHECK-NOT: {{call|invoke}}
// CHECK: memcpy [[TAKEN:v[0-9]+]], [[SOURCE:v[0-9]+]],
// CHECK: call [[FREE]]([[SOURCE]],
// CHECK-NEXT: memcpy {{v[0-9]+}}, [[TAKEN]],
// CHECK-NEXT: return
// CHECK-LABEL: "box_mut_move_cleanup::field"
// CHECK-NOT: {{call|invoke}}
// CHECK: memcpy {{v[0-9]+}}, [[FIELD:v[0-9]+]],
// CHECK: call [[FREE]]([[FIELD]],
// CHECK-NOT: {{call|invoke}}
// CHECK: return
// CHECK-LABEL: "box_mut_move_cleanup::replaced"
// CHECK: invoke [[BOX]]([[OLD:v[0-9]+]]), [[REPLACE:block[0-9]+]], [[FAIL:block[0-9]+]]
// CHECK: call [[RESUME]](
// CHECK: [[HELD:block[0-9]+]]({{.*}}) cold:
// CHECK-NEXT: call [[BOX]]([[NEW:v[0-9]+]])
// CHECK: [[FAIL]](
// CHECK-NEXT: jump [[HELD]](
// CHECK: [[REPLACE]]:
// CHECK-NEXT: {{.*}}iconst.i64 8
// CHECK-NEXT: memcpy [[OLD]], [[NEW]],
// CHECK: [[REBOUND:v[0-9]+]] = load.ptr {{\[}}[[OLD]] +
// CHECK: memcpy [[RESULT:v[0-9]+]], [[REBOUND]],
// CHECK: call [[FREE]]([[REBOUND]],
// CHECK-NEXT: memcpy {{v[0-9]+}}, [[RESULT]],
// CHECK-NEXT: return
// CHECK-LABEL: "box_mut_move_cleanup::untouched"
// CHECK-NOT: {{call|invoke}}
// CHECK: memcpy [[OUT:v[0-9]+]], [[ORIGINAL:v[0-9]+]],
// CHECK: call [[FREE]]([[ORIGINAL]],
// CHECK-NEXT: memcpy {{v[0-9]+}}, [[OUT]],
// CHECK-NEXT: return

pub fn observe(n: u32) -> u32 {
    n
}

pub fn around_move(mut owner: Box<Vec<u8>>, n: u32) -> (Vec<u8>, u32) {
    let a = observe(n);
    let value = *owner;
    let b = observe(a);
    (value, b)
}

pub fn borrow(mut owner: Box<Vec<u8>>, n: u32) -> u32 {
    let _view = &mut *owner;
    observe(n)
}

pub fn borrowed_mut(mut owner: Box<Vec<u8>>) -> Vec<u8> {
    let _slot = &mut owner;
    *owner
}

pub struct Holder {
    pub data: Box<Vec<u8>>,
    pub label: u32,
}

pub fn field(mut owner: Holder) -> (Vec<u8>, u32) {
    owner.label = 42;
    (*owner.data, owner.label)
}

pub fn replaced(mut owner: Box<Vec<u8>>, other: Box<Vec<u8>>) -> Vec<u8> {
    owner = other;
    *owner
}

pub fn untouched(mut owner: Box<Vec<u8>>) -> Vec<u8> {
    *owner
}
