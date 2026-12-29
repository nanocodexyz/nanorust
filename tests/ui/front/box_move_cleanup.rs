// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate box_move_cleanup --edition 2024 --strict --emit-ir "$2/out.ir"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// CHECK: func [[FREE:f[0-9]+]] "{{[^"]*}}__rust_dealloc" import
// CHECK-LABEL: "box_move_cleanup::borrow"
// CHECK-NOT: call [[FREE]](
// CHECK: call {{f[0-9]+}}({{v[0-9]+}})
// CHECK-NOT: call [[FREE]](
// CHECK: }
// CHECK-LABEL: "box_move_cleanup::take"
// CHECK-NOT: {{call|invoke}}
// CHECK: memcpy [[VALUE:v[0-9]+]], [[BOX:v[0-9]+]],
// CHECK-NOT: {{call|invoke}}
// CHECK: call [[FREE]]([[BOX]],
// CHECK-NOT: {{call|invoke}}
// CHECK: memcpy {{v[0-9]+}}, [[VALUE]],
// CHECK-NOT: {{call|invoke}}
// CHECK: }
// CHECK-LABEL: "box_move_cleanup::take_field"
// CHECK-NOT: {{call|invoke}}
// CHECK: call [[FREE]](
// CHECK-NOT: {{call|invoke}}
// CHECK: }

pub struct Holder {
    pub data: Box<Vec<u8>>,
    pub label: u32,
}

pub fn borrow(owner: Box<Vec<u8>>) {
    let _view = &*owner;
}

pub fn take(owner: Box<Vec<u8>>) -> Vec<u8> {
    *owner
}

pub fn take_field(owner: Holder) -> (Vec<u8>, u32) {
    (*owner.data, owner.label)
}
