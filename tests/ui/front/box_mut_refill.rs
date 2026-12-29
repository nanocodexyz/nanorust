// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate box_mut_refill --edition 2024 --strict --emit-ir "$2/out.ir"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// CHECK: func [[FREE:f[0-9]+]] "{{[^"]*}}__rust_dealloc" import
// CHECK: func [[BOX:f[0-9]+]] "__front_drop_glue_
// CHECK: call [[VEC:f[0-9]+]](
// CHECK: call [[FREE]](
// CHECK-LABEL: "box_mut_refill::rebind"
// CHECK-NOT: {{call|invoke}}
// CHECK: [[FIRST:v[0-9]+]] = load.ptr {{\[}}[[BINDING:v[0-9]+]] +
// CHECK: memcpy {{v[0-9]+}}, [[FIRST]],
// CHECK: call [[FREE]]([[FIRST]],
// CHECK-NOT: {{call|invoke}}
// CHECK: [[SECOND:v[0-9]+]] = load.ptr {{\[}}[[BINDING]] +
// CHECK: memcpy {{v[0-9]+}}, [[SECOND]],
// CHECK: call [[FREE]]([[SECOND]],
// CHECK-NOT: {{call|invoke}}
// CHECK: return
// CHECK-LABEL: "box_mut_refill::refill"
// CHECK: [[OWNER:v[0-9]+]] = stack_addr
// CHECK: [[FLAG:v[0-9]+]] = stack_addr [[SLOT:ss[0-9]+]] +
// CHECK: [[PTR:v[0-9]+]] = load.ptr {{\[}}[[OWNER]] +
// CHECK: memcpy [[VALUE:v[0-9]+]], [[PTR]],
// CHECK: [[EMPTY:v[0-9]+]] = iconst.i8 2
// CHECK-NEXT: store [[EMPTY]], {{\[}}[[FLAG]] +
// CHECK-NOT: {{call|invoke}}
// CHECK: invoke [[OBSERVE:f[0-9]+]]({{.*}}), [[WRITE:block[0-9]+]],
// CHECK: [[LIVE:v[0-9]+]] = load.i8
// CHECK: [[SHELL:v[0-9]+]] = iconst.i8 2
// CHECK: [[IS_EMPTY:v[0-9]+]] = icmp eq [[LIVE]], [[SHELL]]
// CHECK-NEXT: brif [[IS_EMPTY]], [[RELEASE:block[0-9]+]], [[FULL:block[0-9]+]]
// CHECK: [[RELEASE]]:
// CHECK-NEXT: [[MEM:v[0-9]+]] = load.ptr {{\[}}[[OWNER]] +
// CHECK: call [[FREE]]([[MEM]],
// CHECK-NEXT: jump
// CHECK: [[FULL]]:
// CHECK-NEXT: call [[BOX]]([[OWNER]])
// CHECK: call [[VEC]]([[VALUE]])
// CHECK: [[WRITE]]:
// CHECK: [[DEST:v[0-9]+]] = load.ptr {{\[}}[[OWNER]] +
// CHECK: [[TEST:v[0-9]+]] = stack_addr [[SLOT]] +
// CHECK: [[STATE:v[0-9]+]] = load.i8 {{\[}}[[TEST]] +
// CHECK: [[ONE:v[0-9]+]] = iconst.i8 1
// CHECK: [[INITIALIZED:v[0-9]+]] = icmp eq [[STATE]], [[ONE]]
// CHECK-NEXT: brif [[INITIALIZED]], [[DROP:block[0-9]+]], [[INSTALL:block[0-9]+]]
// CHECK: [[DROP]]:
// CHECK: invoke [[VEC]]([[DEST]])
// CHECK: [[INSTALL]]:
// CHECK: memcpy [[DEST]],
// CHECK: [[RESET:v[0-9]+]] = stack_addr [[SLOT]] +
// CHECK: [[READY:v[0-9]+]] = iconst.i8 1
// CHECK-NEXT: store [[READY]], {{\[}}[[RESET]] +
// CHECK: invoke [[OBSERVE]]({{.*}}), [[RETURN:block[0-9]+]],
// CHECK: call [[BOX]]([[OWNER]])
// CHECK: call [[VEC]]([[VALUE]])
// CHECK: [[RETURN]]:
// CHECK-NOT: {{call|invoke}}
// CHECK: return

pub fn observe(n: u32) -> u32 {
    n
}

pub fn refill(mut owner: Box<Vec<u8>>, other: Vec<u8>, n: u32) -> (Vec<u8>, Box<Vec<u8>>, u32) {
    let v = *owner;
    let a = observe(n);
    *owner = other;
    let b = observe(a);
    (v, owner, b)
}

pub fn rebind(mut owner: Box<Vec<u8>>, other: Box<Vec<u8>>) -> (Vec<u8>, Vec<u8>) {
    let v = *owner;
    owner = other;
    (v, *owner)
}
