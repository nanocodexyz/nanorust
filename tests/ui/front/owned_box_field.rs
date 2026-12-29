// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate owned_box_field --edition 2024 --strict --emit-ir "$2/out.ir"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// CHECK: func [[FREE:f[0-9]+]] "{{[^"]*}}__rust_dealloc" import
// CHECK-LABEL: "owned_box_field::extract"
// CHECK: store {{v[0-9]+}}, {{.*}} align 8
// CHECK: [[FLAG:v[0-9]+]] = stack_addr [[SLOT:ss[0-9]+]] + 0
// CHECK-NEXT: [[INIT:v[0-9]+]] = iconst.i8 1
// CHECK-NEXT: store [[INIT]], {{\[}}[[FLAG]] +
// CHECK: brif {{v[0-9]+}}, [[MATCH:block[0-9]+]], [[MISS:block[0-9]+]]
// CHECK: [[MISS]]:
// CHECK: [[RETURNED:v[0-9]+]] = stack_addr [[SLOT]] + 0
// CHECK-NEXT: [[ZERO:v[0-9]+]] = iconst.i8 0
// CHECK-NEXT: store [[ZERO]], {{\[}}[[RETURNED]] +
// CHECK: [[MATCH]]:
// CHECK: [[BOUND:v[0-9]+]] = stack_addr [[SLOT]] + 0
// CHECK: [[MOVED:v[0-9]+]] = iconst.i8 2
// CHECK-NEXT: store [[MOVED]], {{\[}}[[BOUND]] +
// CHECK: [[EMPTY:v[0-9]+]] = iconst.i8 2
// CHECK: [[TEST:v[0-9]+]] = icmp eq {{v[0-9]+}}, [[EMPTY]]
// CHECK-NEXT: brif [[TEST]], [[RELEASE:block[0-9]+]], [[FULL:block[0-9]+]]
// CHECK: [[RELEASE]]:
// CHECK-NEXT: [[PTR:v[0-9]+]] = load.ptr
// CHECK: call [[FREE]]([[PTR]],
// CHECK-NEXT: jump
// CHECK: [[FULL]]:
// CHECK-NEXT: call {{f[0-9]+}}(
// CHECK-LABEL: "owned_box_field::refill"
// CHECK: [[READY:v[0-9]+]] = iconst.i8 1
// CHECK: [[TAKEN:v[0-9]+]] = iconst.i8 2
// CHECK-NEXT: store [[TAKEN]], {{\[}}[[STATUS:v[0-9]+]] +
// CHECK: [[STATE:v[0-9]+]] = load.i8 {{\[}}[[STATUS]] +
// CHECK-NEXT: [[LIVE:v[0-9]+]] = icmp eq [[STATE]], [[READY]]
// CHECK-NEXT: brif [[LIVE]], [[DROP:block[0-9]+]], [[INSTALL:block[0-9]+]]
// CHECK: [[DROP]]:
// CHECK: invoke {{f[0-9]+}}([[DEST:v[0-9]+]])
// CHECK: [[INSTALL]]:
// CHECK: memcpy [[DEST]],
// CHECK: [[RESTORED:v[0-9]+]] = iconst.i8 1
// CHECK-NEXT: store [[RESTORED]],
// CHECK-LABEL: "owned_box_field::take"
// CHECK: memcpy
// CHECK: [[SHELL:v[0-9]+]] = iconst.i8 2
// CHECK-NEXT: store [[SHELL]],
// CHECK-NOT: {{call|invoke}}
// CHECK: call [[FREE]](

pub enum Payload {
    Bytes(Vec<u8>),
    Message(String),
}

pub struct Record {
    pub payload: Payload,
    pub line: usize,
}

pub struct Envelope {
    pub inner: Box<Record>,
}

pub fn extract(owner: Envelope) -> Result<Vec<u8>, Envelope> {
    if let Payload::Bytes(bytes) = owner.inner.payload {
        Ok(bytes)
    } else {
        Err(owner)
    }
}

pub fn refill(mut owner: Envelope, replacement: Payload) -> (Payload, Envelope) {
    let old = owner.inner.payload;
    owner.inner.payload = replacement;
    (old, owner)
}

pub fn take(owner: Envelope) -> (Payload, usize) {
    (owner.inner.payload, owner.inner.line)
}
