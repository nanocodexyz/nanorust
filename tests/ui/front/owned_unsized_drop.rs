// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate owned_unsized_drop --edition 2024 --strict --emit-ir "$2/out.ir"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// CHECK: func [[FREE:f[0-9]+]] "{{[^"]*}}__rust_dealloc" import
// CHECK: func [[GLUE:f[0-9]+]] "__front_drop_glue_
// CHECK: [[DATA:v[0-9]+]] = load.ptr {{\[}}[[WIDE:v[0-9]+]] + 0]
// CHECK-NEXT: [[LEN:v[0-9]+]] = load.i64 {{\[}}[[WIDE]] + 8]
// CHECK: [[ZERO:v[0-9]+]] = iconst.i64 0
// CHECK: [[HAS_BYTES:v[0-9]+]] = icmp ne [[LEN]], [[ZERO]]
// CHECK-NEXT: brif [[HAS_BYTES]], [[RELEASE:block[0-9]+]], [[DONE:block[0-9]+]]
// CHECK: [[RELEASE]]:
// CHECK: call [[FREE]]([[DATA]],
// CHECK-NEXT: jump [[DONE]]
// CHECK: [[DONE]]:
// CHECK-NEXT: return
// CHECK-LABEL: "owned_unsized_drop::consume"
// CHECK: invoke
// CHECK: call [[GLUE]](
// CHECK: call [[GLUE]](
// CHECK: return

#[repr(transparent)]
pub struct Text(str);

impl Text {
    pub fn get(&self) -> &str {
        &self.0
    }
}

pub fn consume(owner: Box<Text>) -> usize {
    owner.get().len()
}
