// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate owned_unsized_deref --edition 2024 --strict --emit-ir "$2/out.ir"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// CHECK-LABEL: "owned_unsized_deref::view"
// CHECK: [[WIDE:v[0-9]+]] = load.ptr
// CHECK-NEXT: [[DATA:v[0-9]+]] = load.ptr {{\[}}[[WIDE]] + 0]
// CHECK-NEXT: [[LEN:v[0-9]+]] = load.i64 {{\[}}[[WIDE]] + 8]
// CHECK: call {{f[0-9]+}}([[DATA]], [[LEN]])

#[repr(transparent)]
pub struct Text(str);

impl Text {
    pub fn get(&self) -> &str {
        &self.0
    }
}

pub fn view(owner: &Box<Text>) -> &str {
    owner.get()
}
