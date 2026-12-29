// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate tls_destructor --edition 2024 --strict --emit-ir "$2/out.ir" --emit-obj "$2/out.o"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// RUN: readelf -Wr "%t.dir/out.o" | %FileCheck "%s" --check-prefix=OBJ
// RUN: readelf -Wr "%t.dir/out.o" | grep -c 'linux_like8register' | grep -x 4
// RUN: sed '/^impl Drop for Item {/,/^}/d' "%t.dir/src/lib.rs" > "%t.dir/src/plain.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/plain.rs" --crate plain --edition 2024 --strict --emit-ir "$2/plain.ir" --emit-obj "$2/plain.o"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" --check-prefix=PLAIN < "%t.dir/plain.ir"
// RUN: readelf -Wr "%t.dir/plain.o" | %FileCheck "%s" --check-prefix=PLAINOBJ
// CHECK: func [[REG:f[0-9]+]] "{{.*}}linux_like8register" import default c (ptr, ptr) -> ()
// CHECK: func [[GLUE:f[0-9]+]] "__front_drop_glue_
// CHECK: call [[DROP:f[0-9]+]](
// CHECK: func {{f[0-9]+}} "__front_tls_destroy_
// CHECK: block0([[FIRST:v[0-9]+]]: ptr):
// CHECK-NEXT: [[DEAD:v[0-9]+]] = iconst.i8 2
// CHECK-NEXT: store [[DEAD]], {{\[}}[[FIRST]] + 0] align 1
// CHECK: invoke [[GLUE]](
// CHECK: trap
// CHECK: func {{f[0-9]+}} "__front_tls_destroy_
// CHECK: block0([[SECOND:v[0-9]+]]: ptr):
// CHECK-NEXT: [[DEAD2:v[0-9]+]] = iconst.i8 2
// CHECK-NEXT: store [[DEAD2]], {{\[}}[[SECOND]] + 0] align 1
// CHECK: invoke [[GLUE]](
// CHECK: trap
// CHECK: func [[INIT:f[0-9]+]] "tls_destructor::__nr_tls_init_{{.*}}_KEY"
// CHECK-LABEL: "tls_destructor::direct"
// CHECK: call [[GLUE]](
// CHECK-LABEL: "tls_destructor::read"
// CHECK: [[BASE:v[0-9]+]] = tls_addr [[KEY:d[0-9]+]]
// CHECK: [[STATE:v[0-9]+]] = load.i8 {{\[}}[[BASE]] + 0]
// CHECK-NEXT: [[ZERO:v[0-9]+]] = iconst.i8 0
// CHECK-NEXT: [[COLD:v[0-9]+]] = icmp eq [[STATE]], [[ZERO]]
// CHECK-NEXT: brif [[COLD]], [[START:block[0-9]+]], [[READY:block[0-9]+]]
// CHECK: [[START]]:
// CHECK-NEXT: [[BORROW:v[0-9]+]], [[ITEM:v[0-9]+]] = call [[INIT]]()
// CHECK-NEXT: [[AFTER:v[0-9]+]] = load.i8 {{\[}}[[BASE]] + 0]
// CHECK-NEXT: [[NEW:v[0-9]+]] = icmp eq [[AFTER]], [[ZERO]]
// CHECK-NEXT: brif [[NEW]], [[PUBLISH:block[0-9]+]], [[REPLACE:block[0-9]+]]
// CHECK: [[READY]]:
// CHECK: iconst.i8 2
// CHECK: brif
// CHECK: [[PUBLISH]]:
// CHECK-NEXT: store [[BORROW]],
// CHECK-NEXT: store [[ITEM]],
// CHECK-NEXT: [[CALLBACK:v[0-9]+]] = func_addr [[DESTROY:f[0-9]+]]
// CHECK-NEXT: call [[REG]]([[BASE]], [[CALLBACK]])
// CHECK-NEXT: [[LIVE:v[0-9]+]] = iconst.i8 1
// CHECK-NEXT: store [[LIVE]], {{\[}}[[BASE]] + 0] align 1
// CHECK-NEXT: jump [[READY]]
// CHECK: [[REPLACE]]:
// CHECK-NOT: call [[REG]](
// CHECK: call [[GLUE]](
// CHECK-NEXT: jump [[READY]]
// CHECK-LABEL: "tls_destructor::retry"
// CHECK: [[AGAIN:v[0-9]+]] = tls_addr [[KEY]]
// CHECK: [[DESTROYED:v[0-9]+]] = iconst.i8 2
// CHECK-NEXT: [[BAD:v[0-9]+]] = icmp eq {{v[0-9]+}}, [[DESTROYED]]
// CHECK: brif [[BAD]], [[ERR:block[0-9]+]], [[OK:block[0-9]+]]
// CHECK: [[CB:v[0-9]+]] = func_addr [[DESTROY]]
// CHECK-NEXT: call [[REG]]([[AGAIN]], [[CB]])
// CHECK: [[ERR]] cold:
// CHECK-NOT: call
// CHECK: iconst.i8 1
// CHECK: jump [[JOIN:block[0-9]+]]
// CHECK: [[OK]]:
// CHECK: call
// CHECK: iconst.i8 0
// CHECK: jump [[JOIN]]
// CHECK-LABEL: "tls_destructor::set_cell"
// CHECK: [[CELL:v[0-9]+]] = tls_addr
// CHECK: [[SET_FLAG:v[0-9]+]] = load.i8 {{\[}}[[CELL]] + 0]
// CHECK-NEXT: brif [[SET_FLAG]], {{block[0-9]+}}, [[FIRST_SET:block[0-9]+]]
// CHECK: [[FIRST_SET]]:
// CHECK: [[CELL_CB:v[0-9]+]] = func_addr
// CHECK-NEXT: call [[REG]]([[CELL]], [[CELL_CB]])
// CHECK-LABEL: "tls_destructor::set_ref"
// CHECK: [[REF:v[0-9]+]] = tls_addr [[KEY]]
// CHECK: [[REF_FLAG:v[0-9]+]] = load.i8 {{\[}}[[REF]] + 0]
// CHECK-NEXT: brif [[REF_FLAG]], {{block[0-9]+}}, [[FIRST_REF:block[0-9]+]]
// CHECK: [[FIRST_REF]]:
// CHECK: [[REF_CB:v[0-9]+]] = func_addr [[DESTROY]]
// CHECK-NEXT: call [[REG]]([[REF]], [[REF_CB]])
// CHECK: func [[DROP]] "tls_destructor::{{.*}}::drop"
// CHECK: atomic_rmw.i32 add
// OBJ: .rela.text.__front_tls_destroy_
// OBJ: [[GLUE:__front_drop_glue_[0-9a-f]+]]
// OBJ: .rela.text.__front_tls_destroy_
// OBJ: [[GLUE]]
// OBJ: .rela.text.tls_destructor::direct'
// OBJ: [[GLUE]]
// OBJ: .rela.text.tls_destructor::read'
// OBJ: [[DESTROY:__front_tls_destroy_[0-9a-f]+]]
// OBJ: linux_like8register
// OBJ: .rela.text.tls_destructor::retry'
// OBJ: [[DESTROY]]
// OBJ: linux_like8register
// OBJ: .rela.text.tls_destructor::set_cell'
// OBJ: __front_tls_destroy_
// OBJ: linux_like8register
// OBJ: .rela.text.tls_destructor::set_ref'
// OBJ: [[DESTROY]]
// OBJ: linux_like8register
// PLAIN-NOT: linux_like8register
// PLAIN-NOT: __front_tls_destroy_
// PLAIN: tls_addr
// PLAIN-NOT: linux_like8register
// PLAIN-NOT: __front_tls_destroy_
// PLAINOBJ-NOT: linux_like8register
// PLAINOBJ: __front_tls_static_
// PLAINOBJ-NOT: linux_like8register

use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicU32, Ordering};

static DROPS: AtomicU32 = AtomicU32::new(0);

struct Item(u32);

impl Drop for Item {
    fn drop(&mut self) {
        DROPS.fetch_add(self.0, Ordering::SeqCst);
    }
}

thread_local! {
    static KEY: RefCell<Item> = RefCell::new(Item(1));
    static OTHER: Cell<Item> = Cell::new(Item(2));
}

pub fn direct(value: u32) {
    drop(Item(value));
}

pub fn read() -> u32 {
    KEY.with(|cell| cell.borrow().0)
}

pub fn retry() -> Result<u32, std::thread::AccessError> {
    KEY.try_with(|cell| cell.borrow().0)
}

pub fn set_cell(value: u32) {
    OTHER.set(Item(value));
}

pub fn set_ref(value: u32) {
    KEY.set(Item(value));
}
