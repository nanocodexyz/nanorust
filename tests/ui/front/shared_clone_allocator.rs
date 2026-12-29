// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="shared_clone_allocator"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i '/fn copy_arc/s/AllocatorClone/Allocator/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed '/fn copy_rc/s/AllocatorClone/Allocator/' "%s" | grep -v '^//' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=RC
// RUN: sed '/fn copy_arc/s/AllocatorClone/Clone/' "%s" | grep -v '^//' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::copy_arc: Unsupported("method not found"
// RC: crate::copy_rc: Unsupported("method not found"

#![feature(allocator_api)]

use core::alloc::{Allocator, AllocatorClone};
use std::rc::Rc;
use std::sync::Arc;

pub fn copy_arc<T, A: AllocatorClone>(value: Arc<T, A>) -> Arc<T, A> {
    value.clone()
}

pub fn copy_rc<T, A: AllocatorClone>(value: Rc<T, A>) -> Rc<T, A> {
    value.clone()
}
