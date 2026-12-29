// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="arc_dyn_layout"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/arc_dyn_layout" | %FileCheck "%s"
// CHECK: 57 2 2
// CHECK-NEXT: 57 v=57 v=57
// CHECK-NEXT: 57 2
// CHECK-NEXT: 57 1
// CHECK-NEXT: 93 v=93 1

use std::fmt::{self, Debug, Formatter};
use std::rc::Rc;
use std::sync::Arc;

trait Tag: Debug {
    fn get(&self) -> u32;
}

#[repr(align(64))]
struct Data(u32);

impl Tag for Data {
    fn get(&self) -> u32 {
        self.0
    }
}

impl Debug for Data {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "v={}", self.0)
    }
}

fn main() {
    let sized = Arc::new(Data(57));
    let weak = Arc::downgrade(&sized);
    let obj: Arc<dyn Tag> = sized.clone();
    println!("{} {} {}", sized.0, Arc::strong_count(&sized), Arc::strong_count(&obj));
    println!("{} {:?} {:?}", obj.get(), &*obj, obj);
    println!("{} {}", sized.0, weak.strong_count());
    drop(obj);
    println!("{} {}", sized.0, Arc::strong_count(&sized));
    let other: Rc<dyn Tag> = Rc::new(Data(93));
    println!("{} {:?} {}", other.get(), other, Rc::strong_count(&other));
}
