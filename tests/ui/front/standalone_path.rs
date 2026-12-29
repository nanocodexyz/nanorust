// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="standalone_path"\nversion="0.1.0"\nedition="2024"\nbuild=false\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust check --standalone -j 1
// RUN: sed 's/inspect(\&dir,/inspect(\&other::PathBuf { inner: dir },/' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust check --standalone -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::path::{Path, PathBuf};

mod other {
    pub struct PathBuf {
        pub inner: std::path::PathBuf,
    }
}

fn inspect(_: &Path, count: &mut usize) {
    *count += 1;
}

fn main() {
    let dir = PathBuf::new();
    let mut count = 0usize;
    inspect(&dir, &mut count);
    let view: &Path = &dir;
    inspect(view, &mut count);
    inspect(dir.as_path(), &mut count);
    inspect(&*dir, &mut count);
}
