// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c56_w10_stdlib_sweep"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1

use std::collections::HashSet;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

pub fn child_stdin_take() {
    let mut child = Command::new("/bin/cat")
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let _stdin = child.stdin.take();
    let _ = child.wait();
}

pub fn trim_left(s: &str) -> &str {
    s.trim_left_matches(' ')
}

pub fn trim_right(s: &str) -> &str {
    s.trim_right_matches(' ')
}

pub fn hashset_retain(set: &mut HashSet<i32>) {
    set.retain(|&x| x > 0);
}

pub fn f64_partial_cmp(a: f64, b: f64) -> Option<std::cmp::Ordering> {
    a.partial_cmp(&b)
}

pub fn f64_cos(x: f64) -> f64 {
    x.cos()
}

pub fn f64_sin(x: f64) -> f64 {
    x.sin()
}

pub fn rfind_example(v: &[i32]) -> Option<&i32> {
    v.iter().rfind(|&&x| x > 0)
}

pub fn reduce_example(v: &[i32]) -> Option<i32> {
    v.iter().copied().reduce(|a, b| a + b)
}

pub fn range_contains(r: &std::ops::Range<i32>, val: &i32) -> bool {
    r.contains(val)
}

pub fn atomic_update(a: &AtomicU64) -> u64 {
    a.update(Ordering::SeqCst, Ordering::SeqCst, |x| x + 1)
}
