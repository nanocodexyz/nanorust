// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="signature_diagnostics"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep '^pub type' "%s" > "%t.dir/src/lib.rs"
// RUN: awk 'BEGIN { for (i = 7; i <= 101; ++i) print "pub type Item" i " = Missing" i ";" }' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=0 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=BRIEF
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 NANORUST_MAX_THREADS=1 %nanorust build -j 1 > one.log 2>&1
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 NANORUST_MAX_THREADS=4 %nanorust build -j 4 > four.log 2>&1
// RUN: cmp "%t.dir/one.log" "%t.dir/four.log"
// RUN: %FileCheck "%s" --check-prefix=FULL < "%t.dir/one.log"
// RUN: grep -o 'sig_err crate::Item[0-9]*' "%t.dir/one.log" | awk '$0 != "sig_err crate::Item" (NR + 6) { exit 1 } END { if (NR != 95) exit 1 }'
// RUN: sed 's/Missing[A-Z0-9]*/u8/g' "%t.dir/src/lib.rs" > "%t.dir/valid.rs" && mv "%t.dir/valid.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -j 1
// RUN: rm "%t.dir/src/lib.rs" && grep '^fn ' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=LAZY
// BRIEF: cold-front refused (sig_err=101 refused=0 unresolved_extern=0)
// BRIEF-SAME: | sig_err crate::First ({{.*}}lib.rs:1:18): Unsupported("unresolved type path", {{[0-9]+}}) ["MissingA"]
// BRIEF-SAME: | sig_err crate::Second
// BRIEF-SAME: | sig_err crate::Third
// BRIEF-SAME: | sig_err crate::Fourth
// BRIEF-SAME: | sig_err crate::Fifth
// BRIEF-NOT: | sig_err
// FULL: cold-front refused (sig_err=101 refused=0 unresolved_extern=0)
// FULL-SAME: | sig_err crate::First
// FULL-SAME: | sig_err crate::Second
// FULL-SAME: | sig_err crate::Third
// FULL-SAME: | sig_err crate::Fourth
// FULL-SAME: | sig_err crate::Fifth
// FULL-SAME: | sig_err crate::Sixth ({{.*}}lib.rs:6:18): Unsupported("unresolved type path", {{[0-9]+}}) ["MissingF"]
// FULL-SAME: | sig_err crate::Item101 ({{.*}}lib.rs:101:20): Unsupported("unresolved type path", {{[0-9]+}}) ["Missing101"]
// FULL-NOT: | sig_err
// LAZY: cold-front refused (sig_err=1
// LAZY-NOT: dormant
// LAZY-SAME: | sig_err crate::main ({{.*}}main.rs:2:14): Unsupported("unresolved type path", {{[0-9]+}}) ["MissingReturn"]
// LAZY-NOT: dormant
// LAZY-NOT: | sig_err

pub type First = MissingA;
pub type Second = MissingB;
pub type Third = MissingC;
pub type Fourth = MissingD;
pub type Fifth = MissingE;
pub type Sixth = MissingF;

fn dormant(_: MissingUnused) {}
fn main() -> MissingReturn {}
