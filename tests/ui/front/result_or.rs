// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="result_or"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/result_or"

use std::cell::Cell;

fn replace_error(input: Result<&u32, u8>) -> Result<&u32, u8> {
    input.or(Err(7))
}

fn choose<T, E, F>(first: Result<T, E>, second: Result<T, F>) -> Result<T, F> {
    first.or(second)
}

struct Probe<'a>(u32, &'a Cell<u32>);

impl Drop for Probe<'_> {
    fn drop(&mut self) {
        self.1.set(self.1.get() * 10 + self.0);
    }
}

fn fallback<'a>(trace: &'a Cell<u32>, success: bool) -> Result<Probe<'a>, (Probe<'a>, u64, u64)> {
    trace.set(trace.get() * 10 + 3);
    if success {
        Ok(Probe(2, trace))
    } else {
        Err((Probe(2, trace), 41, 42))
    }
}

fn check(left: bool, right: bool) {
    let trace = Cell::new(0);
    {
        let first = if left { Ok(Probe(1, &trace)) } else { Err(Probe(1, &trace)) };
        let result = choose(first, fallback(&trace, right));
        assert_eq!(trace.get(), if left { 32 } else { 31 });
        match &result {
            Ok(value) => {
                assert!(left || right);
                assert_eq!(value.0, if left { 1 } else { 2 });
            }
            Err(error) => {
                assert!(!left && !right);
                assert_eq!(error.0.0, 2);
                assert_eq!(error.1, 41);
                assert_eq!(error.2, 42);
            }
        }
    }
    assert_eq!(trace.get(), if left { 321 } else { 312 });
}

fn main() {
    let value = 5;
    assert!(replace_error(Ok(&value)) == Ok(&value));
    assert!(replace_error(Err(4)) == Err(7));
    assert!(choose(Ok::<_, ()>(&value), Err(8u64)) == Ok(&value));
    assert!(choose(Err::<(), _>(1u32), Ok::<_, u8>(())) == Ok(()));
    check(true, true);
    check(true, false);
    check(false, true);
    check(false, false);
}
