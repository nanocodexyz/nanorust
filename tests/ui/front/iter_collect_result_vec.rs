// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_collect_result_vec"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/iter_collect_result_vec"

use std::cell::Cell;

struct Entries<T>(Option<T>);

impl<T> Iterator for Entries<T> {
    type Item = Result<T, u8>;

    fn next(&mut self) -> Option<Self::Item> {
        match self.0.take() {
            Some(value) => Some(Ok(value)),
            None => None,
        }
    }
}

fn first<'a>(word: &'a str) -> Result<&'a str, u16> {
    let words = Entries(Some(word)).collect::<Result<Vec<_>, _>>()?;
    Ok(words[0])
}

fn gather<T, E>(items: impl Iterator<Item = Result<T, E>>) -> Result<Vec<T>, E> {
    items.collect()
}

struct Token<'a>(u32, &'a Cell<u32>);

impl Drop for Token<'_> {
    fn drop(&mut self) {
        self.1.set(self.1.get() * 10 + self.0);
    }
}

struct Stream<'a> {
    visits: &'a Cell<u32>,
    trace: &'a Cell<u32>,
    fail: u32,
}

impl<'a> Iterator for Stream<'a> {
    type Item = Result<Token<'a>, (Token<'a>, u64, u64)>;

    fn next(&mut self) -> Option<Self::Item> {
        let n = self.visits.get() + 1;
        self.visits.set(n);
        if n == self.fail {
            Some(Err((Token(8, self.trace), 41, 42)))
        } else if n < 4 {
            Some(Ok(Token(n, self.trace)))
        } else {
            None
        }
    }
}

impl Drop for Stream<'_> {
    fn drop(&mut self) {
        self.trace.set(self.trace.get() * 10 + 9);
    }
}

fn check(fail: u32) {
    let visits = Cell::new(0);
    let trace = Cell::new(0);
    {
        let result = gather(Stream { visits: &visits, trace: &trace, fail });
        match &result {
            Ok(values) => {
                assert_eq!(fail, 0);
                assert_eq!(visits.get(), 4);
                assert_eq!(trace.get(), 9);
                assert_eq!(values.len(), 3);
                assert_eq!(values[2].0, 3);
            }
            Err(error) => {
                assert_ne!(fail, 0);
                assert_eq!(visits.get(), fail);
                assert_eq!(trace.get(), if fail == 1 { 9 } else { 912 });
                assert_eq!(error.0.0, 8);
                assert_eq!(error.1, 41);
                assert_eq!(error.2, 42);
            }
        }
    }
    assert_eq!(trace.get(), if fail == 0 { 9123 } else if fail == 1 { 98 } else { 9128 });
}

fn main() {
    assert_eq!(first("one").unwrap(), "one");
    assert!(gather(Entries::<u16>(None)).unwrap().is_empty());
    assert_eq!(gather([Ok::<(), u8>(()), Ok(())].into_iter()).unwrap().len(), 2);
    assert_eq!(gather([Ok(7u32), Err(()), Ok(9)].into_iter()), Err(()));
    check(0);
    check(1);
    check(3);
}
