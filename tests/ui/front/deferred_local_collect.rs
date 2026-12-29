// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="deferred_local_collect"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/i as i64/i as u16/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

pub struct Totals(i64);

impl FromIterator<(i64, u8)> for Totals {
    fn from_iter<I: IntoIterator<Item = (i64, u8)>>(source: I) -> Self {
        let mut sum = 0;
        for (i, n) in source {
            sum += i + n as i64;
        }
        Self(sum)
    }
}

pub enum Report {
    Done(Totals),
}

pub fn wrap(bytes: &[u8]) -> Report {
    let totals = bytes.iter().enumerate().map(|(i, n)| (i as i64, *n)).collect();
    Report::Done(totals)
}

pub fn prefix(bytes: &[u8], limit: usize) -> Totals {
    let totals = bytes.iter().copied().take(limit).enumerate().map(|(i, n)| (i as i64, n)).collect();
    totals
}
