// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="collect_local_impl"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/i as i64/i as u16/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

pub struct Rows(pub Vec<(i64, Vec<u8>)>);

impl FromIterator<(i64, Vec<u8>)> for Rows {
    fn from_iter<I: IntoIterator<Item = (i64, Vec<u8>)>>(source: I) -> Self {
        let mut rows = Vec::new();
        for row in source {
            rows.push(row);
        }
        Self(rows)
    }
}

pub fn pair(left: Vec<u8>, right: Vec<u8>) -> Rows {
    [(0, left), (1, right)].into_iter().collect()
}

pub fn numbered(values: Vec<Vec<u8>>) -> Rows {
    values.into_iter().enumerate().map(|(i, v)| (i as i64, v)).collect()
}
