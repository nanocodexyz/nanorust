// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="collect_result_item"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/Result<Vec<_>, _>/Result<Vec<u32>, _>/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=ELEMENT
// RUN: sed 's/Result<Vec<_>, _>/Result<Vec<_>, u16>/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=ERROR
// ELEMENT: mismatched types: expected {{.*}}u32{{.*}}, found {{.*}}Entry
// ERROR: mismatched types: expected {{.*}}u16{{.*}}, found {{.*}}u8

use std::collections::BTreeMap;

pub struct Entry<'a> {
    key: &'a str,
    value: u64,
}

pub struct Batch<'a>(&'a str);

pub struct Items<T>(Option<T>);

impl<T> Iterator for Items<T> {
    type Item = Result<T, u8>;

    fn next(&mut self) -> Option<Self::Item> {
        match self.0.take() {
            Some(item) => Some(Ok(item)),
            None => None,
        }
    }
}

impl<'a> IntoIterator for &'a Batch<'a> {
    type Item = Result<Entry<'a>, u8>;
    type IntoIter = Items<Entry<'a>>;

    fn into_iter(self) -> Self::IntoIter {
        Items(Some(Entry { key: self.0, value: 42 }))
    }
}

impl<'a> Batch<'a> {
    pub fn index(&'a self) -> Result<BTreeMap<&'a str, u64>, u16> {
        let entries = self
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?
            .iter()
            .map(|entry| (entry.key, entry.value))
            .collect::<BTreeMap<_, _>>();
        Ok(entries)
    }
}

pub fn values<'a, I: Iterator<Item = Result<Entry<'a>, u8>>>(items: I) -> Result<Vec<u64>, u16> {
    Ok(items.collect::<Result<Vec<_>, _>>()?.iter().map(|entry| entry.value).collect())
}
