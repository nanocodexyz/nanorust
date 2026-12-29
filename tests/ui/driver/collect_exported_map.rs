// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/serde_json/src"
// RUN: printf '[package]\nname="reader"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nserde_json={path="serde_json"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="serde_json"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/serde_json/Cargo.toml"
// RUN: sed '/^\/\/ reader/,$d' "%s" | grep -v '^//' > "%t.dir/serde_json/src/lib.rs"
// RUN: sed '1,/^\/\/ reader/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/Value(1)/1u32/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

pub mod value {
    pub struct Value(pub u32);
}

pub mod map {
    use crate::value::Value;
    use std::collections::BTreeMap;

    pub struct Map<K, V> {
        map: BTreeMap<K, V>,
    }

    impl FromIterator<(String, Value)> for Map<String, Value> {
        fn from_iter<I: IntoIterator<Item = (String, Value)>>(iter: I) -> Self {
            Self { map: iter.into_iter().collect() }
        }
    }
}

pub use map::Map;
pub use value::Value;

// reader
use serde_json::{Map, Value};

pub fn filtered() -> Map<String, Value> {
    ["a", "b"].into_iter().filter_map(|key| Some((key.to_owned(), Value(1)))).collect()
}

pub fn mapped(keys: &[String]) -> Map<String, Value> {
    keys.iter().map(|key| (key.clone(), Value(2))).collect()
}
