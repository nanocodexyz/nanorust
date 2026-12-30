// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="c56_w9_nanocloud_dst_e2e"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/c56_w9_nanocloud_dst_e2e" | FileCheck "%s"
// CHECK: arc_from_closure_ok
// CHECK: flat_map_arc_ok
// CHECK: adt_arg_unify_ok
use std::collections::BTreeMap;
use std::sync::Arc;

fn flat_map_arc_from(scopes: Vec<(String, Vec<(u64, String)>)>) -> BTreeMap<(Arc<str>, u64), Arc<str>> {
    scopes
        .into_iter()
        .flat_map(|(scope, rows)| {
            let scope: Arc<str> = Arc::from(scope);
            rows.into_iter()
                .map(move |(seq, body)| ((Arc::clone(&scope), seq), Arc::from(body)))
        })
        .collect()
}

fn arc_from_in_map(pairs: Vec<(String, String)>) -> Vec<(Arc<str>, Arc<str>)> {
    pairs
        .into_iter()
        .map(|(k, v)| (Arc::from(k), Arc::from(v)))
        .collect()
}

fn adt_arg_count_unify() -> Arc<str> {
    let s = String::from("hello");
    Arc::from(s)
}

fn main() {
    let mut scopes = Vec::new();
    scopes.push((String::from("s1"), vec![(1u64, String::from("a")), (2, String::from("b"))]));
    let map = flat_map_arc_from(scopes);
    assert_eq!(map.len(), 2);
    let key = (Arc::from("s1"), 1u64);
    assert_eq!(&**map.get(&key).unwrap(), "a");
    println!("arc_from_closure_ok");

    let pairs = vec![
        (String::from("x"), String::from("y")),
        (String::from("a"), String::from("b")),
    ];
    let result = arc_from_in_map(pairs);
    assert_eq!(result.len(), 2);
    assert_eq!(&*result[0].0, "x");
    println!("flat_map_arc_ok");

    let arc = adt_arg_count_unify();
    assert_eq!(&*arc, "hello");
    println!("adt_arg_unify_ok");
}
