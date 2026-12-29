// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="standalone_path_ancestors"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust run --standalone --jit

use std::path::{Path, PathBuf};

const NAMES: [&str; 2] = ["first", "inner"];

fn container(path: &Path) -> &str {
    path.ancestors()
        .find(|dir| dir.file_name().is_some_and(|name| name == "cache"))
        .and_then(Path::parent)
        .and_then(Path::file_name)
        .and_then(|name| name.to_str())
        .unwrap_or_default()
}

fn inspect(path: &Path) {
    assert!(path.to_str().unwrap() == "other/cache/leaf/src");
}

fn main() {
    let text = String::from("/outer/cache/inner//./cache/item/");
    assert!(container(Path::new(&text)) == "inner");
    assert!(NAMES.contains(&container(Path::new(&text))));
    let owned = PathBuf::from("other/cache").join("leaf");
    assert!(container(&owned) == "other");
    inspect(&owned.join("src"));
    let borrowed = &owned;
    let missing: Option<&Path> = None;
    assert!(missing.unwrap_or(borrowed).to_str().unwrap() == "other/cache/leaf");
    assert!(!NAMES.contains(&container(&owned)));
    assert!(container(&*owned) == "other");
    assert!(container(Path::new("/no/match")) == "");
    let mut walk = Path::new("one/../two").ancestors();
    assert!(walk.next().unwrap().to_str().unwrap() == "one/../two");
    assert!(walk.next().unwrap().file_name().is_none());
    assert!(walk.next().unwrap().to_str().unwrap() == "one");
    assert!(walk.next().unwrap().to_str().unwrap() == "");
    assert!(walk.next().is_none());
    assert!(Path::new("/").parent().is_none());
    assert!(Path::new("").parent().is_none());
    let path = Path::new("./λ//./");
    assert!(path.parent().unwrap().to_str().unwrap() == ".");
    assert!(Path::new(path.file_name().unwrap()).to_str().unwrap() == "λ");
    let mut depth = 0;
    for dir in Path::new("/a//b").ancestors() {
        let raw = dir.to_str().unwrap();
        if depth == 0 {
            assert!(raw == "/a//b");
        }
        if depth == 1 {
            assert!(raw == "/a");
        }
        if depth == 2 {
            assert!(raw == "/");
        }
        depth += 1;
    }
    assert!(depth == 3);
    let root = PathBuf::from("/a/b");
    let file = &root.join("c");
    assert!(file.strip_prefix(&root).unwrap_or(file).to_str().unwrap() == "c");
    assert!(PathBuf::from("/a/bc/d").strip_prefix(&root).is_err());
    let mut values: Vec<u32> = Vec::new();
    let mut total = 0u32;
    for x in &values {
        total += *x;
    }
    assert!(total == 0);
    values.push(2);
    values.push(3);
    for x in &mut values {
        *x += 1;
    }
    for x in &values {
        total += *x;
    }
    assert!(total == 7);
}
