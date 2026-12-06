use crate::{Stats, Violation};
use nanorust::hostset::host_crates;
use nanorust::json::{Value, parse};
use nanorust_sim_core::{Check, Prng};
use std::collections::{BTreeMap, BTreeSet};

pub const PACKAGES_MAX: u64 = 12;
pub const DEPS_MAX: u64 = 4;
pub const VALUE_DEPTH_MAX: u64 = 4;
pub const VALUES_PER_SEED: u64 = 8;

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn space(prng: &mut Prng) -> &'static str {
    prng.pick(&["", "", " ", "\n  ", "\t"])
}

fn encode_text(text: &str, prng: &mut Prng, out: &mut String) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if (c as u32) > 0xffff && prng.chance(500) => {
                let value = c as u32 - 0x10000;
                out.push_str(&format!("\\u{:04x}\\u{:04x}", 0xd800 + (value >> 10), 0xdc00 + (value & 0x3ff)));
            }
            c if (c as u32) > 0x7f && prng.chance(300) && (c as u32) <= 0xffff => out.push_str(&format!("\\u{:04X}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn encode(value: &Value, prng: &mut Prng, out: &mut String) {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(flag) => out.push_str(if *flag { "true" } else { "false" }),
        Value::Number(text) => out.push_str(text),
        Value::Text(text) => encode_text(text, prng, out),
        Value::List(items) => {
            out.push('[');
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                out.push_str(space(prng));
                encode(item, prng, out);
            }
            out.push_str(space(prng));
            out.push(']');
        }
        Value::Object(fields) => {
            out.push('{');
            for (index, (key, item)) in fields.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                out.push_str(space(prng));
                encode_text(key, prng, out);
                out.push_str(space(prng));
                out.push(':');
                out.push_str(space(prng));
                encode(item, prng, out);
            }
            out.push_str(space(prng));
            out.push('}');
        }
    }
}

const CHARS: [char; 12] = ['a', 'Z', '0', '-', '"', '\\', '\n', '\u{1}', 'é', '中', '😀', ' '];

fn text(prng: &mut Prng) -> String {
    (0..prng.below(8)).map(|_| *prng.pick(&CHARS)).collect()
}

fn value(prng: &mut Prng, depth: u64) -> Value {
    let leaf = depth >= VALUE_DEPTH_MAX || prng.chance(400);
    match prng.below(if leaf { 4 } else { 6 }) {
        0 => Value::Null,
        1 => Value::Bool(prng.chance(500)),
        2 => Value::Number(prng.pick(&["0", "-12", "3.25", "1e9", "18446744073709551615"]).to_string()),
        3 => Value::Text(text(prng)),
        4 => Value::List((0..prng.below(4)).map(|_| value(prng, depth + 1)).collect()),
        _ => Value::Object((0..prng.below(4)).map(|_| (text(prng), value(prng, depth + 1))).collect()),
    }
}

struct Package {
    id: String,
    name: String,
    proc_macro: bool,
    lib: bool,
    deps: Vec<(usize, Vec<Option<&'static str>>)>,
}

fn graph(prng: &mut Prng) -> Vec<Package> {
    let count = prng.between(1, PACKAGES_MAX) as usize;
    let mut packages: Vec<Package> = (0..count)
        .map(|index| Package {
            id: format!("path+file:///w/p{index}#crate-{index}@0.1.0"),
            name: format!("crate-{index}"),
            proc_macro: prng.chance(150),
            lib: prng.chance(850),
            deps: Vec::new(),
        })
        .collect();
    for (index, package) in packages.iter_mut().enumerate() {
        for _ in 0..prng.below(DEPS_MAX + 1) {
            let to = prng.index(count);
            if to == index {
                continue;
            }
            let mut kinds: Vec<Option<&'static str>> = Vec::new();
            for kind in [None, Some("build"), Some("dev")] {
                if prng.chance(450) {
                    kinds.push(kind);
                }
            }
            if !kinds.is_empty() {
                package.deps.push((to, kinds));
            }
        }
    }
    packages
}

fn metadata(packages: &[Package]) -> Value {
    let mut list = Vec::new();
    let mut nodes = Vec::new();
    for package in packages {
        let mut targets = vec![obj(&[
            ("kind", Value::List(vec![Value::Text("bin".to_string())])),
            ("name", Value::Text(format!("{}-cli", package.name))),
        ])];
        if package.proc_macro {
            targets.push(obj(&[
                ("kind", Value::List(vec![Value::Text("proc-macro".to_string())])),
                ("name", Value::Text(package.name.clone())),
            ]));
        } else if package.lib {
            targets.push(obj(&[
                ("kind", Value::List(vec![Value::Text("lib".to_string())])),
                ("name", Value::Text(package.name.clone())),
            ]));
        }
        targets.push(obj(&[
            ("kind", Value::List(vec![Value::Text("custom-build".to_string())])),
            ("name", Value::Text("build-script-build".to_string())),
        ]));
        list.push(obj(&[
            ("id", Value::Text(package.id.clone())),
            ("name", Value::Text(package.name.clone())),
            ("targets", Value::List(targets)),
        ]));
        let deps = package
            .deps
            .iter()
            .map(|(to, kinds)| {
                let kinds = kinds
                    .iter()
                    .map(|kind| {
                        obj(&[
                            ("kind", kind.map_or(Value::Null, |kind| Value::Text(kind.to_string()))),
                            ("target", Value::Null),
                        ])
                    })
                    .collect();
                obj(&[("pkg", Value::Text(packages[*to].id.clone())), ("dep_kinds", Value::List(kinds))])
            })
            .collect();
        nodes.push(obj(&[("id", Value::Text(package.id.clone())), ("deps", Value::List(deps))]));
    }
    obj(&[
        ("packages", Value::List(list)),
        ("resolve", obj(&[("nodes", Value::List(nodes))])),
        ("version", Value::Number("1".to_string())),
    ])
}

fn obj(fields: &[(&str, Value)]) -> Value {
    Value::Object(fields.iter().map(|(key, value)| (key.to_string(), value.clone())).collect())
}

fn expected_hosts(packages: &[Package]) -> Vec<String> {
    let mut stack: Vec<usize> = (0..packages.len()).filter(|index| packages[*index].proc_macro).collect();
    for package in packages {
        for (to, kinds) in &package.deps {
            if kinds.contains(&Some("build")) {
                stack.push(*to);
            }
        }
    }
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    while let Some(index) = stack.pop() {
        if !seen.insert(index) {
            continue;
        }
        for (to, kinds) in &packages[index].deps {
            if kinds.iter().any(|kind| kind.is_none() || *kind == Some("build")) {
                stack.push(*to);
            }
        }
    }
    let names: BTreeMap<String, ()> = seen
        .iter()
        .filter(|index| !packages[**index].proc_macro && packages[**index].lib)
        .map(|index| (packages[*index].name.replace('-', "_"), ()))
        .collect();
    names.into_keys().collect()
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x6a73_6f6e);
    for _ in 0..VALUES_PER_SEED {
        let original = value(&mut prng, 0);
        let mut text = String::new();
        encode(&original, &mut prng, &mut text);
        match parse(&text) {
            Ok(parsed) if parsed == original => {}
            Ok(parsed) => {
                return Err(violation(
                    "JsonRoundTrip",
                    seed,
                    format!("{text:?} parsed as {parsed:?}, wrote {original:?}"),
                ));
            }
            Err(error) => return Err(violation("JsonRejects", seed, format!("{text:?}: {error}"))),
        }
        stats.keys += 1;
    }
    let packages = graph(&mut prng);
    let mut text = String::new();
    encode(&metadata(&packages), &mut prng, &mut text);
    let want = expected_hosts(&packages);
    match host_crates(&text) {
        Ok(got) if got == want => {}
        Ok(got) => return Err(violation("HostSetWrong", seed, format!("host crates {got:?}, expected {want:?}"))),
        Err(error) => return Err(violation("HostSetRejects", seed, error)),
    }
    stats.keys += 1;
    Ok(())
}
