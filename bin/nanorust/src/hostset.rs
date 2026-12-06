use crate::json::{self, Value};
use std::collections::{BTreeMap, BTreeSet};

pub fn host_crates(metadata: &str) -> Result<Vec<String>, String> {
    let root = json::parse(metadata)?;
    let mut lib_names: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut proc_macros: BTreeSet<&str> = BTreeSet::new();
    for package in root.get("packages").map_or(&[][..], Value::list) {
        let Some(id) = package.get("id").and_then(Value::text) else {
            continue;
        };
        for target in package.get("targets").map_or(&[][..], Value::list) {
            let kinds: Vec<&str> = target
                .get("kind")
                .map_or(&[][..], Value::list)
                .iter()
                .filter_map(Value::text)
                .collect();
            let Some(name) = target.get("name").and_then(Value::text) else {
                continue;
            };
            if kinds.contains(&"proc-macro") {
                proc_macros.insert(id);
            }
            if kinds.iter().any(|kind| matches!(*kind, "lib" | "rlib" | "dylib" | "proc-macro")) {
                lib_names.entry(id).or_default().push(name.replace('-', "_"));
            }
        }
    }
    let resolve = root.get("resolve").ok_or("metadata has no resolve graph")?;
    let mut edges: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut host: Vec<&str> = proc_macros.iter().copied().collect();
    for node in resolve.get("nodes").map_or(&[][..], Value::list) {
        let Some(id) = node.get("id").and_then(Value::text) else { continue };
        let list = edges.entry(id).or_default();
        for dep in node.get("deps").map_or(&[][..], Value::list) {
            let Some(pkg) = dep.get("pkg").and_then(Value::text) else {
                continue;
            };
            let kinds: Vec<Option<&str>> = dep
                .get("dep_kinds")
                .map_or(&[][..], Value::list)
                .iter()
                .map(|kind| kind.get("kind").and_then(Value::text))
                .collect();
            let normal = kinds.contains(&None)
                || (nanorust_sim_core::armed(nanorust_sim_core::Canary::HostsetFollowsDevDeps) && kinds.contains(&Some("dev")));
            let build = kinds.contains(&Some("build"));
            if build {
                host.push(pkg);
            }
            if normal || build {
                list.push(pkg);
            }
        }
    }
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    while let Some(id) = host.pop() {
        if !seen.insert(id) {
            continue;
        }
        for dep in edges.get(id).map_or(&[][..], Vec::as_slice) {
            if !seen.contains(dep) {
                host.push(dep);
            }
        }
    }
    let mut names: Vec<String> = seen
        .iter()
        .filter(|id| !proc_macros.contains(*id))
        .flat_map(|id| lib_names.get(id).cloned().unwrap_or_default())
        .collect();
    names.sort();
    names.dedup();
    Ok(names)
}
