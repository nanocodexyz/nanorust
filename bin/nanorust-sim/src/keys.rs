use crate::{Stats, Violation};
use nanorust::derive::{Facts, Identity, Kind, manifest, matches, pre_key};
use nanorust::invocation;
use nanorust::key::Manifest;
use nanorust::roots::{Root, Roots};
use nanorust::sha256::{Digest, digest};
use nanorust_index::DenseBitSet;
use nanorust_sim_core::{Check, Prng};
use std::collections::BTreeMap;

pub const EXTERNS_MAX: u64 = 4;
pub const BASES: [&str; 5] = [
    "/home/alice/src",
    "/tmp/w7",
    "/Users/bob/work/repos",
    "/srv/ci/build-1234/checkout",
    "/h",
];

#[derive(Clone, Debug)]
struct World {
    base: String,
    shared: bool,
    name: String,
    files: BTreeMap<String, Vec<u8>>,
    env: Vec<(String, String)>,
    args: Vec<String>,
    toolchain: String,
    backend: String,
    linker: String,
}

impl World {
    fn ws(&self) -> String {
        format!("{}/{}", self.base, self.name)
    }

    fn target(&self) -> String {
        format!("{}/target", self.ws())
    }

    fn cargo_home(&self) -> String {
        if self.shared {
            "/opt/cargo".to_string()
        } else {
            format!("{}/.cargo", self.base)
        }
    }

    fn sysroot(&self) -> String {
        "/opt/rust/toolchains/nightly-2026-11-13".to_string()
    }

    fn roots(&self) -> Roots {
        Roots::new(&[
            (Root::Ws, self.ws()),
            (Root::Target, self.target()),
            (Root::CargoHome, self.cargo_home()),
            (Root::Sysroot, self.sysroot()),
        ])
        .expect("generated roots are valid")
    }
}

struct WorldFacts<'a>(&'a World);

impl Facts for WorldFacts<'_> {
    fn variables(&self) -> Vec<(String, String)> {
        self.0.env.clone()
    }

    fn variable(&self, name: &str) -> Option<String> {
        self.0.env.iter().find(|(key, _)| key == name).map(|(_, value)| value.clone())
    }

    fn digest(&self, path: &str) -> Result<Digest, String> {
        self.0
            .files
            .get(path)
            .map(|bytes| digest(bytes))
            .ok_or_else(|| format!("no file {path}"))
    }

    fn kind(&self, path: &str) -> Kind {
        if self.0.files.contains_key(path) {
            return Kind::File;
        }
        let prefix = format!("{path}/");
        if self.0.files.keys().any(|file| file.starts_with(&prefix)) {
            Kind::Directory
        } else {
            Kind::Missing
        }
    }

    fn list(&self, directory: &str) -> Vec<(String, u64)> {
        let prefix = format!("{directory}/");
        self.0
            .files
            .iter()
            .filter(|(path, _)| path.starts_with(&prefix) && !path[prefix.len()..].contains('/'))
            .map(|(path, bytes)| (path.clone(), bytes.len() as u64))
            .collect()
    }

    fn modified_nanos(&self, _path: &str) -> Result<i128, String> {
        Ok(0)
    }

    fn walk(&self, directory: &str, _skip: &[&str]) -> Result<Vec<String>, String> {
        let prefix = format!("{directory}/");
        Ok(self.0.files.keys().filter(|path| path.starts_with(&prefix)).cloned().collect())
    }
}

fn bytes(prng: &mut Prng) -> Vec<u8> {
    let length = prng.between(1, 64);
    (0..length).map(|_| prng.next_u64() as u8).collect()
}

fn generate(seed: u64, base: &str, shared: bool) -> World {
    let mut prng = Prng::new(seed);
    let name = format!("crate{}", prng.below(1000));
    let mut world = World {
        base: base.to_string(),
        shared,
        name: name.clone(),
        files: BTreeMap::new(),
        env: Vec::new(),
        args: Vec::new(),
        toolchain: "rustc 1.102.0-nightly (8eb778d04 2026-11-12)".to_string(),
        backend: format!("nanorust-{}", prng.below(100)),
        linker: "cc".to_string(),
    };
    let ws = world.ws();
    let target = world.target();
    let cargo_home = world.cargo_home();
    let deps = format!("{target}/release/deps");
    let hash = format!("{:016x}", prng.next_u64());
    world.files.insert(format!("{ws}/Cargo.toml"), bytes(&mut prng));
    world.files.insert(format!("{ws}/src/lib.rs"), bytes(&mut prng));
    world.files.insert(format!("{ws}/src/module.rs"), bytes(&mut prng));
    world.files.insert(
        format!("{cargo_home}/registry/src/index/dep-0.{}.0/src/lib.rs", prng.below(9)),
        bytes(&mut prng),
    );
    let mut args: Vec<String> = vec![
        "--crate-name".to_string(),
        name.clone(),
        "--edition=2021".to_string(),
        "src/lib.rs".to_string(),
        "--crate-type".to_string(),
        "lib".to_string(),
        "--emit=dep-info,metadata,link".to_string(),
        "-C".to_string(),
        format!("opt-level={}", prng.below(4)),
        "-C".to_string(),
        format!("metadata={hash}"),
        "-C".to_string(),
        format!("extra-filename=-{hash}"),
        "--out-dir".to_string(),
        deps.clone(),
        "-L".to_string(),
        format!("dependency={deps}"),
    ];
    if prng.chance(500) {
        args.extend(["--color".to_string(), "always".to_string()]);
    }
    for index in 0..prng.between(0, EXTERNS_MAX) {
        let registry = prng.chance(400);
        let path = if registry {
            format!(
                "{cargo_home}/registry/cache/dep{index}/libdep{index}-{:08x}.rlib",
                prng.next_u64() as u32
            )
        } else {
            format!("{deps}/libdep{index}-{:08x}.rlib", prng.next_u64() as u32)
        };
        world.files.insert(path.clone(), bytes(&mut prng));
        args.extend(["--extern".to_string(), format!("dep{index}={path}")]);
    }
    if prng.chance(400) {
        let out = format!("{target}/release/build/{name}-{:08x}/out", prng.next_u64() as u32);
        for library in 0..prng.between(1, 3) {
            world.files.insert(format!("{out}/libnative{library}.a"), bytes(&mut prng));
        }
        args.extend([
            "-L".to_string(),
            format!("native={out}"),
            "-l".to_string(),
            "static=native0".to_string(),
        ]);
    }
    if prng.chance(300) {
        let script = format!("{ws}/link.x");
        world.files.insert(script.clone(), bytes(&mut prng));
        let spelled = if prng.chance(500) {
            format!("link-arg=-T{script}")
        } else {
            format!("link-arg=-Wl,-T,{script}")
        };
        args.extend(["-C".to_string(), spelled]);
    }
    if prng.chance(500) {
        let plugin = "/opt/nanorust/lib/librustc_codegen_nanorust.so".to_string();
        world.files.insert(plugin.clone(), bytes(&mut prng));
        args.push(format!("-Zcodegen-backend={plugin}"));
    }
    world.args = args;
    world.env = vec![
        ("CARGO".to_string(), format!("{cargo_home}/bin/cargo")),
        ("CARGO_PKG_NAME".to_string(), name.clone()),
        ("CARGO_PKG_VERSION".to_string(), format!("0.{}.0", prng.below(9))),
        ("CARGO_MANIFEST_DIR".to_string(), ws.clone()),
        ("CARGO_MANIFEST_PATH".to_string(), format!("{ws}/Cargo.toml")),
        ("PATH".to_string(), format!("{cargo_home}/bin:/usr/bin")),
        ("HOME".to_string(), base.to_string()),
        ("CARGO_TERM_COLOR".to_string(), "auto".to_string()),
        ("NANORUST_QUIET".to_string(), "1".to_string()),
    ];
    if prng.chance(500) {
        world.env.push(("CARGO_FEATURE_STD".to_string(), "1".to_string()));
    }
    world
}

fn key(world: &World) -> Result<Digest, String> {
    let invocation = invocation::parse(&world.args).map_err(|probe| format!("probe {probe:?}"))?;
    let roots = world.roots();
    let identity = Identity {
        toolchain: &world.toolchain,
        backend: &world.backend,
        linker: &world.linker,
    };
    pre_key(&invocation, &roots, &world.ws(), &identity, &WorldFacts(world)).map(|derived| derived.pre_key)
}

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x6b65_7973);
    let base = BASES[prng.index(BASES.len())];
    let shared = prng.chance(500);
    let world = generate(seed, base, shared);
    let original = key(&world).map_err(|error| violation("KeyError", seed, error))?;
    let mut same: Vec<(String, World)> = Vec::new();
    let mut different: Vec<(String, World)> = Vec::new();
    let mut moved_base = BASES[prng.index(BASES.len())];
    if moved_base == base {
        moved_base = BASES[(BASES.iter().position(|candidate| *candidate == base).expect("base") + 1) % BASES.len()];
    }
    same.push(("the same world".to_string(), world.clone()));
    same.push((
        format!("the checkout moved from {base} to {moved_base}"),
        generate(seed, moved_base, shared),
    ));
    let mut shuffled = world.clone();
    shuffled.env.reverse();
    same.push(("environment in another order".to_string(), shuffled));
    for name in ["PATH", "HOME", "CARGO_TERM_COLOR", "NANORUST_QUIET"] {
        let mut changed = world.clone();
        for (key, value) in changed.env.iter_mut() {
            if key == name {
                value.push_str("-changed");
            }
        }
        same.push((format!("unkeyed variable {name} changed"), changed));
    }
    let mut colored = world.clone();
    colored.args.extend(["--color".to_string(), "never".to_string()]);
    same.push(("--color never added".to_string(), colored));
    for path in world.files.keys() {
        if path.ends_with(".rs") {
            continue;
        }
        let mut changed = world.clone();
        changed.files.get_mut(path).expect("file").push(0x5a);
        different.push((format!("input file {path} changed"), changed));
    }
    for name in ["CARGO_PKG_VERSION", "CARGO_PKG_NAME", "CARGO"] {
        let mut changed = world.clone();
        for (key, value) in changed.env.iter_mut() {
            if key == name {
                value.push('x');
            }
        }
        different.push((format!("keyed variable {name} changed"), changed));
    }
    let mut added = world.clone();
    added.env.push(("CARGO_FEATURE_EXTRA".to_string(), "1".to_string()));
    different.push(("keyed variable CARGO_FEATURE_EXTRA added".to_string(), added));
    let mut optimized = world.clone();
    optimized.args.extend(["-C".to_string(), "debug-assertions=on".to_string()]);
    different.push(("an argument added".to_string(), optimized));
    for (field, label) in [(0, "toolchain"), (1, "backend"), (2, "linker")] {
        let mut changed = world.clone();
        match field {
            0 => changed.toolchain.push('+'),
            1 => changed.backend.push('+'),
            _ => changed.linker = "clang".to_string(),
        }
        different.push((format!("{label} identity changed"), changed));
    }
    for (label, variant) in &same {
        let derived = key(variant).map_err(|error| violation("KeyError", seed, format!("{label}: {error}")))?;
        if derived != original {
            return Err(violation(
                "KeyUnstable",
                seed,
                format!(
                    "{label} changed the key {} -> {}; arguments {}",
                    original.hex(),
                    derived.hex(),
                    world.args.join(" ")
                ),
            ));
        }
    }
    for (label, variant) in &different {
        let derived = key(variant).map_err(|error| violation("KeyError", seed, format!("{label}: {error}")))?;
        if derived == original {
            return Err(violation("KeyBlind", seed, format!("{label} kept the key {}", original.hex())));
        }
    }
    stats.keys += (same.len() + different.len()) as u64;
    check_manifest(seed, &world, &generate(seed, moved_base, shared), stats)?;
    check_normalize(seed, &world)?;
    check_retain(seed, stats)
}

pub const RETAIN_BLOBS_MAX: u64 = 40;
pub const RETAIN_ENTRIES_MAX: u64 = 24;

fn retain_violation(seed: u64, detail: String) -> Violation {
    violation("GcPlan", seed, detail)
}

fn check_retain(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    use nanorust::retain::{self, Blob, Entry, Kind};
    use std::time::Duration;
    let mut prng = Prng::new(seed ^ 0x6763_706c);
    let hour = 3600u64;
    let blob_count = 1 + prng.below(RETAIN_BLOBS_MAX);
    let mut blobs: BTreeMap<Digest, Blob> = BTreeMap::new();
    let mut digests: Vec<Digest> = Vec::new();
    for index in 0..blob_count {
        let digest = digest(format!("blob {seed} {index}").as_bytes());
        let age = if prng.chance(250) {
            prng.below(500)
        } else {
            600 + prng.below(10 * 24 * hour)
        };
        blobs.insert(
            digest,
            Blob {
                bytes: 1 + prng.below(1 << 20),
                age: Duration::from_secs(age),
            },
        );
        digests.push(digest);
    }
    let entry_count = 1 + prng.below(RETAIN_ENTRIES_MAX);
    let mut entries: Vec<Entry> = Vec::new();
    for index in 0..entry_count {
        let kind = if index == 0 || prng.chance(500) {
            Kind::Incremental
        } else {
            Kind::Action
        };
        let age = if index == 0 { prng.below(hour) } else { prng.below(6 * 24 * hour) };
        let mut referenced: Vec<Digest> = (0..1 + prng.below(4)).map(|_| digests[prng.index(digests.len())]).collect();
        if prng.chance(100) {
            referenced.push(digest(format!("missing {seed} {index}").as_bytes()));
        }
        entries.push(Entry {
            kind,
            key: digest(format!("entry {seed} {index}").as_bytes()),
            age: Duration::from_secs(age),
            blobs: referenced,
        });
    }
    let total: u64 = blobs.values().map(|blob| blob.bytes).sum();
    let limit = if prng.chance(300) { total } else { prng.below(total + 1) };
    let plan = retain::entries_to_remove(&entries, &blobs, limit);
    let mut removed = DenseBitSet::new_empty(entries.len());
    for index in plan.expired.iter().chain(&plan.evicted) {
        removed.set(*index, !prng.chance(50));
    }
    let doomed = retain::blobs_to_remove(&entries, &removed, &blobs);
    for (index, entry) in entries.iter().enumerate() {
        if retain::expired(entry) != plan.expired.contains(&index) {
            return Err(retain_violation(
                seed,
                format!("entry {index} ({:?}, age {:?}) expiry wrong", entry.kind, entry.age),
            ));
        }
        if removed.contains(index) {
            continue;
        }
        if let Some(lost) = entry.blobs.iter().find(|digest| doomed.contains(digest)) {
            return Err(retain_violation(
                seed,
                format!(
                    "blob {} deleted while kept {:?} entry {index} references it",
                    lost.hex(),
                    entry.kind
                ),
            ));
        }
    }
    if let Some(young) = doomed.iter().find(|digest| blobs[digest].age < retain::BLOB_GRACE) {
        return Err(retain_violation(
            seed,
            format!("blob {} deleted inside the grace period", young.hex()),
        ));
    }
    let order = retain::oldest_first(&entries);
    let rank = |index: usize| order.iter().position(|candidate| *candidate == index).expect("ranked");
    let survivors: Vec<usize> = (0..entries.len())
        .filter(|index| !plan.expired.contains(index) && !plan.evicted.contains(index))
        .collect();
    if let (Some(newest_evicted), Some(oldest_kept)) = (
        plan.evicted.iter().map(|index| rank(*index)).max(),
        survivors.iter().map(|index| rank(*index)).min(),
    ) && newest_evicted > oldest_kept
    {
        return Err(retain_violation(seed, "evicted an entry newer than one it kept".to_string()));
    }
    if plan.live_bytes > limit && !survivors.is_empty() {
        return Err(retain_violation(
            seed,
            format!("{} live bytes over the {limit} limit with entries left", plan.live_bytes),
        ));
    }
    stats.keys += entries.len() as u64;
    Ok(())
}

fn dep_info(world: &World) -> String {
    let ws = world.ws();
    let mut files: Vec<String> = vec!["src/lib.rs".to_string(), format!("{ws}/src/module.rs")];
    files.extend(world.files.keys().filter(|path| path.contains("/registry/src/")).cloned());
    files.push(format!("{}/lib/rustlib/src/rust/library/core/src/lib.rs", world.sysroot()));
    let mut text = format!(
        "{}/target/release/deps/{}.d: {}

",
        ws,
        world.name,
        files.join(" ")
    );
    for file in &files {
        text.push_str(&format!(
            "{file}:
"
        ));
    }
    text.push_str(&format!(
        "
# env-dep:CARGO_PKG_NAME={}
# env-dep:CARGO_MANIFEST_DIR={ws}
# env-dep:NANORUST_SIM_ABSENT
",
        world.name
    ));
    text
}

fn derive_manifest(world: &World, held: &[bool; Root::COUNT]) -> Result<Manifest, String> {
    manifest(&dep_info(world), &world.roots(), &world.ws(), held, 0, &WorldFacts(world))
}

fn check_manifest(seed: u64, world: &World, moved: &World, stats: &mut Stats) -> Result<(), Violation> {
    let fail = |kind: &str, detail: String| violation(kind, seed, detail);
    let original = derive_manifest(world, &[false; Root::COUNT]).map_err(|error| fail("ManifestError", error))?;
    let decoded = Manifest::decode(&original.encode()).map_err(|error| fail("ManifestCodec", format!("{error:?}")))?;
    if decoded != original {
        return Err(fail("ManifestCodec", "decode(encode(manifest)) differs".to_string()));
    }
    if original.files.iter().any(|(path, _)| path.contains("/lib/rustlib/")) {
        return Err(fail("ManifestKeepsSysroot", "a sysroot file reached the manifest".to_string()));
    }
    if !matches(&original, &world.roots(), &world.ws(), &WorldFacts(world)) {
        return Err(fail(
            "ManifestUnstable",
            "a fresh manifest does not match its own world".to_string(),
        ));
    }
    let relocated = derive_manifest(moved, &[false; Root::COUNT]).map_err(|error| fail("ManifestError", error))?;
    if relocated != original {
        return Err(fail(
            "ManifestUnstable",
            format!("moving the checkout from {} to {} changed the manifest", world.base, moved.base),
        ));
    }
    if !matches(&original, &moved.roots(), &moved.ws(), &WorldFacts(moved)) {
        return Err(fail(
            "ManifestUnstable",
            format!(
                "the manifest from {} does not match the checkout moved to {}",
                world.base, moved.base
            ),
        ));
    }
    let mut held = [false; Root::COUNT];
    held[Root::Ws as usize] = true;
    let pinned = derive_manifest(world, &held).map_err(|error| fail("ManifestError", error))?;
    if matches(&pinned, &moved.roots(), &moved.ws(), &WorldFacts(moved)) {
        return Err(fail(
            "ManifestBlind",
            "a manifest pinned to the workspace matches a moved checkout".to_string(),
        ));
    }
    let mut checked = 4;
    for path in world.files.keys().filter(|path| path.ends_with(".rs")) {
        let mut changed = world.clone();
        changed.files.get_mut(path).expect("file").push(0x33);
        if matches(&original, &changed.roots(), &changed.ws(), &WorldFacts(&changed)) {
            return Err(fail("ManifestBlind", format!("changing {path} keeps the manifest matching")));
        }
        let mut removed = world.clone();
        removed.files.remove(path);
        if matches(&original, &removed.roots(), &removed.ws(), &WorldFacts(&removed)) {
            return Err(fail("ManifestBlind", format!("deleting {path} keeps the manifest matching")));
        }
        checked += 2;
    }
    for (name, value) in [("CARGO_PKG_NAME", Some("other")), ("NANORUST_SIM_ABSENT", Some("now-set"))] {
        let mut changed = world.clone();
        changed.env.retain(|(key, _)| key != name);
        if let Some(value) = value {
            changed.env.push((name.to_string(), value.to_string()));
        }
        if matches(&original, &changed.roots(), &changed.ws(), &WorldFacts(&changed)) {
            return Err(fail(
                "ManifestBlind",
                format!("changing env-dep {name} keeps the manifest matching"),
            ));
        }
        checked += 1;
    }
    stats.keys += checked;
    Ok(())
}

fn check_normalize(seed: u64, world: &World) -> Result<(), Violation> {
    let roots = world.roots();
    let ws = world.ws();
    let texts = [
        format!("{ws}2/src/lib.rs"),
        format!("-L dependency={ws}/target/debug/deps --extern a={ws}x/liba.rlib"),
        format!("{}/registry and {ws}", world.cargo_home()),
        format!("prefix{ws}/not/a/root"),
    ];
    for text in texts {
        let normalized = roots.normalize(&text);
        if roots.expand(&normalized).as_deref() != Ok(text.as_str()) {
            return Err(violation(
                "NormalizeRoundTrip",
                seed,
                format!("expand(normalize({text:?})) = {:?}", roots.expand(&normalized)),
            ));
        }
        if text.starts_with(&format!("{ws}2")) && normalized != text {
            return Err(violation(
                "NormalizeOverreach",
                seed,
                format!("{text:?} normalized to {normalized:?}: {ws} is only a prefix"),
            ));
        }
    }
    Ok(())
}
