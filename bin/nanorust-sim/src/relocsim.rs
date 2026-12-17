use crate::{Stats, Violation};
use nanorust::derive::{Directives, Facts, Kind, matches, script_manifest};
use nanorust::relocate::{Anchors, Refusal, script_roots, tokens};
use nanorust::roots::{Root, Roots};
use nanorust::sha256::{Digest, digest};
use nanorust_sim_core::{Check, Prng};
use std::collections::BTreeMap;
use std::path::Path;

pub const BASES: [&str; 5] = [
    "/home/alice/.agents/wt-3",
    "/tmp/w7",
    "/Users/bob/work/.trees/feature",
    "/srv/ci/build-1234/checkout",
    "/h",
];
pub const TEXTS_MAX: u64 = 24;
pub const FRAGMENTS_MAX: u64 = 6;
pub const SUFFIXES: [&str; 6] = ["", "/", "/src/lib.rs", "/native/nanorust-cc", "/include/openssl", "/lib64"];
pub const SEPARATORS: [&str; 7] = [" ", "=", ":", ";", "\n", "\"", " -I"];
pub const WORDS: [&str; 6] = ["cargo", "rustc-link-lib=static=aws_lc", "warning", "x86_64", "OUT", "lib.rs"];
pub const NEUTRAL: [&str; 3] = ["/usr/bin/cc", "/usr/lib/x86_64-linux-gnu", "/etc/ssl/certs"];
pub const PACKAGE_FILES: [&str; 6] = [
    "Cargo.toml",
    "build.rs",
    "src/lib.rs",
    "aws-lc/crypto/a.c",
    "aws-lc/include/b.h",
    "builder/main.rs",
];

#[derive(Clone, Debug)]
struct World {
    base: String,
    shared_cargo: bool,
    home: String,
    files: BTreeMap<String, Vec<u8>>,
    env: Vec<(String, String)>,
}

impl World {
    fn ws(&self) -> String {
        format!("{}/proj", self.base)
    }

    fn target(&self) -> String {
        format!("{}/target", self.ws())
    }

    fn cargo_home(&self) -> String {
        if self.shared_cargo {
            "/opt/.cargo".to_string()
        } else {
            format!("{}/.cargo", self.base)
        }
    }

    fn sysroot(&self) -> String {
        "/opt/rust/toolchains/nightly-2026-11-13".to_string()
    }

    fn out_dir(&self) -> String {
        format!("{}/release/build/aws-lc-sys-0123abcd/out", self.target())
    }

    fn package(&self) -> String {
        format!("{}/registry/src/index.crates.io-0/aws-lc-sys-0.47.0", self.cargo_home())
    }

    fn anchors_paths(&self) -> [String; 6] {
        [
            self.ws(),
            self.target(),
            self.cargo_home(),
            self.sysroot(),
            self.home.clone(),
            self.out_dir(),
        ]
    }

    fn roots(&self) -> Result<Roots, String> {
        script_roots(&[
            (Root::Ws, self.ws()),
            (Root::Target, self.target()),
            (Root::CargoHome, self.cargo_home()),
            (Root::Sysroot, self.sysroot()),
            (Root::Home, self.home.clone()),
        ])
        .map_err(|error| error.to_string())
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
        Ok(self
            .0
            .files
            .keys()
            .filter_map(|path| path.strip_prefix(&prefix).map(str::to_string))
            .collect())
    }
}

#[derive(Clone, Copy, Debug)]
enum Fragment {
    Anchor(usize, usize),
    Word(usize),
    Neutral(usize),
    Shorter(usize),
    Longer(usize),
    Doubled(usize),
    Token(usize),
}

#[derive(Clone, Debug)]
struct Shape {
    parts: Vec<(usize, Fragment)>,
}

impl Shape {
    fn generate(prng: &mut Prng) -> Shape {
        let count = prng.between(1, FRAGMENTS_MAX);
        let mut parts = Vec::new();
        for _ in 0..count {
            let separator = prng.index(SEPARATORS.len());
            let fragment = match prng.weighted(&[10, 3, 2, 1, 1, 1, 1]) {
                0 => Fragment::Anchor(prng.index(6), prng.index(SUFFIXES.len())),
                1 => Fragment::Word(prng.index(WORDS.len())),
                2 => Fragment::Neutral(prng.index(NEUTRAL.len())),
                3 => Fragment::Shorter(prng.index(6)),
                4 => Fragment::Longer(prng.index(6)),
                5 => Fragment::Doubled(prng.index(6)),
                _ => Fragment::Token(prng.index(tokens().len())),
            };
            parts.push((separator, fragment));
        }
        Shape { parts }
    }

    fn clean(&self) -> bool {
        self.parts
            .iter()
            .all(|(_, fragment)| matches!(fragment, Fragment::Anchor(..) | Fragment::Word(_) | Fragment::Neutral(_)))
    }

    fn holds_token(&self) -> bool {
        self.parts.iter().any(|(_, fragment)| matches!(fragment, Fragment::Token(_)))
    }

    fn text(&self, world: &World) -> String {
        let paths = world.anchors_paths();
        let mut out = String::new();
        for (separator, fragment) in &self.parts {
            out.push_str(SEPARATORS[*separator]);
            match fragment {
                Fragment::Anchor(index, suffix) => {
                    out.push_str(&paths[*index]);
                    out.push_str(SUFFIXES[*suffix]);
                }
                Fragment::Word(index) => out.push_str(WORDS[*index]),
                Fragment::Neutral(index) => out.push_str(NEUTRAL[*index]),
                Fragment::Shorter(index) => out.push_str(&paths[*index][..paths[*index].len() - 1]),
                Fragment::Longer(index) => {
                    out.push_str(&paths[*index]);
                    out.push('x');
                }
                Fragment::Doubled(index) => {
                    out.push('/');
                    out.push_str(&paths[*index]);
                }
                Fragment::Token(index) => out.push_str(tokens()[*index]),
            }
        }
        out
    }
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

fn world(prng: &mut Prng, base: &str, shared_cargo: bool, home_tag: &str, files: &[(&str, Vec<u8>)]) -> World {
    let home = if prng.chance(500) {
        format!("{base}/.nanorust")
    } else {
        format!("/var/tmp/.nanorust-{home_tag}")
    };
    let mut world = World {
        base: base.to_string(),
        shared_cargo,
        home,
        files: BTreeMap::new(),
        env: Vec::new(),
    };
    let package = world.package();
    for (relative, bytes) in files {
        world.files.insert(format!("{package}/{relative}"), bytes.clone());
    }
    let native = format!("{}/native", world.home);
    world.env = vec![
        ("AR".to_string(), format!("{native}/nanorust-ar")),
        ("CC".to_string(), format!("{native}/nanorust-cc")),
        ("CXX".to_string(), format!("{native}/nanorust-c++")),
        ("OUT_DIR".to_string(), world.out_dir()),
    ];
    world
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x7265_6c6f_6361_7465);
    let base_a = BASES[prng.index(BASES.len())];
    let mut base_b = BASES[prng.index(BASES.len())];
    if base_b == base_a {
        base_b = BASES[(BASES.iter().position(|candidate| *candidate == base_a).expect("base") + 1) % BASES.len()];
    }
    let shared_cargo = prng.chance(500);
    let files: Vec<(&str, Vec<u8>)> = PACKAGE_FILES
        .iter()
        .map(|relative| {
            let length = prng.between(1, 48);
            (*relative, (0..length).map(|_| prng.next_u64() as u8).collect())
        })
        .collect();
    let a = world(&mut prng, base_a, shared_cargo, "a", &files);
    let b = world(&mut prng, base_b, shared_cargo, "b", &files);
    let target = b.target();
    let target = Path::new(&target);
    let mount = target.join("debug");
    let output = Path::new("debug/examples/app");
    let stage = nanorust::layout::relocation_parent(target, output, |dir| dir == mount || dir == target);
    if stage != mount {
        return Err(violation(
            "CrossMountStage",
            seed,
            format!("{} staged under {}", output.display(), stage.display()),
        ));
    }
    check_texts(seed, &mut prng, &a, &b, stats)?;
    check_script(seed, &mut prng, &a, &b, stats)
}

fn check_texts(seed: u64, prng: &mut Prng, a: &World, b: &World, stats: &mut Stats) -> Result<(), Violation> {
    let roots_a = a.roots().map_err(|error| violation("RootsError", seed, error))?;
    let roots_b = b.roots().map_err(|error| violation("RootsError", seed, error))?;
    let anchors_a = Anchors::new(&roots_a, Some(&a.out_dir()));
    let anchors_b = Anchors::new(&roots_b, Some(&b.out_dir()));
    let count = prng.between(1, TEXTS_MAX);
    let mut forms: BTreeMap<String, String> = BTreeMap::new();
    let mut texts: Vec<String> = Vec::new();
    for _ in 0..count {
        let shape = Shape::generate(prng);
        let text_a = shape.text(a);
        let tokenized = anchors_a.tokenize(&text_a);
        if shape.holds_token() && !matches!(tokenized, Err(Refusal::HoldsToken(_))) {
            return Err(violation("TokenAccepted", seed, format!("{text_a:?} tokenized to {tokenized:?}")));
        }
        if let Ok(tokenized) = &tokenized {
            let back = anchors_a.expand(tokenized);
            if back.as_deref() != Ok(text_a.as_str()) {
                return Err(violation("RoundTrip", seed, format!("{text_a:?} -> {tokenized:?} -> {back:?}")));
            }
        }
        if shape.clean() {
            let text_b = shape.text(b);
            let tokenized_b = anchors_b.tokenize(&text_b);
            if tokenized.is_err() || tokenized != tokenized_b {
                return Err(violation(
                    "NotRelocated",
                    seed,
                    format!("{text_a:?} -> {tokenized:?} but {text_b:?} -> {tokenized_b:?}"),
                ));
            }
            let moved = anchors_b.expand(tokenized.as_ref().expect("checked above"));
            if moved.as_deref() != Ok(text_b.as_str()) {
                return Err(violation(
                    "NotRelocated",
                    seed,
                    format!("{text_a:?} expanded in the moved world to {moved:?}"),
                ));
            }
        }
        texts.push(text_a);
        stats.keys += 1;
    }
    texts.push(format!("{}/src", a.ws()));
    texts.push(format!("{}/src", Root::Ws.placeholder()));
    texts.push(format!("{}{}/src", nanorust::relocate::ABSOLUTE_TOKEN, a.ws()));
    for text in texts {
        let form = anchors_a.key_form(&text);
        if let Some(seen) = forms.get(&form)
            && *seen != text
        {
            return Err(violation(
                "KeyFormCollision",
                seed,
                format!("{seen:?} and {text:?} both key as {form:?}"),
            ));
        }
        forms.insert(form, text);
    }
    Ok(())
}

fn check_script(seed: u64, prng: &mut Prng, a: &World, b: &World, stats: &mut Stats) -> Result<(), Violation> {
    let roots_a = a.roots().map_err(|error| violation("RootsError", seed, error))?;
    let roots_b = b.roots().map_err(|error| violation("RootsError", seed, error))?;
    let absolute = prng.chance(300);
    let changed: Vec<String> = match prng.index(3) {
        0 => Vec::new(),
        1 => vec!["aws-lc".to_string(), "builder".to_string()],
        _ => vec!["build.rs".to_string(), "aws-lc/include".to_string()],
    };
    let directives = |world: &World| Directives {
        changed: changed
            .iter()
            .map(|path| {
                if absolute {
                    format!("{}/{path}", world.package())
                } else {
                    path.clone()
                }
            })
            .collect(),
        env: vec![
            "AR".to_string(),
            "AWS_LC_SYS_STATIC".to_string(),
            "CC".to_string(),
            "CXX".to_string(),
        ],
    };
    let pinned = prng.chance(250);
    let output = if pinned {
        format!("cargo:rustc-env=TOOL={}/native/tool\n", a.home)
    } else {
        "cargo:rustc-link-lib=static=aws_lc_0_47_0\n".to_string()
    };
    let mut held = [false; Root::COUNT];
    roots_a.held_in(output.as_bytes(), &mut held);
    let manifest = script_manifest(&directives(a), &roots_a, &a.package(), &held, 0, &WorldFacts(a))
        .map_err(|error| violation("ManifestError", seed, error))?;
    if !matches(&manifest, &roots_a, &a.package(), &WorldFacts(a)) {
        return Err(violation(
            "ScriptSelfMiss",
            seed,
            format!("{manifest:?} does not match the world that wrote it"),
        ));
    }
    let moved = matches(&manifest, &roots_b, &b.package(), &WorldFacts(b));
    if moved == pinned {
        return Err(violation(
            if pinned { "ScriptPinIgnored" } else { "ScriptNotRelocated" },
            seed,
            format!(
                "pinned={pinned} matched={moved} manifest {manifest:?} home {} -> {}",
                a.home, b.home
            ),
        ));
    }
    let watched: Vec<&str> = if changed.is_empty() {
        PACKAGE_FILES.to_vec()
    } else {
        PACKAGE_FILES
            .iter()
            .copied()
            .filter(|file| changed.iter().any(|path| *file == path || file.starts_with(&format!("{path}/"))))
            .collect()
    };
    let edited_file = watched[prng.index(watched.len())];
    let mut edited = b.clone();
    edited
        .files
        .get_mut(&format!("{}/{edited_file}", b.package()))
        .expect("watched file exists")
        .push(0x5a);
    if matches(&manifest, &roots_b, &b.package(), &WorldFacts(&edited)) {
        return Err(violation(
            "ScriptBlindToFile",
            seed,
            format!("{edited_file} changed yet {manifest:?} matched"),
        ));
    }
    let mut compiler = b.clone();
    compiler.env.iter_mut().find(|(name, _)| name == "CC").expect("CC is set").1 = "/usr/bin/gcc".to_string();
    if matches(&manifest, &roots_b, &b.package(), &WorldFacts(&compiler)) {
        return Err(violation("ScriptBlindToEnv", seed, format!("CC changed yet {manifest:?} matched")));
    }
    stats.keys += 4;
    Ok(())
}
