use nanorust_export::schema::{self, DefKind, NONE};
use nanorust_export::{Def, Record, S, Universe, UniverseError};
use nanorust_sim_core::{Canary, armed};
use nanorust_syntax::Edition;
use nanorust_syntax::expand::{Library, STANDARD_CRATES};
use nanorust_syntax::resolve::{Externs, Ns, Res};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::RwLock;

pub const IMPLICIT_EXTERNS: [&str; 2] = ["std", "core"];

#[derive(Default)]
struct FxHasher {
    state: u64,
}

impl Hasher for FxHasher {
    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.state;
        let mut i = 0;
        while i + 8 <= bytes.len() {
            let word = u64::from_le_bytes([
                bytes[i],
                bytes[i + 1],
                bytes[i + 2],
                bytes[i + 3],
                bytes[i + 4],
                bytes[i + 5],
                bytes[i + 6],
                bytes[i + 7],
            ]);
            h = (h.rotate_left(5) ^ word).wrapping_mul(0x517cc1b727220a95);
            i += 8;
        }
        while i < bytes.len() {
            h = (h.rotate_left(5) ^ bytes[i] as u64).wrapping_mul(0x517cc1b727220a95);
            i += 1;
        }
        self.state = h;
    }

    #[inline(always)]
    fn write_u64(&mut self, value: u64) {
        self.state = (self.state.rotate_left(5) ^ value).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline(always)]
    fn finish(&self) -> u64 {
        self.state ^ (self.state >> 32)
    }
}

type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

pub struct World<'a> {
    pub universe: Universe<'a>,
    externs: FastMap<String, Def>,
    globals: FastMap<String, Def>,
    res_cache: RwLock<FastMap<u64, Res>>,
    prelude: Option<Def>,
}

fn handle(def: Def) -> u64 {
    ((def.record as u64) << 32) | def.def as u64
}

fn unhandle(handle: u64) -> Def {
    Def {
        record: (handle >> 32) as u32,
        def: handle as u32,
    }
}

fn namespace(ns: Ns) -> u8 {
    match ns {
        Ns::Type => schema::CHILD_NS_TYPE,
        Ns::Value => schema::CHILD_NS_VALUE,
    }
}

pub fn kind_name(record: &Record, def: u32) -> &'static str {
    let kind = record.def_kind(def);
    let is = |expected: DefKind| kind == expected as u8;
    if is(DefKind::Ctor) {
        let parent = record.def_parent(def);
        let variant = parent != NONE && record.def_kind(parent) == DefKind::Variant as u8;
        let function = record.def_type(def) != NONE || armed(Canary::SyntaxResolveCtorKindIgnored);
        return match (variant, function) {
            (true, true) => "Ctor(Variant,Fn)",
            (true, false) => "Ctor(Variant,Const)",
            (false, true) => "Ctor(Struct,Fn)",
            (false, false) => "Ctor(Struct,Const)",
        };
    }
    const fn kind_table() -> [&'static str; 256] {
        let mut table = ["Other"; 256];
        table[DefKind::Mod as usize] = "Mod";
        table[DefKind::Struct as usize] = "Struct";
        table[DefKind::Union as usize] = "Union";
        table[DefKind::Enum as usize] = "Enum";
        table[DefKind::Variant as usize] = "Variant";
        table[DefKind::Trait as usize] = "Trait";
        table[DefKind::TyAlias as usize] = "TyAlias";
        table[DefKind::ForeignTy as usize] = "ForeignTy";
        table[DefKind::TraitAlias as usize] = "TraitAlias";
        table[DefKind::AssocTy as usize] = "AssocTy";
        table[DefKind::TyParam as usize] = "TyParam";
        table[DefKind::Fn as usize] = "Fn";
        table[DefKind::Const as usize] = "Const";
        table[DefKind::ConstParam as usize] = "ConstParam";
        table[DefKind::Static as usize] = "Static";
        table[DefKind::AssocFn as usize] = "AssocFn";
        table[DefKind::AssocConst as usize] = "AssocConst";
        table[DefKind::Macro as usize] = "Macro";
        table[DefKind::ExternCrate as usize] = "ExternCrate";
        table
    }
    const TABLE: [&str; 256] = kind_table();
    TABLE[kind as usize]
}

fn prelude_module(edition: Edition) -> &'static str {
    match edition {
        Edition::E2015 => "rust_2015",
        Edition::E2018 => "rust_2018",
        Edition::E2021 => "rust_2021",
        Edition::E2024 => "rust_2024",
    }
}

impl<'a> World<'a> {
    pub fn new(blobs: &[&'a [u8]], externs: &[&str], edition: Edition) -> Result<World<'a>, UniverseError> {
        let universe = Universe::new(blobs)?;
        let mut globals = FastMap::with_capacity_and_hasher(universe.records.len(), BuildHasherDefault::default());
        for (index, record) in universe.records.iter().enumerate() {
            let name = record.krate();
            if !globals.contains_key(name)
                && let Some(root) = universe.crate_root(index as u32)
            {
                globals.insert(name.to_string(), root);
            }
        }
        let mut roots = FastMap::with_capacity_and_hasher(IMPLICIT_EXTERNS.len() + externs.len(), BuildHasherDefault::default());
        for &name in IMPLICIT_EXTERNS.iter().chain(externs) {
            if !roots.contains_key(name)
                && let Some(&root) = globals.get(name)
            {
                roots.insert(name.to_string(), root);
            }
        }
        let mut world = World {
            universe,
            externs: roots,
            globals,
            res_cache: RwLock::new(FastMap::with_capacity_and_hasher(256, BuildHasherDefault::default())),
            prelude: None,
        };
        let prelude_name = prelude_module(edition);
        world.prelude = world
            .externs
            .get("std")
            .copied()
            .and_then(|root| world.public_child(root, "prelude", schema::CHILD_NS_TYPE))
            .and_then(|prelude| {
                world
                    .public_child(prelude, prelude_name, schema::CHILD_NS_TYPE)
                    .or_else(|| world.public_child(prelude, "v1", schema::CHILD_NS_TYPE))
            })
            .or_else(|| {
                world
                    .externs
                    .get("core")
                    .copied()
                    .and_then(|root| world.public_child(root, "prelude", schema::CHILD_NS_TYPE))
                    .and_then(|prelude| {
                        world
                            .public_child(prelude, prelude_name, schema::CHILD_NS_TYPE)
                            .or_else(|| world.public_child(prelude, "v1", schema::CHILD_NS_TYPE))
                    })
            });
        Ok(world)
    }

    pub fn has_prelude(&self) -> bool {
        self.prelude.is_some()
    }

    fn resolve_target(&self, raw: Def) -> Def {
        let home = self.universe.home(raw);
        let record = &self.universe.records[home.record as usize];
        if record.def_kind(home.def) == DefKind::ExternCrate as u8 {
            let krate_name = record.def_name(home.def);
            if let Some(&root) = self.globals.get(krate_name) {
                return root;
            }
        }
        home
    }

    fn public_child(&self, module: Def, name: &str, namespaces: u8) -> Option<Def> {
        let module = self.resolve_target(module);
        let record = &self.universe.records[module.record as usize];
        let row = record.child(module.def, name, namespaces)?;
        if record.u8(S::ChildFlags, row) & schema::CHILD_PUBLIC == 0 {
            return None;
        }
        let res = record.u32(S::ChildRes, row);
        if res == NONE {
            return None;
        }
        Some(self.resolve_target(Def {
            record: module.record,
            def: res,
        }))
    }

    pub fn public_children(&self, module: Def, namespaces: u8) -> Vec<(String, Def)> {
        let module = self.resolve_target(module);
        let record = &self.universe.records[module.record as usize];
        let mut out = Vec::new();
        for row in 0..record.rows(S::ChildModule) {
            if record.u32(S::ChildModule, row) != module.def {
                continue;
            }
            let flags = record.u8(S::ChildFlags, row);
            if flags & schema::CHILD_PUBLIC == 0 || flags & namespaces == 0 {
                continue;
            }
            let res = record.u32(S::ChildRes, row);
            if res == NONE {
                continue;
            }
            let name = record.str(record.u32(S::ChildName, row)).to_string();
            let target = self.resolve_target(Def {
                record: module.record,
                def: res,
            });
            out.push((name, target));
        }
        out.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| handle(a.1).cmp(&handle(b.1))));
        out.dedup_by(|a, b| a.0 == b.0 && handle(a.1) == handle(b.1));
        out
    }

    pub fn res(&self, def: Def) -> Res {
        let key = handle(def);
        if let Some(cached) = self.res_cache.read().expect("res cache read").get(&key) {
            return cached.clone();
        }
        let record = &self.universe.records[def.record as usize];
        let res = Res::Extern(key, kind_name(record, def.def), record.def_path_string(def.def));
        self.res_cache.write().expect("res cache write").insert(key, res.clone());
        res
    }

    pub fn def(&self, handle: u64) -> Def {
        unhandle(handle)
    }

    pub fn hash(&self, handle: u64) -> u128 {
        let def = unhandle(handle);
        self.universe.records[def.record as usize].def_hash(def.def)
    }
}

impl Externs for World<'_> {
    fn krate(&self, name: &str) -> Option<Res> {
        self.externs.get(name).map(|root| self.res(*root))
    }

    fn global(&self, name: &str) -> Option<Res> {
        self.globals.get(name).map(|root| self.res(*root))
    }

    fn child(&self, parent: u64, name: &str, ns: Ns) -> Option<Res> {
        self.public_child(unhandle(parent), name, namespace(ns)).map(|def| self.res(def))
    }

    fn prelude(&self, name: &str, ns: Ns) -> Option<Res> {
        self.public_child(self.prelude?, name, namespace(ns)).map(|def| self.res(def))
    }
}

pub fn load_macros(world: &World, library: &mut Library, read: &mut dyn FnMut(&str) -> Option<String>) -> usize {
    load_macros_with_edition(world, library, Edition::E2021, read)
}

pub fn load_macros_with_edition(
    world: &World,
    library: &mut Library,
    edition: Edition,
    read: &mut dyn FnMut(&str) -> Option<String>,
) -> usize {
    let mut files: FastMap<String, Option<String>> = FastMap::with_capacity_and_hasher(64, BuildHasherDefault::default());
    let mut seen: std::collections::BTreeSet<(String, String, String)> = std::collections::BTreeSet::new();
    let mut scratch = String::with_capacity(256);
    let mut loaded = 0;
    for (rec_idx, record) in world.universe.records.iter().enumerate() {
        if STANDARD_CRATES.contains(&record.krate()) {
            continue;
        }
        for row in 0..record.rows(S::ChildModule) {
            let flags = record.u8(S::ChildFlags, row);
            if flags & schema::CHILD_NS_MACRO == 0 || flags & schema::CHILD_PUBLIC == 0 {
                continue;
            }
            let def = record.u32(S::ChildRes, row);
            if def == NONE {
                continue;
            }
            let home = if record.def_flags(def) & schema::DEF_FOREIGN != 0 {
                world.universe.home(Def {
                    record: rec_idx as u32,
                    def,
                })
            } else {
                Def {
                    record: rec_idx as u32,
                    def,
                }
            };
            let home_rec = &world.universe.records[home.record as usize];
            if STANDARD_CRATES.contains(&home_rec.krate()) || home_rec.def_flags(home.def) & schema::DEF_FOREIGN != 0 {
                continue;
            }
            let Some((file, lo, hi)) = home_rec.def_span(home.def) else {
                continue;
            };
            let lo = if armed(Canary::SyntaxDependencyMacroSpanShifted) {
                lo + 1
            } else {
                lo
            };
            if !files.contains_key(file) {
                files.insert(file.to_string(), read(file));
            }
            let Some(text) = files
                .get(file)
                .and_then(|content| content.as_deref())
                .and_then(|text| text.get(lo as usize..hi as usize))
            else {
                continue;
            };
            let module_path = record.def_path_string(record.u32(S::ChildModule, row));
            let module = module_path.split_once("::").map(|(_, rest)| rest).unwrap_or("");
            let child_name = record.str(record.u32(S::ChildName, row));
            if !seen.insert((record.krate().to_string(), module.to_string(), child_name.to_string())) {
                continue;
            }
            let definition: &str = if text.starts_with("macro_rules") && !text.contains("macro_export") {
                scratch.clear();
                scratch.push_str("#[macro_export]\n");
                scratch.push_str(text);
                &scratch
            } else {
                text
            };
            loaded += library.add_source_edition(record.krate(), module, definition, edition);
        }
    }
    loaded
}
