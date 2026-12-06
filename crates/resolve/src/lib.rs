use nanorust_export::schema::{self, DefKind, NONE};
use nanorust_export::{Def, Record, S, Universe, UniverseError};
use nanorust_sim_core::{Canary, armed};
use nanorust_syntax::Edition;
use nanorust_syntax::resolve::{Externs, Ns, Res};

pub const IMPLICIT_EXTERNS: [&str; 2] = ["std", "core"];

pub struct World<'a> {
    pub universe: Universe<'a>,
    externs: Vec<(String, Def)>,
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
    const NAMES: [(DefKind, &str); 19] = [
        (DefKind::Mod, "Mod"),
        (DefKind::Struct, "Struct"),
        (DefKind::Union, "Union"),
        (DefKind::Enum, "Enum"),
        (DefKind::Variant, "Variant"),
        (DefKind::Trait, "Trait"),
        (DefKind::TyAlias, "TyAlias"),
        (DefKind::ForeignTy, "ForeignTy"),
        (DefKind::TraitAlias, "TraitAlias"),
        (DefKind::AssocTy, "AssocTy"),
        (DefKind::TyParam, "TyParam"),
        (DefKind::Fn, "Fn"),
        (DefKind::Const, "Const"),
        (DefKind::ConstParam, "ConstParam"),
        (DefKind::Static, "Static"),
        (DefKind::AssocFn, "AssocFn"),
        (DefKind::AssocConst, "AssocConst"),
        (DefKind::Macro, "Macro"),
        (DefKind::ExternCrate, "ExternCrate"),
    ];
    NAMES
        .iter()
        .find(|(candidate, _)| *candidate as u8 == kind)
        .map(|(_, name)| *name)
        .unwrap_or("Other")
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
        let mut roots = Vec::new();
        for name in IMPLICIT_EXTERNS.iter().chain(externs) {
            if roots.iter().any(|(known, _)| known == name) {
                continue;
            }
            let Some(record) = universe.records.iter().position(|record| record.krate() == *name) else {
                continue;
            };
            if let Some(root) = universe.crate_root(record as u32) {
                roots.push((name.to_string(), root));
            }
        }
        let mut world = World {
            universe,
            externs: roots,
            prelude: None,
        };
        world.prelude = world
            .externs
            .iter()
            .find(|(name, _)| name == "std")
            .and_then(|(_, root)| world.public_child(*root, "prelude", schema::CHILD_NS_TYPE))
            .and_then(|prelude| world.public_child(prelude, prelude_module(edition), schema::CHILD_NS_TYPE));
        Ok(world)
    }

    pub fn has_prelude(&self) -> bool {
        self.prelude.is_some()
    }

    fn public_child(&self, module: Def, name: &str, namespaces: u8) -> Option<Def> {
        let module = self.universe.home(module);
        let record = &self.universe.records[module.record as usize];
        let row = record.child(module.def, name, namespaces)?;
        if record.u8(S::ChildFlags, row) & schema::CHILD_PUBLIC == 0 {
            return None;
        }
        let res = record.u32(S::ChildRes, row);
        if res == NONE {
            return None;
        }
        Some(self.universe.home(Def {
            record: module.record,
            def: res,
        }))
    }

    pub fn res(&self, def: Def) -> Res {
        let record = &self.universe.records[def.record as usize];
        Res::Extern(handle(def), kind_name(record, def.def), record.def_path_string(def.def))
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
        self.externs
            .iter()
            .find(|(known, _)| known == name)
            .map(|(_, root)| self.res(*root))
    }

    fn global(&self, name: &str) -> Option<Res> {
        let record = self.universe.records.iter().position(|record| record.krate() == name)?;
        self.universe.crate_root(record as u32).map(|root| self.res(root))
    }

    fn child(&self, parent: u64, name: &str, ns: Ns) -> Option<Res> {
        self.public_child(unhandle(parent), name, namespace(ns)).map(|def| self.res(def))
    }

    fn prelude(&self, name: &str, ns: Ns) -> Option<Res> {
        self.public_child(self.prelude?, name, namespace(ns)).map(|def| self.res(def))
    }
}
