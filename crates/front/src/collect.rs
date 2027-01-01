use crate::syn::Src;
use crate::ty::{K, Ty, Tys};
use crate::world::{ConstVal, DefKind, Field, NONE, StdInitKind, World};
use crate::{Error, R, unsupported};
use nanorust_ir::FastMap;
use nanorust_syntax::{N, T};

pub struct SourceFile {
    pub path: String,
    pub source: String,
    pub file: nanorust_syntax::File,
    pub raw_hash: u128,
}

impl SourceFile {
    pub fn src(&self) -> Src<'_> {
        Src {
            source: &self.source,
            tokens: &self.file.tokens,
            ast: &self.file.ast,
        }
    }
}

pub fn parse_paths_parallel(
    paths: &[std::path::PathBuf],
    edition: nanorust_syntax::Edition,
) -> std::collections::BTreeMap<std::path::PathBuf, SourceFile> {
    let mut out = std::collections::BTreeMap::new();
    if paths.is_empty() {
        return out;
    }
    let workers = crate::pool::workers_for(paths.len(), crate::pool::MIN_ITEMS_PER_WORKER_PARSE);
    if workers <= 1 {
        for path in paths {
            if let Ok(source) = std::fs::read_to_string(path) {
                let path_str = path.to_string_lossy().into_owned();
                if let Ok(sf) = crate::program::parse_edition(&path_str, source, edition) {
                    out.insert(path.clone(), sf);
                }
            }
        }
        return out;
    }
    let mut order: Vec<(usize, u64)> = paths
        .iter()
        .enumerate()
        .map(|(i, p)| (i, std::fs::metadata(p).map(|m| m.len()).unwrap_or(0)))
        .collect();
    order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut slots: Vec<Option<SourceFile>> = (0..paths.len()).map(|_| None).collect();
    let mut batches: Vec<Vec<(usize, SourceFile)>> = (0..workers).map(|_| Vec::new()).collect();
    crate::pool::run_workers_mut(&mut batches, |_, local| {
        loop {
            let pos = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if pos >= order.len() {
                break;
            }
            let idx = order[pos].0;
            let path = &paths[idx];
            if let Ok(source) = std::fs::read_to_string(path) {
                let path_str = path.to_string_lossy().into_owned();
                if let Ok(sf) = crate::program::parse_edition(&path_str, source, edition) {
                    local.push((idx, sf));
                }
            }
        }
    });
    for batch in batches {
        for (idx, sf) in batch {
            slots[idx] = Some(sf);
        }
    }
    for (idx, slot) in slots.into_iter().enumerate() {
        if let Some(sf) = slot {
            out.insert(paths[idx].clone(), sf);
        }
    }
    out
}

pub fn preload_crate_dir_parallel(
    root_path: &std::path::Path,
    edition: nanorust_syntax::Edition,
) -> std::collections::BTreeMap<std::path::PathBuf, SourceFile> {
    let mut paths: Vec<std::path::PathBuf> = Vec::new();
    if let Some(root_dir) = root_path.parent() {
        let mut stack = vec![root_dir.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            let mut dir_paths: Vec<std::path::PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
            dir_paths.sort();
            for p in dir_paths {
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().and_then(|e| e.to_str()) == Some("rs") {
                    paths.push(p);
                }
            }
        }
    }
    paths.sort();
    parse_paths_parallel(&paths, edition)
}

pub type CfgEntry = (String, Option<String>);

#[derive(Clone)]
pub struct GlobImport {
    pub file: u32,
    pub segments: Vec<u32>,
    pub(crate) private: bool,
}

pub type UsePath = (u32, Vec<u32>);

#[derive(Default)]
pub struct Items {
    pub files: Vec<SourceFile>,
    pub def_file: FastMap<u32, u32>,
    pub uses: std::collections::BTreeMap<(u32, u32), Vec<UsePath>>,
    pub use_count: usize,
    pub extern_aliases: FastMap<(u32, u32), u32>,
    pub globs: FastMap<u32, Vec<GlobImport>>,
    pub pub_uses: Vec<(u32, u32, u32, Vec<u32>)>,
    pub pub_globs: Vec<(u32, u32, Vec<u32>)>,
    pub params: FastMap<u32, Vec<u32>>,
    pub bodies: Vec<u32>,
    pub pending: Vec<(u32, u32)>,
    pub impl_counts: FastMap<u32, u32>,
    pub signature_errors: Vec<(u32, Error)>,
    pub prefixes: Vec<String>,
    pub keys: Vec<FastMap<u32, String>>,
    pub cfg: Option<Vec<CfgEntry>>,
    pub file_cfg: FastMap<u32, std::sync::Arc<[CfgEntry]>>,
    pub lazy_only: Option<std::collections::BTreeSet<String>>,
    pub referenced_idents: std::collections::BTreeSet<String>,
    pub skip_keys: bool,
    pub body_scopes: FastMap<u32, Vec<(u32, u32, bool)>>,
    pub body_item_defs: FastMap<(u32, u32), u32>,
    pub body_struct_names: std::collections::BTreeSet<(u32, u32)>,
    pub body_trait_scopes: FastMap<u32, (u32, u32)>,
    pub const_fn_items: FastMap<(u32, u32), u32>,
    pub body_uses: FastMap<u32, Vec<u32>>,
}

impl Items {
    pub fn use_paths(&self) -> impl Iterator<Item = (&(u32, u32), &UsePath)> {
        self.uses.iter().flat_map(|(key, paths)| paths.iter().map(move |path| (key, path)))
    }

    pub fn cfg_for(&self, file: u32) -> Option<&[CfgEntry]> {
        self.file_cfg.get(&file).map(|cfg| cfg.as_ref()).or(self.cfg.as_deref())
    }

    pub fn push_file(&mut self, file: SourceFile, prefix: String) -> u32 {
        let keys = if self.skip_keys {
            FastMap::default()
        } else {
            let mut found = Vec::new();
            nanorust_syntax::identity::items(&file.source, &file.file.tokens, &file.file.ast, &mut found);
            found
                .into_iter()
                .filter(|item| !item.key.is_empty())
                .map(|item| (item.node, item.key))
                .collect()
        };
        let index = self.files.len() as u32;
        self.files.push(file);
        self.prefixes.push(prefix);
        self.keys.push(keys);
        index
    }

    pub fn def_key(&self, world: &World, def: u32) -> Option<String> {
        let file = *self.def_file.get(&def)? as usize;
        let key = self.keys[file].get(&world.def_node[def as usize])?;
        Some(format!("{}{key}", self.prefixes[file]))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathRes {
    Def(u32),
    Prim(K),
    Param(u32),
    SelfTy,
    SelfValue,
    Module(u32),
}

pub struct Scope {
    pub module: u32,
    pub self_ty: Ty,
    pub item: u32,
}

pub fn segments(src: &Src, path: u32) -> crate::syn::SmallChildren {
    src.children_of_kind(path, N::PathSeg)
}

pub fn seg_name<'a>(src: &Src<'a>, seg: u32) -> &'a str {
    src.ident(src.lo(seg))
}

pub fn seg_generic_args(src: &Src, seg: u32) -> Option<u32> {
    src.first_child_of_kind(seg, N::GenericArgs)
}

pub fn global_root(world: &World, items: &Items, file: u32, module: u32, src: &Src, path: u32) -> Option<u32> {
    if src.tok(src.lo(path)) == T::Colon && items.files[file as usize].file.edition == Some(nanorust_syntax::Edition::E2015) {
        return Some(world.crate_root_of(module));
    }
    None
}

pub fn module_of(world: &World, mut def: u32) -> u32 {
    while def != NONE && !matches!(world.kind(def), DefKind::Mod | DefKind::Crate) {
        def = world.def_parent[def as usize];
    }
    def
}

pub fn lookup_in(world: &mut World, items: &Items, module: u32, name: u32, types: bool, depth: u32) -> Option<u32> {
    if depth == 0 {
        let gen_key = (
            items.use_count + items.extern_aliases.len(),
            items.globs.len(),
            world.types_ns.len() + world.values_ns.len(),
        );
        if world.ext.lookup_cache_gen != gen_key {
            world.ext.lookup_cache.clear();
            world.ext.lookup_cache_gen = gen_key;
        }
        if let Some(&cached) = world.ext.lookup_cache.get(&(module, name, types)) {
            return cached;
        }
        let res = lookup_local(world, items, module, name, types, 0).or_else(|| world.prelude_def_sym(name, types));
        world.ext.lookup_cache.insert((module, name, types), res);
        return res;
    }
    lookup_local(world, items, module, name, types, depth)
}

fn lookup_local(world: &mut World, items: &Items, module: u32, name: u32, types: bool, depth: u32) -> Option<u32> {
    let key = (module, name, types);
    if depth > 16 || world.ext.lookup_stack.contains(&key) {
        return None;
    }
    world.ext.lookup_stack.push(key);
    let mut visited = Vec::with_capacity(8);
    let result = lookup_local_visited(world, items, module, name, types, depth, &mut visited);
    world.ext.lookup_stack.pop();
    result
}

fn lookup_local_visited(
    world: &mut World,
    items: &Items,
    module: u32,
    name: u32,
    types: bool,
    depth: u32,
    visited: &mut Vec<u32>,
) -> Option<u32> {
    if depth > 16 || visited.contains(&module) {
        return None;
    }
    visited.push(module);
    let table = if types { &world.types_ns } else { &world.values_ns };
    if let Some(def) = table.get(&(module, name)) {
        return Some(*def);
    }
    if types && let Some(&krate) = items.extern_aliases.get(&(module, name)) {
        return extern_root(world, krate);
    }
    if let Some(paths) = items.uses.get(&(module, name)) {
        for (file, segs) in paths.iter().rev() {
            if let Some(found) = resolve_use_path(world, items, module, *file, segs, types, depth + 1) {
                return Some(found);
            }
        }
    }
    if let Some(globs) = items.globs.get(&module) {
        let mut scope = visited[0];
        while scope != NONE && scope != module {
            let parent = world.def_parent[scope as usize];
            if parent == scope {
                break;
            }
            scope = parent;
        }
        for glob in globs {
            if glob.private && scope != module {
                continue;
            }
            let src = items.files[glob.file as usize].src();
            let segs = &glob.segments;
            let scope = import_scope(world, items, glob.file, module, segs);
            if let Some(PathRes::Def(target) | PathRes::Module(target)) = resolve_module_path(world, items, scope, &src, segs, depth + 1) {
                let found = if matches!(world.kind(target), DefKind::Enum) {
                    world.load_adt(target);
                    world.def_variants[target as usize]
                        .iter()
                        .copied()
                        .find(|variant| world.def_name[*variant as usize] == name)
                } else if world.ext.def_src.contains_key(&target) {
                    let text = world.syms.str(name).to_string();
                    world.ext_child(target, &text, types).or_else(|| {
                        if world.crate_root_of(target) == world.crate_root_of(visited[0]) {
                            lookup_local_visited(world, items, target, name, types, depth + 1, visited)
                        } else {
                            None
                        }
                    })
                } else {
                    lookup_local_visited(world, items, target, name, types, depth + 1, visited)
                };
                if found.is_some() {
                    return found;
                }
            }
        }
    }
    None
}

fn extern_root(world: &mut World, krate: u32) -> Option<u32> {
    if let Some(&root) = world.workspace_crates.get(&krate) {
        return Some(root);
    }
    let name = world.syms.str(krate).to_string();
    world.path_def(&name)
}

fn import_scope(world: &World, items: &Items, file: u32, module: u32, segs: &[u32]) -> u32 {
    let source = &items.files[file as usize];
    if source.file.edition == Some(nanorust_syntax::Edition::E2015)
        && let Some(&first) = segs.first()
        && !matches!(seg_name(&source.src(), first), "self" | "super" | "crate")
    {
        return world.crate_root_of(module);
    }
    module
}

fn resolve_use_path(world: &mut World, items: &Items, module: u32, file: u32, segs: &[u32], types: bool, depth: u32) -> Option<u32> {
    let module = import_scope(world, items, file, module, segs);
    let src = &items.files[file as usize].src();
    if types
        && segs
            .last()
            .is_some_and(|&seg| matches!(seg_name(src, seg), "crate" | "self" | "super"))
    {
        return match resolve_module_path(world, items, module, src, segs, depth) {
            Some(PathRes::Def(def) | PathRes::Module(def)) => Some(def),
            _ => None,
        };
    }
    if let Some((last, prefix)) = segs.split_last() {
        let parent = if prefix.is_empty() {
            Some(PathRes::Module(module))
        } else {
            resolve_module_path(world, items, module, src, prefix, depth)
        };
        if let Some(PathRes::Module(parent) | PathRes::Def(parent)) = parent {
            let name = world.syms.intern(seg_name(src, *last));
            if let Some(found) = member(world, items, parent, name, types, depth) {
                return Some(found);
            }
            if types
                && prefix.is_empty()
                && let Some(&root) = world.workspace_crates.get(&name)
            {
                return Some(root);
            }
        }
    }
    extern_path(world, src, segs).filter(|&d| reexport_kind_matches_ns(world, d, types))
}

pub fn extern_path(world: &mut World, src: &Src, segs: &[u32]) -> Option<u32> {
    let first = seg_name(src, *segs.first()?);
    let known = matches!(first, "std" | "core" | "alloc") || world.ext.krates.contains(first);
    if !known || world.ext.recs.is_empty() {
        return None;
    }
    let path: Vec<&str> = segs.iter().map(|seg| seg_name(src, *seg)).collect();
    world.path_def(&path.join("::"))
}

pub fn member(world: &mut World, items: &Items, parent: u32, name: u32, types: bool, depth: u32) -> Option<u32> {
    if matches!(world.kind(parent), DefKind::Mod | DefKind::Crate) && world.ext.def_src.contains_key(&parent) {
        let text = world.syms.str(name).to_string();
        if let r @ Some(_) = world.ext_child(parent, &text, types) {
            return r;
        }
    }
    match world.kind(parent) {
        DefKind::Mod | DefKind::Crate => lookup_local(world, items, parent, name, types, depth),
        DefKind::Enum => {
            world.load_adt(parent);
            world.def_variants[parent as usize]
                .iter()
                .copied()
                .find(|variant| world.def_name[*variant as usize] == name)
        }
        _ => None,
    }
}

pub fn resolve_module_path(world: &mut World, items: &Items, module: u32, src: &Src, segs: &[u32], depth: u32) -> Option<PathRes> {
    let mut current: Option<u32> = None;
    let mut ok = true;
    for (index, seg) in segs.iter().enumerate() {
        let text = seg_name(src, *seg);
        let is_last = index + 1 == segs.len();
        let next = match (index, text) {
            (0, "crate") => Some(world.crate_root_of(module)),
            (0, "self") => Some(module),
            (_, "super") => {
                let base = current.unwrap_or(module);
                let parent = world.def_parent[base as usize];
                Some(module_of(world, parent))
            }
            _ => {
                let name = world.syms.intern(text);
                match current {
                    None => lookup_in(world, items, module, name, true, depth)
                        .or_else(|| {
                            if is_last {
                                lookup_in(world, items, module, name, false, depth)
                            } else {
                                None
                            }
                        })
                        .or_else(|| {
                            if !items.extern_aliases.is_empty()
                                && let Some(&krate) = items.extern_aliases.get(&(world.crate_root_of(module), name))
                            {
                                return extern_root(world, krate);
                            }
                            world.workspace_crates.get(&name).copied()
                        }),
                    Some(parent) => member(world, items, parent, name, true, depth).or_else(|| {
                        if is_last {
                            member(world, items, parent, name, false, depth)
                        } else {
                            None
                        }
                    }),
                }
            }
        };
        let Some(next) = next else {
            ok = false;
            break;
        };
        current = Some(next);
    }
    if ok && let Some(def) = current {
        return Some(PathRes::Def(def));
    }
    if segs.len() > 1
        && let Some(head) = world.syms.get(seg_name(src, segs[0]))
        && let Some(paths) = items.uses.get(&(module, head))
        && !world.types_ns.contains_key(&(module, head))
    {
        for (file, prefix) in paths.iter().rev() {
            let origin = items.files[*file as usize].src();
            if prefix.first().is_some_and(|&seg| seg_name(&origin, seg) == "std") {
                let names = prefix
                    .iter()
                    .map(|&seg| seg_name(&origin, seg))
                    .chain(segs[1..].iter().map(|&seg| seg_name(src, seg)));
                if let Some(def) = world.path_def(&names.collect::<Vec<_>>().join("::")) {
                    return Some(PathRes::Def(def));
                }
            }
        }
    }
    extern_path(world, src, segs).map(PathRes::Def)
}

fn tuple_constructor(src: &Src, node: u32) -> bool {
    if src.children(node).iter().any(|&child| src.kind(child) == N::TupleField) {
        return true;
    }
    let ident = if src.kind(node) == N::Variant {
        src.first_ident(node)
    } else {
        src.keyword_ident(node, T::KwStruct)
    };
    let Some(ident) = ident else { return false };
    let start = src
        .children(node)
        .into_iter()
        .find(|&child| src.kind(child) == N::Generics)
        .map_or(ident + 1, |generics| src.hi(generics));
    start + 1 < src.hi(node) && src.tok(start) == T::OpenParen && src.tok(start + 1) == T::CloseParen
}

fn collect_body_items(world: &mut World, items: &mut Items, file: u32, fn_node: u32, module: u32, enclosing_def: u32) -> Vec<u32> {
    let mut modules = Vec::new();
    collect_body_items_nested(world, items, (file, fn_node), module, enclosing_def, &[], &mut modules);
    modules
}

fn body_block(src: &Src, item_node: u32) -> Option<u32> {
    if src.kind(item_node) == N::ItemFn {
        return src.children(item_node).into_iter().find(|&c| src.kind(c) == N::Block);
    }
    let mut cur = src
        .children(item_node)
        .into_iter()
        .find(|&c| src.kind(c).category() == nanorust_syntax::Category::Expr)?;
    if src.kind(item_node) == N::ExprClosure {
        return Some(cur);
    }
    loop {
        match src.kind(cur) {
            N::Block => return Some(cur),
            N::ExprBlock | N::ExprConstBlock | N::ExprParen => {
                cur = *src.children(cur).first()?;
            }
            _ => return None,
        }
    }
}

fn collect_body_items_nested(
    world: &mut World,
    items: &mut Items,
    (file, fn_node): (u32, u32),
    module: u32,
    enclosing_def: u32,
    parent_scope: &[(u32, u32, bool)],
    modules: &mut Vec<u32>,
) {
    if !parent_scope.is_empty() {
        items.body_scopes.insert(enclosing_def, parent_scope.to_vec());
    }
    let found: Vec<(u32, N, Option<String>, u32)> = {
        let src = items.files[file as usize].src();
        let body = if matches!(src.kind(fn_node), N::ItemConst | N::ItemStatic) {
            src.children(fn_node)
                .into_iter()
                .find(|&child| src.kind(child).category() == nanorust_syntax::Category::Expr)
        } else {
            body_block(&src, fn_node)
        };
        let Some(body) = body else { return };
        let body_first = src.ast.first_descendant(body) as usize;
        if !src.ast.kind[body_first..body as usize].iter().any(|&k| {
            matches!(
                k,
                N::ItemStruct
                    | N::ItemEnum
                    | N::ItemUnion
                    | N::ItemTrait
                    | N::ItemImpl
                    | N::ItemFn
                    | N::ItemStatic
                    | N::ItemConst
                    | N::ItemType
                    | N::ItemExternBlock
                    | N::ItemMod
                    | N::ItemUse
            )
        }) {
            return;
        }
        let mut stack = Vec::with_capacity(64);
        stack.push((body, body));
        let mut out = Vec::new();
        while let Some((cur, block)) = stack.pop() {
            for child in src.children(cur) {
                let ck = src.kind(child);
                match ck {
                    N::ItemStruct
                    | N::ItemEnum
                    | N::ItemUnion
                    | N::ItemTrait
                    | N::ItemImpl
                    | N::ItemFn
                    | N::ItemStatic
                    | N::ItemConst
                    | N::ItemType
                    | N::ItemMod
                    | N::ItemExternBlock => {
                        if cfg_off(&src, items.cfg_for(file), child) {
                            continue;
                        }
                        let kw = match ck {
                            N::ItemStruct => Some(T::KwStruct),
                            N::ItemTrait => Some(T::KwTrait),
                            N::ItemEnum => Some(T::KwEnum),
                            N::ItemFn => Some(T::KwFn),
                            N::ItemStatic => Some(T::KwStatic),
                            N::ItemConst => Some(T::KwConst),
                            N::ItemType => Some(T::KwType),
                            N::ItemMod => Some(T::KwMod),
                            _ => None,
                        };
                        let name = if ck == N::ItemUnion {
                            union_name(&src, child)
                        } else {
                            kw.and_then(|k| src.keyword_ident(child, k)).map(|tok| src.ident(tok).to_string())
                        };
                        out.push((child, ck, name, block));
                    }
                    N::ItemUse => {
                        if !cfg_off(&src, items.cfg_for(file), child) {
                            out.push((child, ck, None, block));
                        }
                    }
                    N::ItemMacroRules | N::ItemMacro => {}
                    _ => {
                        stack.push((child, if ck == N::Block { child } else { block }));
                    }
                }
            }
        }
        out
    };
    let mut scope: Vec<(u32, u32, bool)> = parent_scope.to_vec();
    let mut collected_defs: Vec<u32> = Vec::new();
    let mut nested_fns: Vec<(u32, u32)> = Vec::new();
    let mut nested_statics: Vec<(u32, u32, u32)> = Vec::new();
    let mut body_uses: Vec<u32> = Vec::new();
    let mut const_blocks = FastMap::default();
    for (node, kind, name_opt, block) in found {
        match kind {
            N::ItemMod => {
                let Some(name) = name_opt else { continue };
                let sym = world.syms.intern(&name);
                let def = world.add_def(DefKind::Mod, sym, enclosing_def, node);
                items.def_file.insert(def, file);
                items.body_item_defs.insert((file, node), def);
                scope.push((sym, def, true));
                modules.push(node);
            }
            N::ItemStruct | N::ItemEnum | N::ItemUnion => {
                let Some(name_str) = name_opt else { continue };
                let name = world.syms.intern(&name_str);
                let def_kind = match kind {
                    N::ItemStruct => DefKind::Struct,
                    N::ItemEnum => DefKind::Enum,
                    _ => DefKind::Union,
                };
                let def = world.add_def(def_kind, name, enclosing_def, node);
                items.def_file.insert(def, file);
                if kind == N::ItemStruct {
                    items.body_struct_names.insert((file, name));
                    let src = items.files[file as usize].src();
                    let tuple_like = tuple_constructor(&src, node);
                    let unit = !src
                        .children(node)
                        .iter()
                        .any(|c| matches!(src.kind(*c), N::TupleField | N::NamedField))
                        && !src.has_token(node, T::OpenBrace, 64);
                    if tuple_like || unit {
                        world.def_ctor_fn.set(def, tuple_like);
                        scope.push((name, def, false));
                    }
                }
                if kind == N::ItemEnum {
                    let variants: Vec<(u32, String, bool)> = {
                        let src = items.files[file as usize].src();
                        src.children(node)
                            .into_iter()
                            .filter(|c| src.kind(*c) == N::Variant && !cfg_off(&src, items.cfg_for(file), *c))
                            .map(|v| {
                                let tok = src.first_ident(v).expect("variant name");
                                let tuple_like = tuple_constructor(&src, v);
                                (v, src.ident(tok).to_string(), tuple_like)
                            })
                            .collect()
                    };
                    for (vnode, vname, tuple_like) in variants {
                        let vsym = world.syms.intern(&vname);
                        let vdef = world.add_def(DefKind::Variant, vsym, def, vnode);
                        items.def_file.insert(vdef, file);
                        world.def_ctor_fn.set(vdef, tuple_like);
                        let vidx = world.def_variants[def as usize].len() as u32;
                        world.def_variants[def as usize].push(vdef);
                        world.def_variant_idx.insert(vdef, vidx);
                    }
                }
                items.body_item_defs.insert((file, node), def);
                scope.push((name, def, true));
                collected_defs.push(def);
                items.pending.push((def, file));
            }
            N::ItemFn => {
                let Some(name_str) = name_opt else { continue };
                let name = world.syms.intern(&name_str);
                let def = world.add_def(DefKind::Fn, name, enclosing_def, node);
                items.def_file.insert(def, file);
                items.body_item_defs.insert((file, node), def);
                items.const_fn_items.insert((file, node), def);
                scope.push((name, def, false));
                collected_defs.push(def);
                items.pending.push((def, file));
                items.bodies.push(def);
                nested_fns.push((node, def));
            }
            N::ItemStatic => {
                let Some(name_str) = name_opt else { continue };
                let name = world.syms.intern(&name_str);
                let def = world.add_def(DefKind::Static, name, enclosing_def, node);
                items.def_file.insert(def, file);
                items.body_item_defs.insert((file, node), def);
                scope.push((name, def, false));
                collected_defs.push(def);
                items.pending.push((def, file));
                nested_statics.push((node, def, name));
                if let Some(init_fn) = maybe_collect_lazylock_init(world, items, def, enclosing_def, file, node) {
                    collected_defs.push(init_fn);
                    nested_fns.push((world.def_node[init_fn as usize], init_fn));
                } else {
                    modules.extend(collect_static_callbacks(world, items, def, file, node));
                }
            }
            N::ItemImpl | N::ItemTrait => {
                let def = if kind == N::ItemTrait {
                    let Some(name) = name_opt else { continue };
                    let sym = world.syms.intern(&name);
                    let def = world.add_def(DefKind::Trait, sym, enclosing_def, node);
                    items.body_item_defs.insert((file, node), def);
                    let src = items.files[file as usize].src();
                    items.body_trait_scopes.insert(def, (src.ast.first_descendant(block), block));
                    scope.push((sym, def, true));
                    def
                } else {
                    let index = items.impl_counts.entry(module).or_default();
                    let sym = world.syms.intern(&format!("{{impl#{index}}}"));
                    std::ops::AddAssign::add_assign(index, 1);
                    let owner = if world.ext.def_src.contains_key(&enclosing_def) {
                        enclosing_def
                    } else {
                        module
                    };
                    world.add_def(DefKind::Impl, sym, owner, node)
                };
                items.def_file.insert(def, file);
                collected_defs.push(def);
                items.pending.push((def, file));
                let members: Vec<(u32, N, Option<String>)> = {
                    let src = items.files[file as usize].src();
                    src.children(node)
                        .into_iter()
                        .filter(|c| matches!(src.kind(*c), N::ItemFn | N::ItemConst | N::ItemType))
                        .filter(|c| !cfg_off(&src, items.cfg_for(file), *c))
                        .map(|c| {
                            let kw = match src.kind(c) {
                                N::ItemFn => T::KwFn,
                                N::ItemConst => T::KwConst,
                                _ => T::KwType,
                            };
                            (c, src.kind(c), src.keyword_ident(c, kw).map(|t| src.ident(t).to_string()))
                        })
                        .collect()
                };
                for (child, ck, cname) in members {
                    let Some(cname) = cname else { continue };
                    let msym = world.syms.intern(&cname);
                    let mk = match ck {
                        N::ItemFn => DefKind::AssocFn,
                        N::ItemConst => DefKind::AssocConst,
                        _ => DefKind::AssocTy,
                    };
                    let mdef = world.add_def(mk, msym, def, child);
                    items.def_file.insert(mdef, file);
                    std::sync::Arc::make_mut(&mut world.impl_items).insert((def, msym), mdef);
                    if kind == N::ItemTrait {
                        std::sync::Arc::make_mut(&mut world.trait_items).insert((def, msym), mdef);
                    }
                    collected_defs.push(mdef);
                    items.pending.push((mdef, file));
                    if ck == N::ItemFn && body_block(&items.files[file as usize].src(), child).is_some() {
                        items.bodies.push(mdef);
                        nested_fns.push((child, mdef));
                    }
                }
            }
            N::ItemConst => {
                let Some(name_str) = name_opt else { continue };
                let sym = world.syms.intern(&name_str);
                let def = world.add_def(DefKind::Const, sym, module, node);
                let src = items.files[file as usize].src();
                const_blocks.insert(def, src.first(block)..=block);
                items.def_file.insert(def, file);
                items.body_item_defs.insert((file, node), def);
                scope.push((sym, def, false));
                collected_defs.push(def);
                if src.ast.kind[src.first(node) as usize..node as usize].contains(&N::StmtItem) {
                    nested_fns.push((node, def));
                }
                items.pending.push((def, file));
            }
            N::ItemType => {
                let Some(name_str) = name_opt else { continue };
                let sym = world.syms.intern(&name_str);
                let def = world.add_def(DefKind::TyAlias, sym, module, node);
                items.def_file.insert(def, file);
                items.body_item_defs.insert((file, node), def);
                scope.push((sym, def, true));
                collected_defs.push(def);
                items.pending.push((def, file));
            }
            N::ItemExternBlock => {
                let members: Vec<(u32, N, Option<String>, Option<String>)> = {
                    let src = items.files[file as usize].src();
                    src.children(node)
                        .into_iter()
                        .filter(|child| matches!(src.kind(*child), N::ItemFn | N::ItemStatic))
                        .filter(|child| !cfg_off(&src, items.cfg_for(file), *child))
                        .map(|child| {
                            let ck = src.kind(child);
                            let kw = if ck == N::ItemFn { T::KwFn } else { T::KwStatic };
                            let cname = src.keyword_ident(child, kw).map(|token| src.ident(token).to_string());
                            let link_name = cname.as_deref().and_then(|n| link_symbol_name(&src, child, n));
                            (child, ck, cname, link_name)
                        })
                        .collect()
                };
                for (child, ck, cname, link_name) in members {
                    let Some(cname) = cname else { continue };
                    let sym = world.syms.intern(&cname);
                    let dk = if ck == N::ItemFn { DefKind::Fn } else { DefKind::Static };
                    let def = world.add_def(dk, sym, module, child);
                    items.def_file.insert(def, file);
                    items.body_item_defs.insert((file, child), def);
                    std::sync::Arc::make_mut(&mut world.foreign_defs).insert(def);
                    std::sync::Arc::make_mut(&mut world.extern_symbols).insert(def, link_name.unwrap_or(cname));
                    scope.push((sym, def, false));
                    collected_defs.push(def);
                    items.pending.push((def, file));
                }
            }
            N::ItemUse => {
                body_uses.push(node);
            }
            _ => {}
        }
    }
    if !scope.is_empty() {
        items.body_scopes.insert(enclosing_def, scope.clone());
        for &def in &collected_defs {
            let node = world.def_node[def as usize];
            let mut visible = scope.clone();
            visible.retain(|&(_, local, _)| const_blocks.get(&local).is_none_or(|range| range.contains(&node)));
            items.body_scopes.insert(def, visible);
        }
    }
    if !body_uses.is_empty() {
        for def in collected_defs {
            items.body_uses.insert(def, body_uses.clone());
        }
    }
    for (child, child_def) in nested_fns {
        let visible = items.body_scopes.remove(&child_def);
        let parent = visible.as_deref().unwrap_or(&scope);
        collect_body_items_nested(world, items, (file, child), module, child_def, parent, modules);
    }
    for (static_child, sdef, sym) in nested_statics {
        let mut child_scope = scope.clone();
        child_scope.push((sym, sdef, false));
        collect_body_items_nested(world, items, (file, static_child), module, sdef, &child_scope, modules);
    }
}

fn collect_initializer_items(world: &mut World, items: &mut Items, file: u32, item_node: u32, module: u32, def: u32) -> Vec<u32> {
    let mut modules = Vec::new();
    let mut scope = Vec::new();
    if world.kind(def) == DefKind::Static {
        let name = world.name(def).to_string();
        scope.push((world.syms.intern(&name), def, false));
    }
    collect_body_items_nested(world, items, (file, item_node), module, def, &scope, &mut modules);
    modules
}

fn add_child(world: &mut World, parent: u32, name: u32, def: u32, types: bool) {
    let table = if types {
        std::sync::Arc::make_mut(&mut world.types_ns)
    } else {
        std::sync::Arc::make_mut(&mut world.values_ns)
    };
    table.entry((parent, name)).or_insert(def);
}

pub(crate) fn key_item_name(key: &str) -> &str {
    let tail = key.rsplit_once("::").map_or(key, |(_, tail)| tail);
    let tail = tail.split_once(" #").map_or(tail, |(head, _)| head);
    let tail = tail.split_once(' ').map_or(tail, |(_, name)| name);
    let tail = tail.strip_prefix("r#").unwrap_or(tail);
    tail.split_once('#').map_or(tail, |(head, _)| head)
}

fn record_lazy_refs(items: &mut Items, file: u32) {
    let Some(ref only_set) = items.lazy_only else {
        return;
    };
    let prefix = items.prefixes[file as usize].clone();
    let mut matched_nodes = Vec::new();
    for (&node, key) in &items.keys[file as usize] {
        let full = format!("{prefix}{key}");
        if only_set.contains(&full) {
            matched_nodes.push(node);
        }
    }
    if matched_nodes.is_empty() {
        return;
    }
    let mut refs = Vec::new();
    {
        let src = items.files[file as usize].src();
        let impl_nodes: Vec<u32> = (0..src.ast.kind.len() as u32).filter(|&c| src.kind(c) == N::ItemImpl).collect();
        for node in matched_nodes {
            for tok in src.lo(node)..src.hi(node) {
                if src.tok(tok) == T::Ident {
                    refs.push(src.ident(tok).to_string());
                }
            }
            for &imp in &impl_nodes {
                if src.lo(imp) <= src.lo(node) && src.hi(node) <= src.hi(imp) {
                    let header_end = (src.lo(imp)..src.hi(imp))
                        .find(|&t| src.tok(t) == T::OpenBrace)
                        .unwrap_or(src.hi(imp));
                    for tok in src.lo(imp)..header_end {
                        if src.tok(tok) == T::Ident {
                            refs.push(src.ident(tok).to_string());
                        }
                    }
                }
            }
        }
    }
    for r in refs {
        items.referenced_idents.insert(r);
    }
    fn walk_use_tree(src: &Src, tree: u32, prefix: &mut Vec<String>, refs: &std::collections::BTreeSet<String>, extra: &mut Vec<String>) {
        let children = src.children(tree);
        let nested: Vec<u32> = children.iter().copied().filter(|c| src.kind(*c) == N::UseTree).collect();
        let path_node = children.iter().copied().find(|c| src.kind(*c) == N::Path);
        let saved = prefix.len();
        if let Some(path) = path_node {
            for seg in segments(src, path) {
                prefix.push(seg_name(src, seg).to_string());
            }
        }
        if !nested.is_empty() {
            for child in nested {
                walk_use_tree(src, child, prefix, refs, extra);
            }
        } else {
            let is_glob = (src.lo(tree)..src.hi(tree)).any(|tok| src.tok(tok) == T::Star);
            let alias = (src.lo(tree)..src.hi(tree))
                .position(|tok| src.tok(tok) == T::KwAs)
                .and_then(|pos| {
                    let t = src.lo(tree) + pos as u32 + 1;
                    (t < src.hi(tree) && src.tok(t) == T::Ident).then(|| src.ident(t))
                });
            let leaf = alias.or_else(|| prefix.last().map(String::as_str));
            if is_glob || leaf.is_some_and(|name| refs.contains(name)) {
                for seg in prefix.iter() {
                    if !refs.contains(seg) {
                        extra.push(seg.clone());
                    }
                }
            }
        }
        prefix.truncate(saved);
    }
    for _ in 0..2 {
        let mut extra = Vec::new();
        {
            let src = items.files[file as usize].src();
            let root = src.ast.root();
            let mut prefix = Vec::new();
            for child in src.children(root) {
                if src.kind(child) != N::ItemUse {
                    continue;
                }
                for tree in src.children(child) {
                    if src.kind(tree) == N::UseTree {
                        prefix.clear();
                        walk_use_tree(&src, tree, &mut prefix, &items.referenced_idents, &mut extra);
                    }
                }
            }
        }
        if extra.is_empty() {
            break;
        }
        for r in extra {
            items.referenced_idents.insert(r);
        }
    }
}

fn ensure_local_mods(world: &mut World) {
    if world.ext.local_mod_children.is_some() {
        return;
    }
    let Some(local) = world.ext.local_rec else {
        return;
    };
    let rec = world.ext.recs[local as usize];
    let krate = rec.krate();
    let mut map: nanorust_ir::FastMap<(u32, String), u32> = nanorust_ir::FastMap::default();
    let mut root_def = world.ext.local_root_def;
    for d in 0..rec.defs() as u32 {
        if rec.def_flags(d) & nanorust_export::schema::DEF_FOREIGN != 0 {
            continue;
        }
        let parent = rec.def_parent(d);
        if parent == NONE {
            if root_def.is_none()
                && (rec.def_kind(d) == nanorust_export::schema::DefKind::Mod as u8
                    || rec.str(rec.u32(nanorust_export::section::S::DefKrate, d as usize)) == krate)
            {
                root_def = Some(d);
            }
            continue;
        }
        if rec.def_kind(d) == nanorust_export::schema::DefKind::Mod as u8 {
            map.insert((parent, rec.def_segment(d).to_string()), d);
        }
    }
    world.ext.local_root_def = root_def;
    world.ext.local_mod_children = Some(std::sync::Arc::new(map));
}

fn link_exported_mod(world: &mut World, module: u32, def: u32, name: &str) -> bool {
    ensure_local_mods(world);
    let Some(local) = world.ext.local_rec else {
        return false;
    };
    let parent_rec = if module == 0 {
        world.ext.local_root_def
    } else {
        world.ext.def_src.get(&module).and_then(|&(r, d)| (r == local).then_some(d))
    };
    let Some(parent_rec) = parent_rec else {
        return false;
    };
    let Some(&mod_rec) = world
        .ext
        .local_mod_children
        .as_ref()
        .and_then(|map| map.get(&(parent_rec, name.to_string())))
    else {
        return false;
    };
    let rec = world.ext.recs[local as usize];
    let hash = rec.def_hash(mod_rec);
    world.ext.def_of_hash.insert(hash, def);
    world.ext.def_src.insert(def, (local, mod_rec));
    world.def_hash.insert(def, hash);
    true
}

pub fn collect(
    world: &mut World,
    items: &mut Items,
    file: u32,
    root: u32,
    module: u32,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
) -> R<()> {
    collect_in(world, items, file, root, module, &[], load)
}

fn effective_mod_parent(src_path: &str, inline_mods: &[String]) -> String {
    if inline_mods.is_empty() {
        return src_path.to_string();
    }
    let path = std::path::Path::new(src_path);
    let parent_dir = path.parent().unwrap_or_else(|| std::path::Path::new(""));
    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    let mut dir = if matches!(stem, "lib" | "main" | "mod" | "") {
        parent_dir.to_path_buf()
    } else {
        parent_dir.join(stem)
    };
    for seg in inline_mods {
        dir = dir.join(seg);
    }
    dir.join("mod.rs").to_string_lossy().into_owned()
}

fn load_mod_with_fallback(
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    load_parent: &str,
    load_name: &str,
    prefix: &str,
) -> Option<SourceFile> {
    if let Some(sf) = load(load_parent, load_name, prefix) {
        return Some(sf);
    }
    let p = std::path::Path::new(load_parent);
    let stem = p.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    if !matches!(stem, "lib" | "main" | "mod" | "") {
        let dir = p.parent().unwrap_or_else(|| std::path::Path::new(""));
        let sibling_parent = dir.join("mod.rs").to_string_lossy().into_owned();
        if let Some(sf) = load(&sibling_parent, load_name, prefix) {
            return Some(sf);
        }
    }
    None
}

fn collect_in(
    world: &mut World,
    items: &mut Items,
    file: u32,
    root: u32,
    module: u32,
    inline_mods: &[String],
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
) -> R<()> {
    if cfg_off(&items.files[file as usize].src(), items.cfg_for(file), root) {
        return Ok(());
    }
    record_lazy_refs(items, file);
    let mut item_nodes = {
        let src = items.files[file as usize].src();
        src.children(root)
    };
    let mut deferred_mods: Vec<(u32, u32, String, String, String)> = Vec::new();
    let mut cursor = 0;
    while let Some(&node) = item_nodes.get(cursor) {
        cursor += 1;
        let (kind, name_token, src_path) = {
            let src = items.files[file as usize].src();
            let kind = src.kind(node);
            let keyword = match kind {
                N::ItemFn => Some(T::KwFn),
                N::ItemStruct => Some(T::KwStruct),
                N::ItemEnum => Some(T::KwEnum),
                N::ItemUnion => None,
                N::ItemConst => Some(T::KwConst),
                N::ItemStatic => Some(T::KwStatic),
                N::ItemTrait => Some(T::KwTrait),
                N::ItemType => Some(T::KwType),
                N::ItemMod => Some(T::KwMod),
                _ => None,
            };
            let is_anon_const = kind == N::ItemConst
                && (src.lo(node)..src.hi(node))
                    .any(|t| src.tok(t) == T::KwConst && t + 1 < src.hi(node) && src.tok(t + 1) == T::KwUnderscore);
            let name = if is_anon_const {
                None
            } else if kind == N::ItemUnion {
                union_name(&src, node)
            } else {
                keyword
                    .and_then(|keyword| src.keyword_ident(node, keyword))
                    .map(|token| src.ident(token).to_string())
            };
            (kind, name, items.files[file as usize].path.clone())
        };
        if cfg_off(&items.files[file as usize].src(), items.cfg_for(file), node) {
            continue;
        }
        let name = name_token.as_deref().map(|text| world.syms.intern(text));
        match kind {
            N::ItemFn => {
                let name = name.ok_or(Error::Unsupported("fn without a name", node))?;
                let def = world.add_def(DefKind::Fn, name, module, node);
                items.def_file.insert(def, file);
                add_child(world, module, name, def, false);
                let src = items.files[file as usize].src();
                collect_lang_attr(world, &src, node, def, items.cfg_for(file));
                let raw_hash = items.files[file as usize].raw_hash;
                collect_kernel_attr(world, &src, node, def, raw_hash);
                if let Some(sym) = exported_symbol_name(&src, node, world.syms.str(name)) {
                    std::sync::Arc::make_mut(&mut world.extern_symbols).insert(def, sym);
                }
                items.pending.push((def, file));
                items.bodies.push(def);
                if world.crate_root_of(module) == 0 {
                    for local in collect_body_items(world, items, file, node, module, def) {
                        item_nodes.push(local);
                    }
                }
            }
            N::ItemExternBlock => {
                let members: Vec<(u32, N, Option<String>, Option<String>)> = {
                    let src = items.files[file as usize].src();
                    src.children(node)
                        .into_iter()
                        .filter(|child| matches!(src.kind(*child), N::ItemFn | N::ItemStatic))
                        .filter(|child| !cfg_off(&src, items.cfg_for(file), *child))
                        .map(|child| {
                            let ck = src.kind(child);
                            let kw = if ck == N::ItemFn { T::KwFn } else { T::KwStatic };
                            let cname = src.keyword_ident(child, kw).map(|token| src.ident(token).to_string());
                            let link_name = cname.as_deref().and_then(|n| link_symbol_name(&src, child, n));
                            (child, ck, cname, link_name)
                        })
                        .collect()
                };
                for (child, ck, cname, link_name) in members {
                    let Some(cname) = cname else { continue };
                    let sym = world.syms.intern(&cname);
                    let dk = if ck == N::ItemFn { DefKind::Fn } else { DefKind::Static };
                    let def = world.add_def(dk, sym, module, child);
                    items.def_file.insert(def, file);
                    add_child(world, module, sym, def, false);
                    std::sync::Arc::make_mut(&mut world.foreign_defs).insert(def);
                    std::sync::Arc::make_mut(&mut world.extern_symbols).insert(def, link_name.unwrap_or(cname));
                    items.pending.push((def, file));
                }
            }
            N::ItemStruct | N::ItemEnum | N::ItemUnion | N::ItemTrait | N::ItemType => {
                let Some(name) = name else { continue };
                let def_kind = match kind {
                    N::ItemStruct => DefKind::Struct,
                    N::ItemEnum => DefKind::Enum,
                    N::ItemUnion => DefKind::Union,
                    N::ItemTrait => DefKind::Trait,
                    _ => DefKind::TyAlias,
                };
                let def = world.add_def(def_kind, name, module, node);
                items.def_file.insert(def, file);
                add_child(world, module, name, def, true);
                {
                    let src = items.files[file as usize].src();
                    collect_lang_attr(world, &src, node, def, items.cfg_for(file));
                }
                if kind == N::ItemStruct {
                    let src = items.files[file as usize].src();
                    let tuple_like = tuple_constructor(&src, node);
                    let unit = !src
                        .children(node)
                        .iter()
                        .any(|child| matches!(src.kind(*child), N::TupleField | N::NamedField))
                        && !src.has_token(node, T::OpenBrace, 64);
                    if tuple_like || unit {
                        world.def_ctor_fn.set(def, tuple_like);
                        add_child(world, module, name, def, false);
                    }
                }
                if kind == N::ItemTrait {
                    let members: Vec<(u32, N, Option<String>, bool)> = {
                        let src = items.files[file as usize].src();
                        src.children(node)
                            .into_iter()
                            .filter(|child| matches!(src.kind(*child), N::ItemFn | N::ItemType | N::ItemConst))
                            .filter(|child| !cfg_off(&src, items.cfg_for(file), *child))
                            .map(|child| {
                                let ck = src.kind(child);
                                let kw = match ck {
                                    N::ItemFn => T::KwFn,
                                    N::ItemType => T::KwType,
                                    _ => T::KwConst,
                                };
                                let has_body =
                                    ck == N::ItemFn && src.children(child).iter().any(|&c| matches!(src.kind(c), N::Block | N::ExprBlock));
                                (
                                    child,
                                    ck,
                                    src.keyword_ident(child, kw).map(|token| src.ident(token).to_string()),
                                    has_body,
                                )
                            })
                            .collect()
                    };
                    for (child, ck, child_name, has_body) in members {
                        let Some(child_name) = child_name else { continue };
                        let sym = world.syms.intern(&child_name);
                        let mk = match ck {
                            N::ItemFn => DefKind::AssocFn,
                            N::ItemType => DefKind::AssocTy,
                            _ => DefKind::AssocConst,
                        };
                        let member_def = world.add_def(mk, sym, def, child);
                        items.def_file.insert(member_def, file);
                        {
                            let src = items.files[file as usize].src();
                            collect_lang_attr(world, &src, child, member_def, items.cfg_for(file));
                        }
                        std::sync::Arc::make_mut(&mut world.impl_items).insert((def, sym), member_def);
                        std::sync::Arc::make_mut(&mut world.trait_items).insert((def, sym), member_def);
                        items.pending.push((member_def, file));
                        if has_body {
                            items.bodies.push(member_def);
                            if world.crate_root_of(module) == 0 {
                                for local in collect_body_items(world, items, file, child, module, member_def) {
                                    item_nodes.push(local);
                                }
                            }
                        }
                    }
                }
                if kind == N::ItemEnum {
                    let variants: Vec<(u32, String, bool)> = {
                        let src = items.files[file as usize].src();
                        src.children(node)
                            .into_iter()
                            .filter(|child| src.kind(*child) == N::Variant && !cfg_off(&src, items.cfg_for(file), *child))
                            .map(|variant| {
                                let token = src.first_ident(variant).expect("variant name");
                                let tuple_like = tuple_constructor(&src, variant);
                                (variant, src.ident(token).to_string(), tuple_like)
                            })
                            .collect()
                    };
                    for (variant_node, variant_name, tuple_like) in variants {
                        let sym = world.syms.intern(&variant_name);
                        let variant = world.add_def(DefKind::Variant, sym, def, variant_node);
                        items.def_file.insert(variant, file);
                        {
                            let src = items.files[file as usize].src();
                            collect_lang_attr(world, &src, variant_node, variant, items.cfg_for(file));
                        }
                        world.def_ctor_fn.set(variant, tuple_like);
                        world.def_variants[def as usize].push(variant);
                    }
                }
                items.pending.push((def, file));
            }
            N::ItemConst | N::ItemStatic => {
                let Some(name) = name else {
                    if kind == N::ItemConst && body_block(&items.files[file as usize].src(), node).is_some() {
                        let anon = world.syms.intern(&format!("{{constant#{node}}}"));
                        let def = world.add_def(DefKind::Const, anon, module, node);
                        items.def_file.insert(def, file);
                        for local in collect_initializer_items(world, items, file, node, module, def) {
                            item_nodes.push(local);
                        }
                    }
                    continue;
                };
                let def = world.add_def(
                    if kind == N::ItemConst { DefKind::Const } else { DefKind::Static },
                    name,
                    module,
                    node,
                );
                items.def_file.insert(def, file);
                add_child(world, module, name, def, false);
                {
                    let src = items.files[file as usize].src();
                    collect_lang_attr(world, &src, node, def, items.cfg_for(file));
                }
                items.pending.push((def, file));
                if kind == N::ItemStatic
                    && let Some(init) = maybe_collect_lazylock_init(world, items, def, module, file, node)
                {
                    let closure = world.def_node[init as usize];
                    for local in collect_body_items(world, items, file, closure, module, init) {
                        item_nodes.push(local);
                    }
                } else {
                    for local in collect_static_callbacks(world, items, def, file, node) {
                        item_nodes.push(local);
                    }
                }
                for local in collect_initializer_items(world, items, file, node, module, def) {
                    item_nodes.push(local);
                }
            }
            N::ItemMod => {
                let name = name.ok_or(Error::Unsupported("module without a name", node))?;
                let local = items.body_item_defs.get(&(file, node)).copied();
                let def = local.unwrap_or_else(|| {
                    let def = world.add_def(DefKind::Mod, name, module, node);
                    items.def_file.insert(def, file);
                    add_child(world, module, name, def, true);
                    def
                });
                let inline = items.files[file as usize].src().has_token(node, T::OpenBrace, 1 << 20);
                if inline {
                    let mod_seg = {
                        let src = items.files[file as usize].src();
                        let mut path_attr = None;
                        for child in src.children(node) {
                            if src.kind(child) == N::Attr
                                && let Some(rel) = attr_string_value(&src, child, "path")
                            {
                                path_attr = Some(rel);
                                break;
                            }
                        }
                        path_attr.unwrap_or_else(|| world.syms.str(name).to_string())
                    };
                    let mut next_inline = inline_mods.to_vec();
                    next_inline.push(mod_seg);
                    collect_in(world, items, file, node, def, &next_inline, load)?;
                } else {
                    let text = world.syms.str(name).to_string();
                    let effective_parent = effective_mod_parent(&src_path, inline_mods);
                    let (load_parent, load_name) = {
                        let src = items.files[file as usize].src();
                        mod_load_target(&src, node, &effective_parent, &text, items.cfg_for(file))
                    };
                    let declared = match items.keys[file as usize].get(&node) {
                        Some(key) => key.clone(),
                        None => format!("mod {text}"),
                    };
                    let prefix = format!("{}{declared}::", items.prefixes[file as usize]);
                    let on_target = local.is_some()
                        || items
                            .lazy_only
                            .as_ref()
                            .is_none_or(|only_set| only_set.iter().any(|k| k.starts_with(&prefix)));
                    if on_target {
                        let Some(loaded) = load_mod_with_fallback(load, &load_parent, &load_name, &prefix) else {
                            return unsupported("module file not found", node);
                        };
                        let loaded = ensure_loaded_expanded(loaded, items, world.overflow_checks);
                        let root = loaded.file.ast.root();
                        let index = items.push_file(loaded, prefix);
                        collect_in(world, items, index, root, def, &[], load)?;
                    } else {
                        deferred_mods.push((node, def, load_parent, load_name, prefix));
                    }
                }
            }
            N::ItemExternCrate => collect_extern_alias(world, items, file, node, module),
            N::ItemUse => collect_use(world, items, file, node, module),
            N::ItemImpl => {
                let index = items.impl_counts.entry(module).or_default();
                let sym = world.syms.intern(&format!("{{impl#{index}}}"));
                *index += 1;
                let def = world.add_def(DefKind::Impl, sym, module, node);
                items.def_file.insert(def, file);
                items.pending.push((def, file));
                let members: Vec<(u32, N, Option<String>)> = {
                    let src = items.files[file as usize].src();
                    src.children(node)
                        .into_iter()
                        .filter(|child| matches!(src.kind(*child), N::ItemFn | N::ItemConst | N::ItemType))
                        .filter(|child| !cfg_off(&src, items.cfg_for(file), *child))
                        .map(|child| {
                            let keyword = match src.kind(child) {
                                N::ItemFn => T::KwFn,
                                N::ItemConst => T::KwConst,
                                _ => T::KwType,
                            };
                            (
                                child,
                                src.kind(child),
                                src.keyword_ident(child, keyword).map(|token| src.ident(token).to_string()),
                            )
                        })
                        .collect()
                };
                for (child, child_kind, child_name) in members {
                    let Some(child_name) = child_name else { continue };
                    let sym = world.syms.intern(&child_name);
                    let member_kind = match child_kind {
                        N::ItemFn => DefKind::AssocFn,
                        N::ItemConst => DefKind::AssocConst,
                        _ => DefKind::AssocTy,
                    };
                    let member_def = world.add_def(member_kind, sym, def, child);
                    items.def_file.insert(member_def, file);
                    {
                        let src = items.files[file as usize].src();
                        collect_lang_attr(world, &src, child, member_def, items.cfg_for(file));
                    }
                    std::sync::Arc::make_mut(&mut world.impl_items).insert((def, sym), member_def);
                    items.pending.push((member_def, file));
                    if member_kind == DefKind::AssocFn {
                        items.bodies.push(member_def);
                        if world.crate_root_of(module) == 0 {
                            for local in collect_body_items(world, items, file, child, module, member_def) {
                                item_nodes.push(local);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let prune_mods = deferred_mods.len() > 32;
    for (node, def, src_path, text, prefix) in deferred_mods {
        if prune_mods && !items.referenced_idents.contains(&text) && link_exported_mod(world, module, def, &text) {
            continue;
        }
        let Some(loaded) = load_mod_with_fallback(load, &src_path, &text, &prefix) else {
            return unsupported("module file not found", node);
        };
        let loaded = ensure_loaded_expanded(loaded, items, world.overflow_checks);
        let mod_root = loaded.file.ast.root();
        let index = items.push_file(loaded, prefix);
        collect_in(world, items, index, mod_root, def, &[], load)?;
    }
    Ok(())
}

fn ensure_loaded_expanded(mut loaded: SourceFile, items: &Items, overflow_checks: bool) -> SourceFile {
    if items.lazy_only.is_some()
        || crate::program::take_source_expanded(&loaded.source, overflow_checks, items.cfg.as_ref().map_or(0, Vec::len))
    {
        return loaded;
    }
    let edition = loaded.file.edition.unwrap_or(nanorust_syntax::Edition::E2024);
    let has_cfg = loaded.source.contains("#[cfg(");
    let tok_len = loaded.file.tokens.kind.len();
    let needs_macro = loaded.file.ast.kind.iter().enumerate().any(|(ni, k)| match *k {
        N::ExprMac | N::StmtMac | N::ItemMacCall => true,
        N::StmtLet | N::Param | N::ClosureParam => {
            let lo = loaded.file.ast.lo[ni] as usize;
            lo < tok_len && loaded.file.tokens.kind[lo] == T::Pound
        }
        N::ExprCall | N::ExprMethod if has_cfg => {
            let lo = loaded.file.ast.lo[ni] as usize;
            let hi = loaded.file.ast.hi[ni] as usize;
            lo < hi && hi <= tok_len && loaded.file.tokens.kind[lo..hi].contains(&T::Pound)
        }
        _ => false,
    });
    if needs_macro {
        let path = loaded.path.clone();
        let (next_src, next_file) =
            crate::macros::expand_parsed(loaded.source, loaded.file, &path, edition, overflow_checks, items.cfg.as_deref());
        loaded.source = next_src;
        loaded.file = next_file;
    }
    if (loaded.source.contains("#[derive") || loaded.source.contains("derive("))
        && let Some(derived) = crate::derive::synthesize(&loaded.source, &loaded.file, items.cfg.as_deref())
    {
        let mut reparsed = nanorust_syntax::File::default();
        if reparsed.parse(&derived, edition).is_none() {
            loaded.source = derived;
            loaded.file = reparsed;
        }
    }
    loaded
}

pub fn cfg_off(src: &Src, cfg: Option<&[(String, Option<String>)]>, node: u32) -> bool {
    let test_enabled = cfg.is_some_and(|list| list.iter().any(|(k, v)| k == "test" && v.is_none()));
    for child in src.children(node) {
        if !matches!(src.kind(child), N::Attr | N::InnerAttr) {
            continue;
        }
        let lo = src.lo(child);
        let hi = src.hi(child);
        let Some(at) = (lo..hi).find(|token| src.tok(*token) == T::Ident) else {
            continue;
        };
        if !test_enabled && src.kind(child) == N::Attr && src.text(at) == "test" && (at + 1 >= hi || src.tok(at + 1) == T::CloseBracket) {
            return true;
        }
        if src.text(at) != "cfg" || at + 1 >= hi || src.tok(at + 1) != T::OpenParen {
            continue;
        }
        let Some(close) = matching(src, at + 1, hi) else { continue };
        let value = match cfg {
            Some(cfg) => cfg_value(src, at + 2, close, cfg).map(|(value, _)| value),
            None => {
                let words: Vec<&str> = (at + 2..close)
                    .filter(|token| src.tok(*token) == T::Ident)
                    .map(|token| src.text(token))
                    .collect();
                Some(!(words.contains(&"test") && !words.contains(&"not")))
            }
        };
        if value == Some(false) {
            return true;
        }
    }
    false
}

fn attr_string_value(src: &Src, attr: u32, key: &str) -> Option<String> {
    let lo = src.lo(attr);
    let hi = src.hi(attr);
    for t in lo..hi {
        if src.tok(t) == T::Ident
            && src.text(t) == key
            && t + 2 < hi
            && src.tok(t + 1) == T::Eq
            && matches!(src.tok(t + 2), T::Str | T::RawStr)
        {
            return nanorust_syntax::builtin::unescape(src.text(t + 2));
        }
    }
    None
}

fn attr_has_ident(src: &Src, attr: u32, ident: &str) -> bool {
    let lo = src.lo(attr);
    let hi = src.hi(attr);
    (lo..hi).any(|t| src.tok(t) == T::Ident && src.text(t) == ident)
}

fn exported_symbol_name(src: &Src, node: u32, rust_name: &str) -> Option<String> {
    for child in src.children(node) {
        if src.kind(child) != N::Attr {
            continue;
        }
        if let Some(name) = attr_string_value(src, child, "export_name") {
            return Some(name);
        }
        if attr_has_ident(src, child, "no_mangle") {
            return Some(rust_name.to_string());
        }
    }
    None
}

fn cfg_attr_string_value(src: &Src, attr: u32, key: &str, cfg: Option<&[(String, Option<String>)]>) -> Option<String> {
    let lo = src.lo(attr);
    let hi = src.hi(attr);
    let at = (lo..hi).find(|&t| src.tok(t) == T::Ident)?;
    if src.text(at) != "cfg_attr" || at + 1 >= hi || src.tok(at + 1) != T::OpenParen {
        return None;
    }
    let close = matching(src, at + 1, hi)?;
    let (active, after) = cfg_value(src, at + 2, close, cfg?)?;
    if !active || after >= close || src.tok(after) != T::Comma {
        return None;
    }
    for t in (after + 1)..close {
        if src.tok(t) == T::Ident
            && src.text(t) == key
            && t + 2 < close
            && src.tok(t + 1) == T::Eq
            && matches!(src.tok(t + 2), T::Str | T::RawStr)
        {
            return nanorust_syntax::builtin::unescape(src.text(t + 2));
        }
    }
    None
}

fn kernel_attr_name(src: &Src, attr: u32) -> Option<String> {
    let lo = src.lo(attr);
    let hi = src.hi(attr);
    let mut t = lo;
    while t + 5 < hi {
        if src.tok(t) == T::Ident
            && src.text(t) == "nanorust"
            && src.tok(t + 1) == T::Colon
            && src.tok(t + 2) == T::Colon
            && src.tok(t + 3) == T::Ident
            && src.text(t + 3) == "kernel"
            && src.tok(t + 4) == T::Eq
            && matches!(src.tok(t + 5), T::Str | T::RawStr)
        {
            return nanorust_syntax::builtin::unescape(src.text(t + 5));
        }
        t += 1;
    }
    None
}

fn collect_kernel_attr(world: &mut World, src: &Src, node: u32, def: u32, raw_hash: u128) {
    for child in src.children(node) {
        if src.kind(child) != N::Attr {
            continue;
        }
        let Some(name) = kernel_attr_name(src, child) else {
            continue;
        };
        if let Some(kernel) = nanorust_ir::Kernel::declared(&name, raw_hash) {
            std::sync::Arc::make_mut(&mut world.kernel_defs).insert(def, kernel);
        } else {
            let path = world.path(def);
            eprintln!(
                "nanorust: warning: `{path}` declares kernel {name}, but its source is not the kernel crate this compiler was built with; compiling it as ordinary code"
            );
        }
    }
}

fn collect_lang_attr(world: &mut World, src: &Src, node: u32, def: u32, cfg: Option<&[(String, Option<String>)]>) {
    for child in src.children(node) {
        if src.kind(child) != N::Attr {
            continue;
        }
        if let Some(lang) = attr_string_value(src, child, "lang").or_else(|| cfg_attr_string_value(src, child, "lang", cfg)) {
            std::sync::Arc::make_mut(&mut world.lang_items).entry(lang).or_insert(def);
        }
        if attr_has_ident(src, child, "track_caller") {
            std::sync::Arc::make_mut(&mut world.track_caller_defs).insert(def);
        }
    }
}

pub(crate) fn mod_path_attr(src: &Src, node: u32, cfg: Option<&[(String, Option<String>)]>) -> Option<String> {
    src.children(node)
        .into_iter()
        .filter(|&child| src.kind(child) == N::Attr)
        .find_map(|child| attr_string_value(src, child, "path").or_else(|| cfg_attr_string_value(src, child, "path", cfg)))
}

fn mod_load_target(src: &Src, node: u32, src_path: &str, name: &str, cfg: Option<&[(String, Option<String>)]>) -> (String, String) {
    if let Some(rel) = mod_path_attr(src, node, cfg) {
        let parent_dir = std::path::Path::new(src_path).parent().unwrap_or_else(|| std::path::Path::new(""));
        let joined = parent_dir.join(&rel);
        if rel.ends_with(".rs")
            && let Some(stem) = joined.file_stem().and_then(|s| s.to_str())
        {
            let target_dir = joined.parent().unwrap_or_else(|| std::path::Path::new(""));
            return (target_dir.join("mod.rs").to_string_lossy().into_owned(), stem.to_string());
        } else if !rel.is_empty() {
            return (joined.join("mod.rs").to_string_lossy().into_owned(), "mod".to_string());
        }
    }
    (src_path.to_string(), name.to_string())
}

fn link_symbol_name(src: &Src, node: u32, rust_name: &str) -> Option<String> {
    for child in src.children(node) {
        if src.kind(child) != N::Attr {
            continue;
        }
        if let Some(name) = attr_string_value(src, child, "link_name") {
            return Some(name);
        }
    }
    Some(rust_name.to_string())
}

fn matching(src: &Src, open: u32, end: u32) -> Option<u32> {
    let mut depth = 0u32;
    for at in open..end {
        let kind = src.tok(at);
        if kind.is_open() {
            depth += 1;
        } else if kind.is_close() {
            depth -= 1;
            if depth == 0 {
                return Some(at);
            }
        }
    }
    None
}

fn cfg_value(src: &Src, at: u32, end: u32, cfg: &[(String, Option<String>)]) -> Option<(bool, u32)> {
    if at >= end {
        return None;
    }
    if src.tok(at) == T::KwTrue {
        return Some((true, at + 1));
    }
    if src.tok(at) == T::KwFalse {
        return Some((false, at + 1));
    }
    if src.tok(at) != T::Ident {
        return None;
    }
    let name = src.text(at);
    let next = at + 1;
    if next < end && src.tok(next) == T::OpenParen && matches!(name, "all" | "any" | "not") {
        let close = matching(src, next, end)?;
        let mut values = Vec::new();
        let mut inner = next + 1;
        while inner < close {
            let (value, after) = cfg_value(src, inner, close, cfg)?;
            values.push(value);
            inner = after;
            if inner < close && src.tok(inner) == T::Comma {
                inner += 1;
            }
        }
        let value = match name {
            "all" => values.iter().all(|value| *value),
            "any" => values.iter().any(|value| *value),
            _ => !*values.first()?,
        };
        return Some((value, close + 1));
    }
    if next + 1 < end && src.tok(next) == T::Eq {
        let literal = src.text(next + 1).trim_matches('"');
        let value = cfg.iter().any(|(key, value)| key == name && value.as_deref() == Some(literal));
        return Some((value, next + 2));
    }
    Some((cfg.iter().any(|(key, value)| key == name && value.is_none()), next))
}

fn collect_extern_alias(world: &mut World, items: &mut Items, file: u32, node: u32, module: u32) {
    let src = items.files[file as usize].src();
    if let Some(krate) = src.keyword_ident(node, T::KwCrate)
        && let Some(alias) = src.keyword_ident(node, T::KwAs)
    {
        let name = world.syms.intern(src.ident(krate));
        let binding = world.syms.intern(src.ident(alias));
        items.extern_aliases.insert((module, binding), name);
    }
    if let Some((alias_sym, tdef)) = extern_binding(world, &src, node, module) {
        if module == world.crate_root_of(module) {
            std::sync::Arc::make_mut(&mut world.workspace_crates)
                .entry(alias_sym)
                .or_insert(tdef);
        }
        add_child(world, module, alias_sym, tdef, true);
    }
}

pub(crate) fn extern_binding(world: &mut World, src: &Src, node: u32, module: u32) -> Option<(u32, u32)> {
    let lo = src.lo(node);
    let hi = src.hi(node);
    let crate_tok = (lo..hi).find(|&t| src.tok(t) == T::KwCrate)?;
    let name_tok = crate_tok + 1;
    if name_tok >= hi {
        return None;
    }
    let orig_name = if src.tok(name_tok) == T::KwSelfValue {
        "self".to_string()
    } else if src.tok(name_tok).is_ident_like() {
        src.ident(name_tok).to_string()
    } else {
        return None;
    };
    let alias_name = if name_tok + 2 < hi && src.tok(name_tok + 1) == T::KwAs {
        let at = name_tok + 2;
        if src.tok(at) == T::KwUnderscore {
            return None;
        }
        if src.tok(at).is_ident_like() {
            src.ident(at).to_string()
        } else {
            return None;
        }
    } else {
        orig_name.clone()
    };
    let alias_sym = world.syms.intern(&alias_name);
    let target_def = if orig_name == "self" {
        Some(world.crate_root_of(module))
    } else {
        let orig_sym = world.syms.intern(&orig_name);
        if let Some(&ws_def) = world.workspace_crates.get(&orig_sym) {
            Some(ws_def)
        } else {
            let found = world
                .ext
                .recs
                .iter()
                .enumerate()
                .find(|(_, rec)| rec.krate() == orig_name.as_str())
                .and_then(|(rec_id, _)| {
                    world
                        .ext
                        .universe
                        .as_ref()
                        .and_then(|u| u.crate_root(rec_id as u32))
                        .map(|d| (rec_id as u16, d.def))
                });
            found.and_then(|(rec_id, root_row)| world.def_for_rec_def(rec_id, root_row))
        }
    };
    Some((alias_sym, target_def?))
}

fn collect_use(world: &mut World, items: &mut Items, file: u32, node: u32, module: u32) {
    let mut stack: Vec<(u32, Vec<u32>)> = Vec::new();
    let src = items.files[file as usize].src();
    let mut is_pub = false;
    let mut private = true;
    for child in src.children(node) {
        if src.kind(child) == N::Vis && src.tok(src.lo(child)) == T::KwPub {
            private = false;
            is_pub = src.hi(child) == src.lo(child) + 1;
        }
        if src.kind(child) == N::UseTree {
            stack.push((child, Vec::new()));
        }
    }
    let mut leaves: Vec<(String, Vec<u32>, bool)> = Vec::new();
    while let Some((tree, prefix)) = stack.pop() {
        let children = src.children(tree);
        let path = children.iter().copied().find(|child| src.kind(*child) == N::Path);
        let nested: Vec<u32> = children.iter().copied().filter(|child| src.kind(*child) == N::UseTree).collect();
        let hi = src.hi(tree);
        let mut full = prefix.clone();
        if let Some(path) = path {
            full.extend(segments(&src, path));
        }
        let glob = hi > 0 && src.tok(hi - 1) == T::Star;
        if !nested.is_empty() || (hi > 0 && src.tok(hi - 1) == T::CloseBrace) {
            for inner in nested {
                stack.push((inner, full.clone()));
            }
            continue;
        }
        if glob {
            leaves.push((String::new(), full, true));
            continue;
        }
        if full.is_empty() {
            continue;
        }
        let last = *full.last().expect("use path segment");
        let mut alias = seg_name(&src, last).to_string();
        if alias == "self" && full.len() > 1 {
            full.pop();
            let Some(parent) = full.last() else { continue };
            alias = seg_name(&src, *parent).to_string();
        }
        if hi >= 2 && src.tok(hi - 2) == T::KwAs {
            alias = src.ident(hi - 1).to_string();
        }
        leaves.push((alias, full, false));
    }
    for (alias, segs, glob) in leaves {
        if glob {
            if is_pub {
                items.pub_globs.push((module, file, segs.clone()));
            }
            items.globs.entry(module).or_default().push(GlobImport {
                file,
                segments: segs,
                private,
            });
        } else {
            let sym = if alias == "_" {
                world.syms.intern(&format!("__anon_use_{}", items.use_count))
            } else {
                world.syms.intern(&alias)
            };
            if is_pub && alias != "_" {
                items.pub_uses.push((module, sym, file, segs.clone()));
            }
            items.uses.entry((module, sym)).or_default().push((file, segs));
            items.use_count += 1;
        }
    }
}

fn reexport_kind_matches_ns(world: &World, def: u32, types: bool) -> bool {
    let kind = world.kind(def);
    if types {
        matches!(
            kind,
            DefKind::Mod
                | DefKind::Crate
                | DefKind::Struct
                | DefKind::Enum
                | DefKind::Union
                | DefKind::Trait
                | DefKind::TyAlias
                | DefKind::Foreign
                | DefKind::Opaque
        )
    } else {
        matches!(kind, DefKind::Fn | DefKind::Const | DefKind::Static | DefKind::Variant)
            || (kind == DefKind::Struct && (world.def_ctor_fn.contains(def) || world.def_fields[def as usize].is_empty()))
    }
}

pub fn materialize_pub_reexports(world: &mut World, items: &Items, local_defs_end: u32) {
    if items.pub_uses.is_empty() && items.pub_globs.is_empty() {
        return;
    }
    for _ in 0..4 {
        let mut changed = false;
        for &(module, alias_sym, file, ref segs) in &items.pub_uses {
            if module >= local_defs_end || world.ext.def_src.contains_key(&module) {
                continue;
            }
            if !world.types_ns.contains_key(&(module, alias_sym))
                && let Some(target) = resolve_use_path(world, items, module, file, segs, true, 0)
            {
                std::sync::Arc::make_mut(&mut world.types_ns).insert((module, alias_sym), target);
                changed = true;
            }
            if !world.values_ns.contains_key(&(module, alias_sym))
                && let Some(target) = resolve_use_path(world, items, module, file, segs, false, 0)
            {
                std::sync::Arc::make_mut(&mut world.values_ns).insert((module, alias_sym), target);
                changed = true;
            }
        }
        for &(module, file, ref segs) in &items.pub_globs {
            if module >= local_defs_end || world.ext.def_src.contains_key(&module) {
                continue;
            }
            let src = items.files[file as usize].src();
            let scope = import_scope(world, items, file, module, segs);
            let Some(PathRes::Def(target) | PathRes::Module(target)) = resolve_module_path(world, items, scope, &src, segs, 0) else {
                continue;
            };
            if world.kind(target) == DefKind::Enum {
                world.load_adt(target);
                let variants = world.def_variants[target as usize].clone();
                for v in variants {
                    let sym = world.def_name[v as usize];
                    if !world.values_ns.contains_key(&(module, sym)) {
                        std::sync::Arc::make_mut(&mut world.values_ns).insert((module, sym), v);
                        changed = true;
                    }
                    if !world.types_ns.contains_key(&(module, sym)) {
                        std::sync::Arc::make_mut(&mut world.types_ns).insert((module, sym), v);
                        changed = true;
                    }
                }
            } else if let Some(&(rec_id, row)) = world.ext.def_src.get(&target) {
                let rec = world.ext.recs[rec_id as usize];
                let range = rec.children(row);
                let mut ext_entries: Vec<(String, u32, u8)> = Vec::new();
                for crow in range {
                    let flags = rec.u8(nanorust_export::section::S::ChildFlags, crow);
                    if flags & nanorust_export::schema::CHILD_PUBLIC == 0 {
                        continue;
                    }
                    let res = rec.u32(nanorust_export::section::S::ChildRes, crow);
                    if res == NONE {
                        continue;
                    }
                    let cname = rec.str(rec.u32(nanorust_export::section::S::ChildName, crow)).to_string();
                    ext_entries.push((cname, res, flags));
                }
                for (cname, res, flags) in ext_entries {
                    let hash = rec.def_hash(res);
                    let Some(tdef) = world.def_for_hash(hash) else { continue };
                    let sym = world.syms.intern(&cname);
                    if flags & nanorust_export::schema::CHILD_NS_TYPE != 0 && !world.types_ns.contains_key(&(module, sym)) {
                        std::sync::Arc::make_mut(&mut world.types_ns).insert((module, sym), tdef);
                        changed = true;
                    }
                    if flags & nanorust_export::schema::CHILD_NS_VALUE != 0 && !world.values_ns.contains_key(&(module, sym)) {
                        std::sync::Arc::make_mut(&mut world.values_ns).insert((module, sym), tdef);
                        changed = true;
                    }
                }
            } else if matches!(world.kind(target), DefKind::Mod | DefKind::Crate) {
                let mut t_entries: Vec<(u32, u32)> = world
                    .types_ns
                    .iter()
                    .filter_map(|(&(m, s), &d)| (m == target).then_some((s, d)))
                    .collect();
                t_entries.sort_unstable();
                for (sym, tdef) in t_entries {
                    if !world.types_ns.contains_key(&(module, sym)) {
                        std::sync::Arc::make_mut(&mut world.types_ns).insert((module, sym), tdef);
                        changed = true;
                    }
                }
                let mut v_entries: Vec<(u32, u32)> = world
                    .values_ns
                    .iter()
                    .filter_map(|(&(m, s), &d)| (m == target).then_some((s, d)))
                    .collect();
                v_entries.sort_unstable();
                for (sym, tdef) in v_entries {
                    if !world.values_ns.contains_key(&(module, sym)) {
                        std::sync::Arc::make_mut(&mut world.values_ns).insert((module, sym), tdef);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

pub fn generic_param_names(src: &Src, node: u32) -> Vec<String> {
    generic_param_names_and_kinds(src, node).into_iter().map(|(n, _)| n).collect()
}

fn union_name(src: &Src, node: u32) -> Option<String> {
    (src.lo(node)..src.hi(node))
        .find(|&t| src.tok(t) == T::Ident && src.text(t) == "union")
        .and_then(|t| (t + 1..src.hi(node)).find(|&u| src.tok(u).is_ident_like()))
        .map(|token| src.ident(token).to_string())
}

fn generic_param_names_and_kinds(src: &Src, node: u32) -> Vec<(String, u8)> {
    let mut out = Vec::new();
    let lifetimes = matches!(
        src.kind(node),
        N::ItemStruct | N::ItemEnum | N::ItemUnion | N::ItemImpl | N::ItemTrait
    );
    for child in src.children(node) {
        if src.kind(child) == N::Generics {
            for param in src.children(child) {
                if lifetimes && src.kind(param) == N::LifetimeParam {
                    out.push((src.text(src.lo(param)).to_string(), nanorust_export::schema::PARAM_LIFETIME));
                }
                if matches!(src.kind(param), N::TypeParam | N::ConstParam) {
                    let is_const = src.kind(param) == N::ConstParam;
                    let token = if is_const { src.lo(param) + 1 } else { src.lo(param) };
                    let kind = if is_const {
                        nanorust_export::schema::PARAM_CONST
                    } else {
                        nanorust_export::schema::PARAM_TYPE
                    };
                    out.push((src.ident(token).to_string(), kind));
                }
            }
        }
    }
    out
}

enum TyPosition<'a> {
    Ordinary,
    Parameter {
        bounds: &'a mut Vec<(Ty, u32, Vec<Ty>)>,
        projections: &'a mut Vec<(Ty, u32, u32, Ty)>,
    },
    Return,
}

pub struct TyCx<'a> {
    pub items: &'a Items,
    pub module: u32,
    pub self_ty: Ty,
    pub params: Vec<u32>,
    pub file: u32,
    pub body_scope: &'a [(u32, u32, bool)],
    pub owner: u32,
}

fn resolve_assoc_ty_on_ty(world: &mut World, owner: u32, target_ty: Ty, assoc_name: &str) -> Option<Ty> {
    let assoc_sym = world.syms.intern(assoc_name);
    let mut cursor = owner;
    while cursor != NONE {
        let bounds: Vec<_> = world
            .bounds
            .get(&cursor)
            .map(|list| list.iter().filter(|(bty, _, _)| *bty == target_ty).cloned().collect())
            .unwrap_or_default();
        for (_, td, args) in bounds {
            if let Some(d) = world.trait_assoc_ty(td, assoc_name) {
                return Some(intern_assoc_alias_with_args(world, d, target_ty, &args));
            }
            let mut prefix = vec![target_ty];
            prefix.extend(args);
            let mut stack = vec![(td, prefix)];
            let mut seen = vec![td];
            while let Some((cur_t, cur_args)) = stack.pop() {
                for (st, super_args) in world.supertraits(cur_t, &cur_args) {
                    if !seen.contains(&st) {
                        seen.push(st);
                        if let Some(d) = world.trait_assoc_ty(st, assoc_name) {
                            return Some(intern_assoc_alias_with_args(
                                world,
                                d,
                                target_ty,
                                super_args.get(1..).unwrap_or_default(),
                            ));
                        }
                        stack.push((st, super_args));
                    }
                }
            }
        }
        if matches!(world.kind(cursor), DefKind::Mod | DefKind::Crate) {
            break;
        }
        let next = world.def_parent[cursor as usize];
        if next == cursor {
            break;
        }
        cursor = next;
    }
    let assoc = world
        .trait_items
        .iter()
        .find(|((_, sym), d)| *sym == assoc_sym && world.kind(**d) == DefKind::AssocTy)
        .map(|(_, d)| *d)?;
    Some(intern_assoc_alias(world, assoc, target_ty))
}

pub fn local_param_default(world: &mut World, items: &Items, def: u32, param_index: usize) -> Option<Ty> {
    let file = *items.def_file.get(&def)?;
    let node = world.def_node[def as usize];
    let src = items.files[file as usize].src();
    let mut cur = usize::from(world.kind(def) == DefKind::Trait);
    let lifetimes = matches!(
        src.kind(node),
        N::ItemStruct | N::ItemEnum | N::ItemUnion | N::ItemImpl | N::ItemTrait
    );
    for child in src.children(node) {
        if src.kind(child) != N::Generics {
            continue;
        }
        for param in src.children(child) {
            let pk = src.kind(param);
            if lifetimes && pk == N::LifetimeParam {
                if cur == param_index {
                    return Some(Tys::REGION);
                }
                cur += 1;
                continue;
            }
            if !matches!(pk, N::TypeParam | N::ConstParam) {
                continue;
            }
            if cur == param_index {
                let eq_tok = (src.lo(param)..src.hi(param)).find(|&t| src.tok(t) == T::Eq)?;
                if pk == N::TypeParam {
                    let ty_node = src
                        .children(param)
                        .into_iter()
                        .find(|&c| src.lo(c) > eq_tok && src.kind(c).category() == nanorust_syntax::Category::Ty)?;
                    let cx = TyCx {
                        items,
                        module: module_of(world, def),
                        self_ty: if world.kind(def) == DefKind::Trait {
                            world.tys.param(0)
                        } else {
                            Ty::NONE
                        },
                        params: items.params.get(&def).cloned().unwrap_or_default(),
                        file,
                        body_scope: &[],
                        owner: def,
                    };
                    return cx.lower_ty(world, ty_node).ok();
                } else {
                    let expr_node = src
                        .children(param)
                        .into_iter()
                        .find(|&c| src.lo(c) > eq_tok && src.kind(c) == N::ConstArg)?;
                    let module = module_of(world, def);
                    let cx = TyCx {
                        items,
                        module,
                        self_ty: Ty::NONE,
                        params: items.params.get(&def).cloned().unwrap_or_default(),
                        file,
                        body_scope: &[],
                        owner: def,
                    };
                    return cx.lower_const_arg(world, expr_node);
                }
            }
            cur += 1;
        }
    }
    None
}

pub fn const_param_ty(world: &mut World, items: &Items, def: u32, param_index: u32) -> Ty {
    let mut chain = Vec::new();
    let mut cursor = def;
    while cursor != NONE {
        if items.def_file.contains_key(&cursor) {
            chain.push(cursor);
        }
        if !matches!(world.kind(cursor), DefKind::AssocFn | DefKind::AssocConst | DefKind::AssocTy) {
            break;
        }
        let next = world.def_parent[cursor as usize];
        if next == cursor {
            break;
        }
        cursor = next;
    }
    chain.reverse();
    let mut cur = 0u32;
    for owner in chain {
        let Some(&file) = items.def_file.get(&owner) else {
            continue;
        };
        let node = world.def_node[owner as usize];
        let src = items.files[file as usize].src();
        if world.kind(owner) == DefKind::Trait {
            cur += 1;
        }
        let lifetimes = matches!(
            src.kind(node),
            N::ItemStruct | N::ItemEnum | N::ItemUnion | N::ItemImpl | N::ItemTrait
        );
        for child in src.children(node) {
            if src.kind(child) != N::Generics {
                continue;
            }
            for param in src.children(child) {
                let pk = src.kind(param);
                if lifetimes && pk == N::LifetimeParam {
                    cur += 1;
                    continue;
                }
                if !matches!(pk, N::TypeParam | N::ConstParam) {
                    continue;
                }
                if cur == param_index && pk == N::ConstParam {
                    let eq_tok = (src.lo(param)..src.hi(param)).find(|&t| src.tok(t) == T::Eq);
                    let ty_node = src
                        .children(param)
                        .into_iter()
                        .find(|&c| src.kind(c).category() == nanorust_syntax::Category::Ty && eq_tok.is_none_or(|eq| src.lo(c) < eq));
                    if let Some(ty_node) = ty_node {
                        let cx = TyCx {
                            items,
                            module: module_of(world, owner),
                            self_ty: Ty::NONE,
                            params: items.params.get(&owner).cloned().unwrap_or_default(),
                            file,
                            body_scope: &[],
                            owner,
                        };
                        if let Ok(ty) = cx.lower_ty(world, ty_node) {
                            return ty;
                        }
                    }
                    return Tys::USIZE;
                }
                cur += 1;
            }
        }
    }
    Tys::USIZE
}

impl TyCx<'_> {
    pub fn resolve_path(&self, world: &mut World, path: u32) -> Option<(PathRes, crate::syn::SmallChildren)> {
        let src = self.items.files[self.file as usize].src();
        let segs = segments(&src, path);
        let first = seg_name(&src, segs[0]);
        let global_root = global_root(world, self.items, self.file, self.module, &src, path);
        let module = global_root.unwrap_or(self.module);
        if global_root.is_none() && first == "Self" {
            return Some((PathRes::SelfTy, segs));
        }
        if global_root.is_none()
            && let Some(sym) = world.syms.get(first)
        {
            if let Some(index) = self.params.iter().position(|param| *param == sym) {
                return Some((PathRes::Param(index as u32), segs));
            }
            if let Some(&(_, def, _)) = self
                .body_scope
                .iter()
                .rev()
                .filter(|&&(s, def, is_ty)| {
                    s == sym
                        && is_ty
                        && self
                            .items
                            .body_trait_scopes
                            .get(&def)
                            .is_none_or(|&(first, last)| (first..=last).contains(&path))
                })
                .min_by_key(|&&(_, def, _)| {
                    self.items
                        .body_trait_scopes
                        .get(&def)
                        .map_or(u32::MAX, |&(first, last)| last - first)
                })
            {
                if segs.len() == 1 {
                    return Some((PathRes::Def(def), segs));
                }
                if world.kind(def) == DefKind::Mod {
                    let member = resolve_module_path(world, self.items, def, &src, &segs[1..], 0)?;
                    return Some((member, segs));
                }
            }
        }
        if global_root.is_none()
            && let Some(body_uses) = self.items.body_uses.get(&self.owner)
        {
            let mut stack: Vec<(u32, Vec<u32>)> = Vec::new();
            for &use_node in body_uses {
                for ch in src.children(use_node) {
                    if src.kind(ch) == N::UseTree {
                        stack.push((ch, Vec::new()));
                    }
                }
            }
            while let Some((tree, prefix)) = stack.pop() {
                let children = src.children(tree);
                let path_c = children.iter().copied().find(|c| src.kind(*c) == N::Path);
                let nested: Vec<u32> = children.iter().copied().filter(|c| src.kind(*c) == N::UseTree).collect();
                let hi = src.hi(tree);
                let mut full = prefix;
                if let Some(pc) = path_c {
                    full.extend(segments(&src, pc));
                }
                if !nested.is_empty() || (hi > 0 && src.tok(hi - 1) == T::CloseBrace) {
                    for inner in nested {
                        stack.push((inner, full.clone()));
                    }
                    continue;
                }
                if full.is_empty() || (hi > 0 && src.tok(hi - 1) == T::Star) {
                    continue;
                }
                let mut alias = seg_name(&src, *full.last().unwrap());
                if alias == "self" {
                    full.pop();
                    let Some(p) = full.last() else { continue };
                    alias = seg_name(&src, *p);
                }
                if hi >= 2 && src.tok(hi - 2) == T::KwAs {
                    alias = src.ident(hi - 1);
                }
                if alias == first {
                    let mut combined = full;
                    combined.extend_from_slice(&segs[1..]);
                    if let Some(found) = resolve_module_path(world, self.items, module, &src, &combined, 0) {
                        return Some((found, segs));
                    }
                }
            }
        }
        for count in (1..=segs.len()).rev() {
            if let Some(found) = resolve_module_path(world, self.items, module, &src, &segs[..count], 0) {
                if count == segs.len()
                    && count > 1
                    && let PathRes::Def(def) = found
                    && world.kind(def) == DefKind::Fn
                    && world.ext.def_src.contains_key(&def)
                    && let Some(PathRes::Def(parent)) = resolve_module_path(world, self.items, module, &src, &segs[..count - 1], 0)
                    && let Some(ty) = world.ext_child(parent, seg_name(&src, segs[count - 1]), true)
                {
                    return Some((PathRes::Def(ty), segs));
                }
                if count == 1
                    && segs.len() == 1
                    && matches!(found, PathRes::Module(_) | PathRes::Def(_))
                    && match found {
                        PathRes::Module(_) => true,
                        PathRes::Def(d) => matches!(world.kind(d), DefKind::Mod | DefKind::Crate),
                        _ => false,
                    }
                    && let Some(kind) = K::from_prim_name(first)
                {
                    return Some((PathRes::Prim(kind), segs));
                }
                return Some((found, segs));
            }
            if count == 1
                && let Some(kind) = K::from_prim_name(first)
            {
                return Some((PathRes::Prim(kind), segs));
            }
        }
        None
    }

    pub fn lower_const_arg(&self, world: &mut World, node: u32) -> Option<Ty> {
        let mut env = Vec::new();
        self.lower_const_arg_with_env(world, node, &mut env)
    }

    pub fn lower_const_arg_with_env(&self, world: &mut World, node: u32, env: &mut Vec<(String, Ty)>) -> Option<Ty> {
        let src = self.items.files[self.file as usize].src();
        let expr = if src.kind(node) == N::ConstArg {
            src.children(node).first().copied().unwrap_or(node)
        } else {
            node
        };
        if env.is_empty()
            && let Some(cv) = eval_const_with_self(world, self.items, self.file, self.module, self.self_ty, expr, 0)
            && let Some(ty) = const_val_to_const_ty(world, &cv)
        {
            return Some(ty);
        }
        if env.is_empty()
            && !self.body_scope.is_empty()
            && let Some(cv) = eval_const_with_scope(world, self.items, self.owner, self.file, self.module, self.self_ty, expr)
            && let Some(ty) = const_val_to_const_ty(world, &cv)
        {
            return Some(ty);
        }
        let lowered = self.lower_const_expr_rec(world, expr, env, 0)?;
        Some(world.normalize_deep(lowered))
    }

    fn lower_const_expr_rec(&self, world: &mut World, node: u32, env: &mut Vec<(String, Ty)>, depth: u32) -> Option<Ty> {
        if depth > 32 {
            return None;
        }
        let src = self.items.files[self.file as usize].src();
        match src.kind(node) {
            N::ConstArg | N::ExprParen | N::ExprConstBlock | N::StmtExpr => {
                let inner = *src.children(node).first()?;
                self.lower_const_expr_rec(world, inner, env, depth + 1)
            }
            N::ExprBlock | N::Block => {
                let kids = src.children(node);
                if kids.len() == 1 {
                    return self.lower_const_expr_rec(world, kids[0], env, depth + 1);
                }
                if env.is_empty()
                    && let Some(cv) = eval_const_with_self(world, self.items, self.file, self.module, self.self_ty, node, 0)
                    && let Some(ty) = const_val_to_const_ty(world, &cv)
                {
                    return Some(ty);
                }
                let saved = env.len();
                let mut last: Option<Ty> = None;
                for &child in &kids {
                    match src.kind(child) {
                        N::StmtLet => {
                            let lkids = src.children(child);
                            let pat = *lkids.first()?;
                            let init = *lkids
                                .iter()
                                .rev()
                                .find(|&&c| src.kind(c).category() == nanorust_syntax::Category::Expr)?;
                            let val = self.lower_const_expr_rec(world, init, env, depth + 1)?;
                            if src.kind(pat) == N::PatIdent
                                && let Some(tok) = src.first_ident(pat)
                            {
                                env.push((src.ident(tok).to_string(), val));
                            } else {
                                env.truncate(saved);
                                return None;
                            }
                            last = None;
                        }
                        N::StmtSemi => {
                            last = None;
                        }
                        _ if src.kind(child) == N::StmtExpr || src.kind(child).category() == nanorust_syntax::Category::Expr => {
                            last = Some(self.lower_const_expr_rec(world, child, env, depth + 1)?);
                        }
                        _ => {}
                    }
                }
                env.truncate(saved);
                last
            }
            N::ExprLit => {
                let tok = src.lo(node);
                let text = src.text(tok);
                match src.tok(tok) {
                    T::Int => Some(world.tys.const_int_u128(crate::check::parse_int(text)?)),
                    T::KwTrue => Some(world.tys.const_int(1)),
                    T::KwFalse => Some(world.tys.const_int(0)),
                    T::Char => Some(world.tys.const_int(crate::lower::char_value(text)?)),
                    T::Byte => Some(world.tys.const_int(u32::from(*crate::lower::unescape_bytes(text)?.first()?))),
                    _ => None,
                }
            }
            N::ExprPath | N::TyPath => {
                let path = src.children(node).first().copied().unwrap_or(node);
                let path_kids = src.children(path);
                if path_kids.len() >= 2
                    && src.kind(path_kids[0]).category() == nanorust_syntax::Category::Ty
                    && let Some(&assoc_seg) = path_kids.last()
                    && src.kind(assoc_seg) == N::PathSeg
                {
                    let qself = self.lower_ty(world, path_kids[0]).ok()?;
                    let assoc_name = seg_name(&src, assoc_seg);
                    let assoc_sym = world.syms.intern(assoc_name);
                    if path_kids.len() >= 3 && src.kind(path_kids[1]) == N::Path {
                        if let Some((PathRes::Def(td), _)) = self.resolve_path(world, path_kids[1])
                            && world.kind(td) == DefKind::Trait
                            && let Some(assoc_def) = trait_assoc_const_def(world, td, assoc_sym)
                        {
                            return Some(world.tys.const_expr(crate::ty::CONST_OP_ASSOC, assoc_def, &[qself]));
                        }
                    } else if let Some((_, cv)) = prim_assoc_const(world.tys.kind(qself), assoc_name)
                        && let Some(ty) = const_val_to_const_ty(world, &cv)
                    {
                        return Some(ty);
                    }
                    return Some(world.tys.const_expr(crate::ty::CONST_OP_ASSOC_NAME, assoc_sym, &[qself]));
                }
                let segs = segments(&src, path);
                if segs.len() == 1 {
                    let name = seg_name(&src, segs[0]);
                    if let Some((_, ty)) = env.iter().rev().find(|(n, _)| n == name) {
                        return Some(*ty);
                    }
                    if let Some(sym) = world.syms.get(name) {
                        if let Some(index) = self.params.iter().position(|p| *p == sym) {
                            return Some(world.tys.param(index as u32));
                        }
                        if let Some((_, def, _)) = self.body_scope.iter().rev().find(|(s, _, t)| *s == sym && !*t)
                            && let Some(&expr) = world.const_exprs.get(def)
                        {
                            return Some(world.normalize_deep(expr));
                        }
                        if let Some((_, def, _)) = self.body_scope.iter().rev().find(|(s, _, t)| *s == sym && !*t)
                            && let Some(cv) = world.const_values.get(def).cloned().or_else(|| {
                                let dfile = *self.items.def_file.get(def)?;
                                let dnode = world.def_node[*def as usize];
                                let dsrc = self.items.files[dfile as usize].src();
                                let init = dsrc
                                    .children(dnode)
                                    .into_iter()
                                    .rev()
                                    .find(|&c| dsrc.kind(c).category() == nanorust_syntax::Category::Expr)?;
                                eval_const(world, self.items, dfile, self.module, init, 0)
                            })
                            && let Some(ty) = const_val_to_const_ty(world, &cv)
                        {
                            return Some(ty);
                        }
                    }
                }
                if let Some(cv) = eval_const_with_self(world, self.items, self.file, self.module, self.self_ty, node, 0)
                    && let Some(ty) = const_val_to_const_ty(world, &cv)
                {
                    return Some(ty);
                }
                if segs.len() == 2 {
                    let first = seg_name(&src, segs[0]);
                    let assoc_name = seg_name(&src, segs[1]);
                    let assoc_sym = world.syms.intern(assoc_name);
                    if let Some(k) = K::from_prim_name(first)
                        && let Some((_, cv)) = prim_assoc_const(k, assoc_name)
                        && let Some(ty) = const_val_to_const_ty(world, &cv)
                    {
                        return Some(ty);
                    }
                    if first == "Self" && !self.self_ty.is_none() {
                        if let Some((_, cv)) = prim_assoc_const(world.tys.kind(self.self_ty), assoc_name)
                            && let Some(ty) = const_val_to_const_ty(world, &cv)
                        {
                            return Some(ty);
                        }
                        if let Some(assoc_def) = self.find_self_assoc_const(world, assoc_sym) {
                            return Some(world.tys.const_expr(crate::ty::CONST_OP_ASSOC, assoc_def, &[self.self_ty]));
                        }
                        if world.tys.has_param(self.self_ty) || (self.owner != NONE && world.kind(self.owner) == DefKind::Trait) {
                            return Some(world.tys.const_expr(crate::ty::CONST_OP_ASSOC_NAME, assoc_sym, &[self.self_ty]));
                        }
                        return None;
                    }
                    if let Some(sym) = world.syms.get(first)
                        && let Some(index) = self.params.iter().position(|p| *p == sym)
                    {
                        let pty = world.tys.param(index as u32);
                        if let Some(assoc_def) = resolve_assoc_const_on_ty(world, self.owner, pty, assoc_sym) {
                            return Some(world.tys.const_expr(crate::ty::CONST_OP_ASSOC, assoc_def, &[pty]));
                        }
                        return Some(world.tys.const_expr(crate::ty::CONST_OP_ASSOC_NAME, assoc_sym, &[pty]));
                    }
                }
                if segs.len() >= 2 {
                    let assoc_name = seg_name(&src, *segs.last()?);
                    let assoc_sym = world.syms.intern(assoc_name);
                    let prefix = &segs[..segs.len() - 1];
                    if let Some(PathRes::Def(def)) = resolve_module_path(world, self.items, self.module, &src, prefix, 0)
                        && matches!(world.kind(def), DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::TyAlias)
                    {
                        let recv_seg = *prefix.last()?;
                        let mut rargs = Vec::new();
                        if let Some(ga) = seg_generic_args(&src, recv_seg) {
                            for arg in src.children(ga) {
                                if src.kind(arg) == N::Lifetime {
                                    continue;
                                }
                                if src.kind(arg) == N::ConstArg {
                                    rargs.push(self.lower_const_expr_rec(world, arg, env, depth + 1)?);
                                } else if src.kind(arg).category() == nanorust_syntax::Category::Ty {
                                    let lowered = self
                                        .lower_ty(world, arg)
                                        .ok()
                                        .or_else(|| self.lower_const_expr_rec(world, arg, env, depth + 1))?;
                                    rargs.push(lowered);
                                } else {
                                    return None;
                                }
                            }
                        }
                        let full = fill_const_type_args(world, self.items, def, rargs)?;
                        let recv_ty = if world.kind(def) == DefKind::TyAlias {
                            let aliased = if self.items.def_file.contains_key(&def) {
                                world.def_ty[def as usize]
                            } else {
                                world.ext_def_ty(def)
                            };
                            if aliased.is_none() {
                                return None;
                            }
                            let sub = world.subst_ty(aliased, &full);
                            world.normalize_deep(sub)
                        } else {
                            world.tys.adt(def, &full)
                        };
                        if let Some((_, cv)) = prim_assoc_const(world.tys.kind(recv_ty), assoc_name)
                            && let Some(ty) = const_val_to_const_ty(world, &cv)
                        {
                            return Some(ty);
                        }
                        if let Some(item) = self.imported_const_projection(world, recv_ty, assoc_name) {
                            return Some(world.tys.const_expr(crate::ty::CONST_OP_ASSOC, item, &[recv_ty]));
                        }
                        return Some(world.tys.const_expr(crate::ty::CONST_OP_ASSOC_NAME, assoc_sym, &[recv_ty]));
                    }
                }
                None
            }
            N::ExprUnary => {
                let inner = *src.children(node).first()?;
                let v = self.lower_const_expr_rec(world, inner, env, depth + 1)?;
                match src.tok(src.lo(node)) {
                    T::Minus => Some(world.tys.const_expr(crate::ty::CONST_OP_NEG, 0, &[v])),
                    T::Bang => {
                        let is_bool = (world.tys.kind(v) == K::Param
                            && self.owner != NONE
                            && const_param_ty(world, self.items, self.owner, world.tys.a(v)) == Tys::BOOL)
                            || (world.tys.kind(v) == K::ConstExpr
                                && matches!(
                                    world.tys.a(v),
                                    crate::ty::CONST_OP_EQ
                                        | crate::ty::CONST_OP_NE
                                        | crate::ty::CONST_OP_LT
                                        | crate::ty::CONST_OP_LE
                                        | crate::ty::CONST_OP_GT
                                        | crate::ty::CONST_OP_GE
                                        | crate::ty::CONST_OP_AND
                                        | crate::ty::CONST_OP_OR
                                        | crate::ty::CONST_OP_BOOL_NOT
                                ));
                        let op = if is_bool {
                            crate::ty::CONST_OP_BOOL_NOT
                        } else {
                            crate::ty::CONST_OP_NOT
                        };
                        Some(world.tys.const_expr(op, 0, &[v]))
                    }
                    _ => None,
                }
            }
            N::ExprBinary => {
                let kids = src.children(node);
                if kids.len() < 2 {
                    return None;
                }
                let op_start = src.hi(kids[0]);
                let op_end = src.lo(kids[1]);
                let mut op_text = String::new();
                for t in op_start..op_end {
                    op_text.push_str(src.text(t));
                }
                let op = match op_text.as_str() {
                    "+" => crate::ty::CONST_OP_ADD,
                    "-" => crate::ty::CONST_OP_SUB,
                    "*" => crate::ty::CONST_OP_MUL,
                    "/" => crate::ty::CONST_OP_DIV,
                    "%" => crate::ty::CONST_OP_REM,
                    "<<" => crate::ty::CONST_OP_SHL,
                    ">>" => crate::ty::CONST_OP_SHR,
                    "&" => crate::ty::CONST_OP_BITAND,
                    "|" => crate::ty::CONST_OP_BITOR,
                    "^" => crate::ty::CONST_OP_BITXOR,
                    "==" => crate::ty::CONST_OP_EQ,
                    "!=" => crate::ty::CONST_OP_NE,
                    "<" => crate::ty::CONST_OP_LT,
                    "<=" => crate::ty::CONST_OP_LE,
                    ">" => crate::ty::CONST_OP_GT,
                    ">=" => crate::ty::CONST_OP_GE,
                    "&&" => crate::ty::CONST_OP_AND,
                    "||" => crate::ty::CONST_OP_OR,
                    _ => return None,
                };
                let lhs = self.lower_const_expr_rec(world, kids[0], env, depth + 1)?;
                let rhs = self.lower_const_expr_rec(world, kids[1], env, depth + 1)?;
                Some(world.tys.const_expr(op, 0, &[lhs, rhs]))
            }
            N::ExprCast => {
                let kids = src.children(node);
                if kids.len() < 2 {
                    return None;
                }
                let v = self.lower_const_expr_rec(world, kids[0], env, depth + 1)?;
                let target_ty = self.lower_ty(world, kids[1]).ok()?;
                let k = world.tys.kind(target_ty);
                if k.is_int() || matches!(k, K::Bool | K::Char) {
                    Some(world.tys.const_expr(crate::ty::CONST_OP_CAST, k as u32, &[v]))
                } else {
                    None
                }
            }
            N::ExprIf => {
                let kids = src.children(node);
                if kids.len() < 3 {
                    return None;
                }
                let cond = self.lower_const_expr_rec(world, kids[0], env, depth + 1)?;
                let tval = self.lower_const_expr_rec(world, kids[1], env, depth + 1)?;
                let eval = self.lower_const_expr_rec(world, kids[2], env, depth + 1)?;
                Some(world.tys.const_expr(crate::ty::CONST_OP_IF, 0, &[cond, tval, eval]))
            }
            N::ExprMethod => {
                let kids = src.children(node);
                let recv_node = *kids.first()?;
                let dot = src.hi(recv_node);
                if src.tok(dot) != T::Dot {
                    return None;
                }
                let mname = src.ident(dot + 1);
                let recv = self.lower_const_expr_rec(world, recv_node, env, depth + 1)?;
                let arg_nodes: Vec<u32> = kids[1..].iter().copied().filter(|&c| src.kind(c) != N::GenericArgs).collect();
                if arg_nodes.len() == 1 {
                    let arg = self.lower_const_expr_rec(world, arg_nodes[0], env, depth + 1)?;
                    let op = match mname {
                        "min" => crate::ty::CONST_OP_MIN,
                        "max" => crate::ty::CONST_OP_MAX,
                        "div_ceil" => crate::ty::CONST_OP_DIV_CEIL,
                        "wrapping_add" | "saturating_add" => crate::ty::CONST_OP_ADD,
                        "wrapping_sub" | "saturating_sub" => crate::ty::CONST_OP_SUB,
                        "wrapping_mul" | "saturating_mul" => crate::ty::CONST_OP_MUL,
                        _ => return None,
                    };
                    return Some(world.tys.const_expr(op, 0, &[recv, arg]));
                }
                None
            }
            N::ExprCall => {
                let kids = src.children(node);
                let callee = *kids.first()?;
                if src.kind(callee) != N::ExprPath {
                    return None;
                }
                let path = *src.children(callee).first()?;
                let segs = segments(&src, path);
                let last_name = seg_name(&src, *segs.last()?);
                if kids.len() == 3 && matches!(last_name, "min" | "max") {
                    let a = self.lower_const_expr_rec(world, kids[1], env, depth + 1)?;
                    let b = self.lower_const_expr_rec(world, kids[2], env, depth + 1)?;
                    let op = if last_name == "min" {
                        crate::ty::CONST_OP_MIN
                    } else {
                        crate::ty::CONST_OP_MAX
                    };
                    return Some(world.tys.const_expr(op, 0, &[a, b]));
                }
                if let Some(fn_def) =
                    resolve_const_path_def_in_file(world, self.items, self.file, self.module, self.self_ty, &src, path, false)
                    && world.kind(fn_def) == DefKind::Fn
                    && let Some(&fn_file) = self.items.def_file.get(&fn_def)
                {
                    let fn_node = world.def_node[fn_def as usize];
                    let fn_src = self.items.files[fn_file as usize].src();
                    if !fn_src.has_token(fn_node, T::KwConst, 8) {
                        return None;
                    }
                    let mut param_names = Vec::new();
                    let mut integer_args = true;
                    let mut body = NONE;
                    for c in fn_src.children(fn_node) {
                        match fn_src.kind(c) {
                            N::Param => {
                                let pk = fn_src.children(c);
                                if let Some(&pat) = pk.first()
                                    && fn_src.kind(pat) == N::PatIdent
                                    && let Some(tok) = fn_src.first_ident(pat)
                                {
                                    let ty = ctfe_param_ty(world, fn_def, param_names.len(), &fn_src, pk.get(1).copied());
                                    integer_args &= !ty.is_none() && world.tys.kind(ty).is_int();
                                    param_names.push(fn_src.ident(tok).to_string());
                                } else {
                                    return None;
                                }
                            }
                            N::Block | N::ExprBlock => body = c,
                            _ => {}
                        }
                    }
                    if body != NONE && param_names.len() == kids.len() - 1 {
                        let mut fn_env = Vec::with_capacity(param_names.len());
                        for (pname, &arg_node) in param_names.into_iter().zip(&kids[1..]) {
                            let val = self.lower_const_expr_rec(world, arg_node, env, depth + 1)?;
                            fn_env.push((pname, val));
                        }
                        let concrete = fn_env
                            .iter()
                            .map(|&(_, arg)| {
                                let ty = world.normalize_deep(arg);
                                (world.tys.kind(ty) == K::ConstInt).then(|| ConstVal::Int(world.tys.const_int_val(ty)))
                            })
                            .collect::<Option<Vec<_>>>();
                        if integer_args && let Some(args) = concrete {
                            let mut budget = CTFE_STEPS_MAX;
                            if let Some(value) = eval_const_fn(world, self.items, fn_def, args, depth + 1, &mut budget)
                                && let Some(ty) = const_val_to_const_ty(world, &value)
                            {
                                return Some(ty);
                            }
                        }
                        let fn_cx = TyCx {
                            items: self.items,
                            module: module_of(world, fn_def),
                            self_ty: self.self_ty,
                            params: self.items.params.get(&fn_def).cloned().unwrap_or_default(),
                            file: fn_file,
                            body_scope: &[],
                            owner: fn_def,
                        };
                        return fn_cx.lower_const_expr_rec(world, body, &mut fn_env, depth + 1);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn imported_const_projection(&self, world: &mut World, receiver: Ty, name: &str) -> Option<u32> {
        if world.tys.kind(receiver) != K::Adt || !world.ext.def_src.contains_key(&world.tys.a(receiver)) {
            return None;
        }
        let candidates = world.trait_candidates_for_kind(receiver, name, None, false, nanorust_export::schema::ASSOC_CONST);
        let mut found = None;
        for candidate in candidates.iter() {
            let td = candidate.trait_def;
            let sym = world.def_name[td as usize];
            if world.def_params[td as usize] != 1
                || !world.match_ty(candidate.self_ty, receiver, &mut Vec::new())
                || lookup_in(world, self.items, self.module, sym, true, 0) != Some(td)
            {
                continue;
            }
            let item = world.trait_assoc_const(td, name)?;
            if found.is_some_and(|prior| prior != item) {
                return None;
            }
            found = Some(item);
        }
        found
    }

    fn find_self_assoc_const(&self, world: &World, assoc_sym: u32) -> Option<u32> {
        let mut enc = self.owner;
        while enc != NONE {
            match world.kind(enc) {
                DefKind::Impl => {
                    if let Some(&item) = world.impl_items.get(&(enc, assoc_sym))
                        && world.kind(item) == DefKind::AssocConst
                    {
                        return Some(item);
                    }
                    if let Some(&(td, _)) = world.impl_trait.get(&enc)
                        && let Some(item) = trait_assoc_const_def(world, td, assoc_sym)
                    {
                        return Some(item);
                    }
                    break;
                }
                DefKind::Trait => {
                    if let Some(item) = trait_assoc_const_def(world, enc, assoc_sym) {
                        return Some(item);
                    }
                    break;
                }
                _ => {
                    let next = world.def_parent[enc as usize];
                    if next == enc || matches!(world.kind(next), DefKind::Mod | DefKind::Crate) {
                        break;
                    }
                    enc = next;
                }
            }
        }
        None
    }

    pub fn lower_ty(&self, world: &mut World, node: u32) -> R<Ty> {
        self.lower_ty_inner(world, node, &mut TyPosition::Ordinary)
    }

    pub fn lower_ty_in_ret(&self, world: &mut World, node: u32) -> R<Ty> {
        self.lower_ty_inner(world, node, &mut TyPosition::Return)
    }

    fn segment_args(&self, world: &mut World, src: &Src, seg: u32, position: &mut TyPosition<'_>) -> R<Vec<Ty>> {
        let mut args = Vec::new();
        if let Some(generic) = seg_generic_args(src, seg) {
            for arg in src.children(generic) {
                if src.kind(arg) == N::Lifetime {
                    continue;
                }
                if src.kind(arg) == N::ConstArg {
                    if let Some(cty) = self.lower_const_arg(world, arg) {
                        args.push(cty);
                        continue;
                    }
                    return unsupported("generic argument kind", arg);
                }
                if src.kind(arg).category() != nanorust_syntax::Category::Ty {
                    return unsupported("generic argument kind", arg);
                }
                let lowered = match self.lower_ty_inner(world, arg, position) {
                    Ok(ty) => ty,
                    Err(err) => match self.lower_const_arg(world, arg) {
                        Some(cty) => cty,
                        None => return Err(err),
                    },
                };
                args.push(lowered);
            }
        }
        Ok(args)
    }

    fn lower_assoc_path(&self, world: &mut World, src: &Src, mut receiver: Ty, segments: &[u32], position: &mut TyPosition<'_>) -> R<Ty> {
        for &seg in segments {
            let Some(alias) = resolve_assoc_ty_on_ty(world, self.owner, receiver, seg_name(src, seg)) else {
                return unsupported("type path kind", seg);
            };
            let args = self.segment_args(world, src, seg, position)?;
            receiver = apply_assoc_args(world, alias, &args);
        }
        Ok(receiver)
    }

    fn lower_ty_inner(&self, world: &mut World, node: u32, position: &mut TyPosition<'_>) -> R<Ty> {
        let src = self.items.files[self.file as usize].src();
        match src.kind(node) {
            N::TyParen => self.lower_ty_inner(world, src.children(node)[0], position),
            N::TyNever => Ok(Tys::NEVER),
            N::TyTuple => {
                let mut elems = Vec::new();
                for child in src.children(node) {
                    elems.push(self.lower_ty_inner(world, child, position)?);
                }
                Ok(world.tys.tuple(&elems))
            }
            N::TyRef => {
                let children = src.children(node);
                let inner = self.lower_ty_inner(world, *children.last().expect("reference pointee"), position)?;
                let mutable = (src.lo(node)..src.lo(*children.last().expect("pointee"))).any(|token| src.tok(token) == T::KwMut);
                Ok(world.tys.reference(inner, mutable))
            }
            N::TyPtr => {
                let children = src.children(node);
                let inner = self.lower_ty_inner(world, children[0], position)?;
                let mutable = src.tok(src.lo(node) + 1) == T::KwMut;
                Ok(world.tys.ptr(inner, mutable))
            }
            N::TySlice => {
                let inner = self.lower_ty_inner(world, src.children(node)[0], position)?;
                Ok(world.tys.slice(inner))
            }
            N::TyArray => {
                let children = src.children(node);
                let inner = self.lower_ty_inner(world, children[0], position)?;
                let len = children[1];
                if let Some(len_ty) = self.lower_const_arg(world, len) {
                    return Ok(world.tys.array_const(inner, len_ty));
                }
                unsupported("array length that is not a literal", node)
            }
            N::TyPath | N::Path => {
                let path = if src.kind(node) == N::Path { node } else { src.children(node)[0] };
                let path_kids = src.children(path);
                if path_kids.len() >= 2 && src.kind(path_kids[0]).category() == nanorust_syntax::Category::Ty {
                    let qself = self.lower_ty(world, path_kids[0])?;
                    let assoc_seg = *path_kids.last().expect("qpath assoc seg");
                    if src.kind(assoc_seg) == N::PathSeg {
                        let assoc_sym = world.syms.intern(seg_name(&src, assoc_seg));
                        let (trait_def, trait_args) = if path_kids.len() >= 3 && src.kind(path_kids[1]) == N::Path {
                            match self.resolve_path(world, path_kids[1]) {
                                Some((PathRes::Def(td), tsegs)) if world.kind(td) == DefKind::Trait => {
                                    let mut targs = Vec::new();
                                    if let Some(&tlast) = tsegs.last()
                                        && let Some(generic) = seg_generic_args(&src, tlast)
                                    {
                                        for arg in src.children(generic) {
                                            if src.kind(arg) == N::Lifetime {
                                                targs.push(Tys::REGION);
                                            } else if src.kind(arg) == N::ConstArg
                                                && let Some(cty) = self.lower_const_arg(world, arg)
                                            {
                                                targs.push(cty);
                                            } else if src.kind(arg).category() == nanorust_syntax::Category::Ty
                                                && let Some(ty) =
                                                    self.lower_ty(world, arg).ok().or_else(|| self.lower_const_arg(world, arg))
                                            {
                                                targs.push(ty);
                                            }
                                        }
                                    }
                                    if targs.is_empty() && world.trait_defaults_rhs_to_self(td) {
                                        targs.push(qself);
                                    }
                                    (Some(td), targs)
                                }
                                _ => (None, Vec::new()),
                            }
                        } else {
                            (None, Vec::new())
                        };
                        let assoc_args = self.segment_args(world, &src, assoc_seg, position)?;
                        if assoc_args.is_empty() && !world.tys.has_param(qself) && trait_args.iter().all(|&a| !world.tys.has_param(a)) {
                            let mut resolved_impl_ty: Option<Ty> = None;
                            let mut ambiguous = false;
                            for (&imp, &imp_self) in world.impl_self.iter() {
                                if imp_self == qself
                                    && trait_def.is_none_or(|td| {
                                        world
                                            .impl_trait
                                            .get(&imp)
                                            .is_some_and(|(it, iargs)| *it == td && (trait_args.is_empty() || iargs == &trait_args))
                                    })
                                    && let Some(&assoc_def) = world.impl_items.get(&(imp, assoc_sym))
                                    && world.kind(assoc_def) == DefKind::AssocTy
                                {
                                    let t = world.def_ty[assoc_def as usize];
                                    if !t.is_none() && t != Tys::ERROR {
                                        if let Some(prev) = resolved_impl_ty {
                                            if prev != t {
                                                ambiguous = true;
                                            }
                                        } else {
                                            resolved_impl_ty = Some(t);
                                        }
                                    }
                                }
                            }
                            if let Some(t) = resolved_impl_ty
                                && !ambiguous
                            {
                                return Ok(t);
                            }
                        }
                        let assoc_name = seg_name(&src, assoc_seg);
                        if let Some(td) = trait_def {
                            if let Some(assoc_def) = world.trait_assoc_ty(td, assoc_name) {
                                let alias = intern_assoc_alias_with_args(world, assoc_def, qself, &trait_args);
                                let alias = apply_assoc_args(world, alias, &assoc_args);
                                if self.owner != NONE && world.kind(self.owner) == DefKind::AssocTy {
                                    return Ok(alias);
                                }
                                return Ok(world.normalize_deep(alias));
                            }
                            for (st, st_args) in world.supertraits(td, &trait_args) {
                                if let Some(assoc_def) = world.trait_assoc_ty(st, assoc_name) {
                                    let st_trait_args = if st_args.len() > 1 { &st_args[1..] } else { &[] };
                                    let alias = intern_assoc_alias_with_args(world, assoc_def, qself, st_trait_args);
                                    let alias = apply_assoc_args(world, alias, &assoc_args);
                                    return Ok(world.normalize_deep(alias));
                                }
                            }
                        }
                        if let Some(alias) = resolve_assoc_ty_on_ty(world, self.owner, qself, assoc_name) {
                            let alias = apply_assoc_args(world, alias, &assoc_args);
                            return Ok(world.normalize_deep(alias));
                        }
                    }
                }
                let Some((res, segs)) = self.resolve_path(world, path) else {
                    return unsupported("unresolved type path", node);
                };
                let last = *segs.last().expect("segment");
                let args = if matches!(res, PathRes::Param(_) | PathRes::SelfTy) {
                    Vec::new()
                } else {
                    self.segment_args(world, &src, last, position)?
                };
                match res {
                    PathRes::Prim(kind) => Ok(Tys::prim(kind)),
                    PathRes::Param(index) => {
                        let receiver = world.tys.param(index);
                        self.lower_assoc_path(world, &src, receiver, &segs[1..], position)
                    }
                    PathRes::SelfTy if !self.self_ty.is_none() => {
                        if segs.len() == 1 {
                            return Ok(self.self_ty);
                        }
                        let first_args = self.segment_args(world, &src, segs[1], position)?;
                        let first_name = seg_name(&src, segs[1]);
                        let first_sym = world.syms.intern(first_name);
                        let mut cur_opt: Option<Ty> = None;
                        let mut enc = self.owner;
                        let mut impl_supertrait_assoc: Option<(u32, u32, Vec<Ty>)> = None;
                        while enc != NONE {
                            if world.kind(enc) == DefKind::Impl {
                                if let Some(&assoc_def) = world.impl_items.get(&(enc, first_sym))
                                    && world.kind(assoc_def) == DefKind::AssocTy
                                {
                                    let t = world.def_ty[assoc_def as usize];
                                    if !t.is_none() && t != Tys::ERROR {
                                        if !first_args.is_empty() {
                                            let mut binds = (0..world.def_params[enc as usize])
                                                .map(|index| world.tys.param(index))
                                                .collect::<Vec<_>>();
                                            binds.extend_from_slice(&first_args);
                                            let value = world.subst_ty(t, &binds);
                                            return self.lower_assoc_path(world, &src, value, &segs[2..], position);
                                        }
                                        cur_opt = Some(t);
                                    }
                                }
                                if cur_opt.is_none()
                                    && let Some((td, targs)) = world.impl_trait.get(&enc).cloned()
                                {
                                    let mut sup_args = Vec::with_capacity(targs.len() + 1);
                                    sup_args.push(self.self_ty);
                                    sup_args.extend(targs);
                                    let mut stack = vec![(td, sup_args)];
                                    let mut seen = vec![td];
                                    while let Some((cur_t, cur_args)) = stack.pop() {
                                        for (st, st_args) in world.supertraits(cur_t, &cur_args) {
                                            if !seen.contains(&st) {
                                                seen.push(st);
                                                if let Some(assoc_def) = world.trait_assoc_ty(st, first_name) {
                                                    let st_targs = if st_args.len() > 1 { st_args[1..].to_vec() } else { Vec::new() };
                                                    impl_supertrait_assoc = Some((st, assoc_def, st_targs));
                                                    break;
                                                }
                                                stack.push((st, st_args));
                                            }
                                        }
                                        if impl_supertrait_assoc.is_some() {
                                            break;
                                        }
                                    }
                                }
                                break;
                            }
                            if world.kind(enc) == DefKind::Trait {
                                if let Some(assoc_def) = world.trait_assoc_ty(enc, first_name) {
                                    cur_opt = Some(assoc_projection(world, assoc_def, self.self_ty, enc));
                                    break;
                                }
                                let enc_total = world.def_params[enc as usize] as usize;
                                let enc_kinds = world.param_kinds(enc);
                                let mut sup_args = Vec::with_capacity(enc_total.max(1));
                                sup_args.push(self.self_ty);
                                for pi in 1..enc_total {
                                    sup_args.push(
                                        if enc_kinds.as_ref().and_then(|ks| ks.get(pi).copied())
                                            == Some(nanorust_export::schema::PARAM_LIFETIME)
                                        {
                                            Tys::REGION
                                        } else {
                                            world.tys.param(pi as u32)
                                        },
                                    );
                                }
                                for (st, st_args) in world.supertraits(enc, &sup_args) {
                                    if let Some(assoc_def) = world.trait_assoc_ty(st, first_name) {
                                        let st_targs = if st_args.len() > 1 { &st_args[1..] } else { &[] };
                                        cur_opt = Some(intern_assoc_alias_with_args(world, assoc_def, self.self_ty, st_targs));
                                        break;
                                    }
                                }
                                if cur_opt.is_some() {
                                    break;
                                }
                            }
                            let next = world.def_parent[enc as usize];
                            if next == enc || matches!(world.kind(next), DefKind::Mod | DefKind::Crate) {
                                break;
                            }
                            enc = next;
                        }
                        if cur_opt.is_none() {
                            let mut impls: Vec<(u32, Ty)> = world.impl_self.iter().map(|(&imp, &sty)| (imp, sty)).collect();
                            impls.sort_unstable_by_key(|&(imp, _)| imp);
                            let target_trait = impl_supertrait_assoc.as_ref().map(|&(st, _, _)| st);
                            let mut resolved_impl_ty: Option<Ty> = None;
                            let mut ambiguous = false;
                            for &(imp, imp_self) in &impls {
                                if let Some(st) = target_trait
                                    && world.impl_trait.get(&imp).is_none_or(|&(it, _)| it != st)
                                {
                                    continue;
                                }
                                let Some(&assoc_def) = world.impl_items.get(&(imp, first_sym)) else {
                                    continue;
                                };
                                if world.kind(assoc_def) != DefKind::AssocTy {
                                    continue;
                                }
                                let raw_t = world.def_ty[assoc_def as usize];
                                if raw_t.is_none() || raw_t == Tys::ERROR {
                                    continue;
                                }
                                let matched = if imp_self == self.self_ty {
                                    Some(raw_t)
                                } else {
                                    let mut binds = Vec::new();
                                    if world.match_ty(imp_self, self.self_ty, &mut binds) {
                                        let count = world.def_params[imp as usize] as usize;
                                        if binds.len() < count {
                                            binds.resize(count, Ty::NONE);
                                        }
                                        let kinds = world.param_kinds(imp);
                                        for (pi, slot) in binds.iter_mut().enumerate() {
                                            if slot.is_none() {
                                                let is_lt = kinds.as_ref().and_then(|ks| ks.get(pi).copied())
                                                    == Some(nanorust_export::schema::PARAM_LIFETIME);
                                                *slot = if is_lt { Tys::REGION } else { world.tys.param(pi as u32) };
                                            }
                                        }
                                        Some(world.subst_ty(raw_t, &binds))
                                    } else {
                                        None
                                    }
                                };
                                if let Some(t) = matched {
                                    if let Some(prev) = resolved_impl_ty {
                                        if prev != t {
                                            ambiguous = true;
                                        }
                                    } else {
                                        resolved_impl_ty = Some(t);
                                    }
                                }
                            }
                            if let Some(t) = resolved_impl_ty
                                && !ambiguous
                            {
                                cur_opt = Some(t);
                            } else if let Some((_, assoc_def, st_targs)) = impl_supertrait_assoc {
                                let alias = intern_assoc_alias_with_args(world, assoc_def, self.self_ty, &st_targs);
                                cur_opt = Some(world.normalize_deep(alias));
                            } else {
                                cur_opt = resolve_assoc_ty_on_ty(world, self.owner, self.self_ty, first_name);
                            }
                        }
                        let Some(cur) = cur_opt else {
                            return unsupported("type path kind", node);
                        };
                        let receiver = apply_assoc_args(world, cur, &first_args);
                        self.lower_assoc_path(world, &src, receiver, &segs[2..], position)
                    }
                    PathRes::Def(def)
                        if matches!(world.kind(def), DefKind::Struct | DefKind::Enum | DefKind::Union)
                            && !self.items.def_file.contains_key(&def)
                            && world.ext.def_src.contains_key(&def) =>
                    {
                        let Some(kinds) = world.param_kinds(def) else {
                            return unsupported("generics of an extern type", node);
                        };
                        let mut full = Vec::with_capacity(kinds.len());
                        let mut given = args.into_iter();
                        for (index, kind) in kinds.iter().enumerate() {
                            match *kind {
                                nanorust_export::schema::PARAM_LIFETIME => full.push(Tys::REGION),
                                nanorust_export::schema::PARAM_TYPE | nanorust_export::schema::PARAM_CONST => match given.next() {
                                    Some(arg) => full.push(arg),
                                    None => {
                                        let Some(default) = world.param_default(def, index) else {
                                            return unsupported("missing generic argument of an extern type", node);
                                        };
                                        let default = world.subst_ty(default, &full);
                                        full.push(default);
                                    }
                                },
                                _ => return unsupported("const generic argument", node),
                            }
                        }
                        if given.next().is_some() {
                            return unsupported("too many generic arguments", node);
                        }
                        Ok(world.tys.adt(def, &full))
                    }
                    PathRes::Def(def) if matches!(world.kind(def), DefKind::Struct | DefKind::Enum | DefKind::Union) => {
                        let names = self.items.params.get(&def).cloned().unwrap_or_default();
                        let mut full = Vec::with_capacity(names.len());
                        let mut given = args.into_iter();
                        for (index, name) in names.iter().enumerate() {
                            if world.syms.str(*name).starts_with('\'') {
                                full.push(Tys::REGION);
                            } else {
                                match given.next() {
                                    Some(arg) => full.push(arg),
                                    None => {
                                        let Some(default) = local_param_default(world, self.items, def, index) else {
                                            return unsupported("type with defaulted or missing generic arguments", node);
                                        };
                                        full.push(world.tys.subst(default, &full));
                                    }
                                }
                            }
                        }
                        if given.next().is_some() || full.len() as u32 != world.def_params[def as usize] {
                            return unsupported("type with defaulted or missing generic arguments", node);
                        }
                        Ok(world.tys.adt(def, &full))
                    }
                    PathRes::Def(def)
                        if world.kind(def) == DefKind::TyAlias
                            && !self.items.def_file.contains_key(&def)
                            && world.ext.def_src.contains_key(&def) =>
                    {
                        let aliased = world.ext_def_ty(def);
                        if aliased.is_none() {
                            return unsupported("extern type alias", node);
                        }
                        let kinds = world.param_kinds(def).unwrap_or_default();
                        let mut full = Vec::with_capacity(kinds.len());
                        let mut given = args.into_iter();
                        for (index, kind) in kinds.into_iter().enumerate() {
                            match kind {
                                nanorust_export::schema::PARAM_LIFETIME => full.push(Tys::REGION),
                                nanorust_export::schema::PARAM_TYPE | nanorust_export::schema::PARAM_CONST => match given.next() {
                                    Some(arg) => full.push(arg),
                                    None => {
                                        let Some(default) = world.param_default(def, index) else {
                                            return unsupported("extern type alias without its arguments", node);
                                        };
                                        let default = world.subst_ty(default, &full);
                                        full.push(default);
                                    }
                                },
                                _ => return unsupported("const generic argument", node),
                            }
                        }
                        Ok(world.subst_ty(aliased, &full))
                    }
                    PathRes::Def(def) if world.kind(def) == DefKind::TyAlias => {
                        let mut ty = world.def_ty[def as usize];
                        if ty.is_none() {
                            if let Some(lowered) = ensure_ty_alias_lowered(world, self.items, def) {
                                ty = lowered;
                            } else {
                                return unsupported("type alias used before it is lowered", node);
                            }
                        }
                        let names = self.items.params.get(&def).cloned().unwrap_or_default();
                        let mut full = Vec::with_capacity(names.len());
                        let mut given = args.into_iter();
                        for (index, name) in names.iter().enumerate() {
                            if world.syms.str(*name).starts_with('\'') {
                                full.push(Tys::REGION);
                            } else {
                                match given.next() {
                                    Some(arg) => full.push(arg),
                                    None => {
                                        let Some(default) = local_param_default(world, self.items, def, index) else {
                                            return unsupported("type alias without its arguments", node);
                                        };
                                        full.push(world.tys.subst(default, &full));
                                    }
                                }
                            }
                        }
                        if given.next().is_some() {
                            return unsupported("type alias with extra arguments", node);
                        }
                        Ok(world.subst_ty(ty, &full))
                    }
                    PathRes::Def(def) if world.kind(def) == DefKind::Const => {
                        if let Some(cv) = world.const_values.get(&def).cloned().or_else(|| world.ext_const_val(def))
                            && let Some(ty) = const_val_to_const_ty(world, &cv)
                        {
                            return Ok(ty);
                        }
                        if let Some(ty) = self.lower_const_arg(world, node) {
                            return Ok(ty);
                        }
                        unsupported("type path kind", node)
                    }
                    PathRes::Module(_) | PathRes::Def(_) if segs.len() == 1 && args.is_empty() => {
                        if let Some(kind) = K::from_prim_name(seg_name(&src, segs[0])) {
                            Ok(Tys::prim(kind))
                        } else {
                            unsupported("type path kind", node)
                        }
                    }
                    PathRes::Def(def)
                        if world.kind(def) == DefKind::Trait
                            && matches!(
                                self.items.files[self.file as usize].file.edition,
                                Some(nanorust_syntax::Edition::E2015 | nanorust_syntax::Edition::E2018)
                            ) =>
                    {
                        let trait_hash = world.def_hash.get(&def).copied().unwrap_or(def as u128);
                        let preds = vec![(0u8, trait_hash, args, None)];
                        Ok(world.intern_dyn(preds))
                    }
                    _ => unsupported("type path kind", node),
                }
            }
            N::TyFnPtr => {
                let mut inputs = Vec::new();
                let mut output = Tys::UNIT;
                for child in src.children(node) {
                    match src.kind(child) {
                        N::Param => {
                            let parts = src.children(child);
                            if parts.iter().any(|part| matches!(src.kind(*part), N::TyVarArgs | N::Variadic)) {
                                return unsupported("variadic fn pointer type", child);
                            }
                            let Some(ty_node) = parts
                                .iter()
                                .rev()
                                .copied()
                                .find(|part| src.kind(*part).category() == nanorust_syntax::Category::Ty)
                            else {
                                return unsupported("fn pointer parameter", child);
                            };
                            inputs.push(self.lower_ty(world, ty_node)?);
                        }
                        N::TyVarArgs | N::Variadic => return unsupported("variadic fn pointer type", child),
                        N::RetTy => {
                            let Some(ty_node) = src.children(child).first().copied() else {
                                return unsupported("fn pointer return type", child);
                            };
                            output = self.lower_ty(world, ty_node)?;
                        }
                        _ => {}
                    }
                }
                inputs.push(output);
                Ok(world.tys.fn_ptr(&inputs, 0))
            }
            N::TyDynTrait | N::TyBareTrait => {
                if src.kind(node) == N::TyBareTrait
                    && !matches!(
                        self.items.files[self.file as usize].file.edition,
                        Some(nanorust_syntax::Edition::E2015 | nanorust_syntax::Edition::E2018)
                    )
                {
                    return unsupported("trait object without dyn", node);
                }
                let mut preds: Vec<(u8, u128, Vec<Ty>, Option<Ty>)> = Vec::new();
                for child in src.children(node) {
                    let path = match src.kind(child) {
                        N::Path => child,
                        N::TraitBound => {
                            let Some(path) = src.children(child).into_iter().find(|c| src.kind(*c) == N::Path) else {
                                continue;
                            };
                            path
                        }
                        _ => continue,
                    };
                    let Some((PathRes::Def(trait_def), segs)) = self.resolve_path(world, path) else {
                        return unsupported("unresolved dyn trait bound", child);
                    };
                    if world.kind(trait_def) != DefKind::Trait {
                        return unsupported("non-trait dyn bound", child);
                    }
                    let trait_hash = world.def_hash.get(&trait_def).copied().unwrap_or(trait_def as u128);
                    let mut pargs = Vec::new();
                    let mut bindings: Vec<(u128, Ty)> = Vec::new();
                    let last_seg = *segs.last().expect("segment");
                    if let Some(generic) = seg_generic_args(&src, last_seg) {
                        for arg in src.children(generic) {
                            let ak = src.kind(arg);
                            if ak == N::ConstArg {
                                if let Some(cty) = self.lower_const_arg(world, arg) {
                                    pargs.push(cty);
                                } else {
                                    return unsupported("generic argument kind", arg);
                                }
                            } else if ak.category() == nanorust_syntax::Category::Ty {
                                let ty = match self.lower_ty(world, arg) {
                                    Ok(t) => t,
                                    Err(err) => match self.lower_const_arg(world, arg) {
                                        Some(cty) => cty,
                                        None => return Err(err),
                                    },
                                };
                                pargs.push(ty);
                            } else if ak == N::Constraint {
                                let aname = src.ident(src.lo(arg));
                                let Some(ty_node) = src
                                    .children(arg)
                                    .into_iter()
                                    .find(|c| src.kind(*c).category() == nanorust_syntax::Category::Ty)
                                else {
                                    return unsupported("assoc binding without type", arg);
                                };
                                let rhs = self.lower_ty(world, ty_node)?;
                                let mut assoc = world.trait_assoc_ty(trait_def, aname);
                                if assoc.is_none() {
                                    for (owner, _) in world.supertraits(trait_def, &[]) {
                                        if let Some(def) = world.trait_assoc_ty(owner, aname) {
                                            if assoc.is_some_and(|prev| prev != def) {
                                                return unsupported("ambiguous dyn associated type", arg);
                                            }
                                            assoc = Some(def);
                                        }
                                    }
                                }
                                let Some(adef) = assoc else {
                                    return unsupported("unresolved dyn associated type", arg);
                                };
                                let ahash = world.def_hash.get(&adef).copied().unwrap_or(adef as u128);
                                bindings.push((ahash, rhs));
                            }
                        }
                    } else {
                        let mut ignore_proj = Vec::new();
                        let mut ignore_bounds = Vec::new();
                        let fn_args = lower_trait_bound_args(
                            world,
                            self,
                            &src,
                            last_seg,
                            Ty::NONE,
                            trait_def,
                            &mut ignore_bounds,
                            &mut ignore_proj,
                            false,
                        )?;
                        if !fn_args.is_empty() {
                            pargs.push(fn_args[0]);
                            if let Some(&out_ty) = fn_args.get(1) {
                                let Some(adef) = world
                                    .lang_def("fn_once")
                                    .and_then(|owner| world.trait_assoc_ty(owner, "Output"))
                                    .or_else(|| world.trait_assoc_ty(trait_def, "Output"))
                                    .or_else(|| {
                                        matches!(world.name(trait_def), "Fn" | "FnMut")
                                            .then(|| world.path_def("core::ops::function::FnOnce"))
                                            .flatten()
                                            .and_then(|fo| world.trait_assoc_ty(fo, "Output"))
                                    })
                                else {
                                    return unsupported("dyn Fn output", child);
                                };
                                let ahash = world.def_hash.get(&adef).copied().unwrap_or(adef as u128);
                                bindings.push((ahash, out_ty));
                            }
                        }
                    }
                    preds.push((0u8, trait_hash, pargs.clone(), None));
                    for (ahash, rhs) in bindings {
                        preds.push((1u8, ahash, pargs.clone(), Some(rhs)));
                    }
                }
                if preds.is_empty() {
                    return unsupported("empty dyn trait type", node);
                }
                Ok(world.intern_dyn(preds))
            }
            N::TyImplTrait
                if matches!(position, TyPosition::Return)
                    && self.owner != NONE
                    && matches!(world.kind(self.owner), DefKind::Fn | DefKind::AssocFn) =>
            {
                let def = self.owner;
                let name = world.syms.intern(&format!("__opaque_{def}_{node}"));
                let opaque_def = world.add_def(DefKind::Opaque, name, def, node);
                world.tys.opaque_defs.insert(opaque_def);
                let pcount = world.def_params[def as usize];
                world.def_params[opaque_def as usize] = pcount;
                let p_args: Vec<Ty> = (0..pcount).map(|i| world.tys.param(i)).collect();
                let opaque_ty = world.tys.adt(opaque_def, &p_args);
                let mut obounds = Vec::new();
                let mut oproj = Vec::new();
                for bchild in src.children(node) {
                    if src.kind(bchild) != N::TraitBound {
                        continue;
                    }
                    let Some(path) = src.children(bchild).into_iter().find(|c| src.kind(*c) == N::Path) else {
                        continue;
                    };
                    let Some((trait_def, last_seg)) = resolve_bound_trait(world, self, &src, path) else {
                        return unsupported("unresolved impl Trait bound", bchild);
                    };
                    let mut proj_tmp = Vec::new();
                    let mut ignore_b = Vec::new();
                    let bargs = lower_trait_bound_args(
                        world,
                        self,
                        &src,
                        last_seg,
                        opaque_ty,
                        trait_def,
                        &mut ignore_b,
                        &mut proj_tmp,
                        false,
                    )?;
                    obounds.push((trait_def, bargs));
                    for (_, td, asym, eq_ty) in proj_tmp {
                        oproj.push((td, asym, eq_ty));
                    }
                }
                std::sync::Arc::make_mut(&mut world.opaque_owner).insert(opaque_def, def);
                std::sync::Arc::make_mut(&mut world.opaque_bounds).insert(opaque_def, obounds);
                std::sync::Arc::make_mut(&mut world.opaque_proj).insert(opaque_def, oproj);
                Ok(opaque_ty)
            }
            N::TyImplTrait => {
                let TyPosition::Parameter { bounds, projections } = position else {
                    return unsupported("trait object or impl trait type", node);
                };
                let param_ty = implicit_type_param(world, self.owner);
                for child in src.children(node) {
                    if src.kind(child) != N::TraitBound || src.tok(src.lo(child)) == T::Question {
                        continue;
                    }
                    let Some(path) = src.children(child).into_iter().find(|c| src.kind(*c) == N::Path) else {
                        continue;
                    };
                    let Some((trait_def, last_seg)) = resolve_bound_trait(world, self, &src, path) else {
                        return unsupported("unresolved impl Trait bound", child);
                    };
                    let args = lower_trait_bound_args(world, self, &src, last_seg, param_ty, trait_def, bounds, projections, true)?;
                    bounds.push((param_ty, trait_def, args));
                }
                Ok(param_ty)
            }
            N::TyInfer => unsupported("inferred type in an item signature", node),
            _ => unsupported("type syntax", node),
        }
    }
}

fn collect_strict() -> bool {
    static STRICT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *STRICT.get_or_init(|| std::env::var_os("NANORUST_FRONT_STRICT").is_some_and(|v| v == "1" || v == "true"))
}

pub fn lower_signatures(world: &mut World, items: &mut Items) -> R<()> {
    let mut pending = std::mem::take(&mut items.pending);
    pending.sort();
    if world.def_kind.len() > 500
        && let Some(ref only_set) = items.lazy_only
    {
        let only_names: std::collections::BTreeSet<&str> = only_set.iter().map(|k| key_item_name(k)).collect();
        let mut keep_impls: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
        let mut keep_defs: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
        for &(def, file) in &pending {
            let kind = world.kind(def);
            if kind == DefKind::Impl {
                let node = world.def_node[def as usize];
                let src = items.files[file as usize].src();
                let has_for = (src.lo(node)..src.hi(node)).any(|t| src.tok(t) == T::KwFor);
                if has_for {
                    keep_impls.insert(def);
                }
                continue;
            }
            let name = world.name(def);
            let is_target = only_names.contains(name) && items.def_key(world, def).is_some_and(|k| only_set.contains(&k));
            if is_target || items.referenced_idents.contains(name) {
                keep_defs.insert(def);
                let parent = world.def_parent[def as usize];
                if parent != NONE && world.kind(parent) == DefKind::Impl {
                    keep_impls.insert(parent);
                }
            } else if !matches!(kind, DefKind::Fn | DefKind::AssocFn) {
                keep_defs.insert(def);
            }
        }
        for &(def, _) in &pending {
            if world.kind(def) == DefKind::AssocFn {
                let parent = world.def_parent[def as usize];
                if parent != NONE && keep_impls.contains(&parent) {
                    keep_defs.insert(def);
                }
            }
        }
        pending.retain(|&(def, _)| match world.kind(def) {
            DefKind::Impl => keep_impls.contains(&def),
            DefKind::Fn | DefKind::AssocFn => keep_defs.contains(&def),
            _ => true,
        });
    }
    for (def, file) in &pending {
        if matches!(world.kind(*def), DefKind::Struct | DefKind::Enum | DefKind::Union)
            && !world.ext.def_src.contains_key(def)
            && world.def_ty[*def as usize].is_none()
        {
            world.def_ty[*def as usize] = Tys::ERROR;
        }
        let node = world.def_node[*def as usize];
        let names_kinds = generic_param_names_and_kinds(&items.files[*file as usize].src(), node);
        let mut params: Vec<u32> = Vec::new();
        let mut kinds: Vec<u8> = Vec::new();
        let parent = world.def_parent[*def as usize];
        if world.kind(*def) == DefKind::Trait {
            params.push(world.syms.intern("Self"));
            kinds.push(nanorust_export::schema::PARAM_TYPE);
        }
        if matches!(world.kind(*def), DefKind::AssocFn | DefKind::AssocConst | DefKind::AssocTy)
            && let Some(inherited) = items.params.get(&parent)
        {
            params.extend(inherited);
            if let Some(pk) = world.def_param_kinds.get(&parent) {
                kinds.extend(pk);
            } else {
                kinds.resize(kinds.len() + inherited.len(), nanorust_export::schema::PARAM_TYPE);
            }
        }
        for (name, kind) in names_kinds {
            params.push(world.syms.intern(&name));
            kinds.push(kind);
        }
        world.def_params[*def as usize] = params.len() as u32;
        if kinds.iter().any(|&k| k != nanorust_export::schema::PARAM_TYPE) {
            let start = world.ext.param_kinds_pool.len() as u32;
            world.ext.param_kinds_pool.extend_from_slice(&kinds);
            world.ext.param_kinds_ranges.insert(*def, (start, kinds.len() as u16));
            std::sync::Arc::make_mut(&mut world.def_param_kinds).insert(*def, kinds);
        }
        items.params.insert(*def, params);
    }
    for (def, file) in &pending {
        if matches!(world.kind(*def), DefKind::Impl | DefKind::Trait) {
            let _ = collect_bounds(world, items, *def, *file);
        }
    }
    for &(def, file) in &pending {
        if world.kind(def) == DefKind::Enum {
            let src = items.files[file as usize].src();
            let module = module_of(world, def);
            let variants = world.def_variants[def as usize].clone();
            let mut next_discr: u128 = 0;
            let mut discrs = Vec::with_capacity(variants.len());
            let mut ok = true;
            for &variant in &variants {
                let vnode = world.def_node[variant as usize];
                if let Some(discr) = src.children(vnode).into_iter().find(|c| src.kind(*c) == N::Discriminant) {
                    let expr = src.children(discr)[0];
                    let Some(ConstVal::Int(value)) = eval_const(world, items, file, module, expr, 0) else {
                        ok = false;
                        break;
                    };
                    next_discr = value;
                }
                discrs.push(next_discr);
                next_discr = next_discr.wrapping_add(1);
            }
            if ok {
                for (&variant, discr) in variants.iter().zip(discrs) {
                    world.def_discr[variant as usize] = discr;
                }
            }
        }
    }
    let mut remaining_aliases: Vec<(u32, u32)> = pending
        .iter()
        .copied()
        .filter(|(def, _)| matches!(world.kind(*def), DefKind::TyAlias))
        .collect();
    let const_defs: Vec<(u32, u32)> = pending
        .iter()
        .copied()
        .filter(|(def, _)| {
            matches!(world.kind(*def), DefKind::Const | DefKind::AssocConst | DefKind::Static)
                && (items.lazy_only.is_none() || items.referenced_idents.contains(world.name(*def)))
        })
        .collect();
    for _round in 0..12 {
        let mut progress = false;
        for &(def, file) in &const_defs {
            if !world.const_values.contains_key(&def) && try_eval_const_def(world, items, def, file) {
                progress = true;
            }
        }
        let mut next = Vec::new();
        for (def, file) in remaining_aliases {
            if !world.def_ty[def as usize].is_none() {
                progress = true;
                continue;
            }
            if lower_signature(world, items, def, file).is_ok() {
                progress = true;
            } else {
                next.push((def, file));
            }
        }
        remaining_aliases = next;
        if !progress || remaining_aliases.is_empty() {
            break;
        }
    }
    let mut deferred_aliases: Vec<(u32, u32)> = remaining_aliases;
    for &(def, file) in &const_defs {
        if !world.const_values.contains_key(&def) {
            try_eval_const_def(world, items, def, file);
        }
    }
    let mut remaining_impls: Vec<(u32, u32)> = pending
        .iter()
        .copied()
        .filter(|(def, _)| world.kind(*def) == DefKind::Impl)
        .collect();
    let mut remaining_assoc_tys: Vec<(u32, u32)> = pending
        .iter()
        .copied()
        .filter(|(def, _)| world.kind(*def) == DefKind::AssocTy)
        .collect();
    let mut bounds_refreshed = false;
    for _round in 0..8 {
        let mut progress = false;
        let mut impl_progressed = false;
        let mut next_impls = Vec::new();
        for (def, file) in remaining_impls {
            if lower_signature(world, items, def, file).is_ok() {
                progress = true;
                impl_progressed = true;
            } else {
                next_impls.push((def, file));
            }
        }
        remaining_impls = next_impls;
        if impl_progressed || !bounds_refreshed {
            bounds_refreshed = true;
            for (def, file) in &pending {
                let k = world.kind(*def);
                if matches!(k, DefKind::Trait | DefKind::AssocTy) {
                    std::sync::Arc::make_mut(&mut world.bounds).remove(def);
                    std::sync::Arc::make_mut(&mut world.proj_bounds).remove(def);
                    let _ = collect_bounds(world, items, *def, *file);
                }
            }
            for (def, file) in &pending {
                let k = world.kind(*def);
                if matches!(k, DefKind::Impl) {
                    std::sync::Arc::make_mut(&mut world.bounds).remove(def);
                    std::sync::Arc::make_mut(&mut world.proj_bounds).remove(def);
                    let _ = collect_bounds(world, items, *def, *file);
                }
            }
        }
        let mut next_assoc_tys = Vec::new();
        for (def, file) in remaining_assoc_tys {
            if lower_signature(world, items, def, file).is_ok() {
                progress = true;
            } else {
                next_assoc_tys.push((def, file));
            }
        }
        remaining_assoc_tys = next_assoc_tys;
        let mut next_aliases = Vec::new();
        for (def, file) in deferred_aliases {
            if !world.def_ty[def as usize].is_none() {
                progress = true;
                continue;
            }
            if lower_signature(world, items, def, file).is_ok() {
                progress = true;
            } else {
                next_aliases.push((def, file));
            }
        }
        deferred_aliases = next_aliases;
        for &(def, file) in &const_defs {
            if !world.const_values.contains_key(&def) && try_eval_const_def(world, items, def, file) {
                progress = true;
            }
        }
        if !progress || (remaining_impls.is_empty() && remaining_assoc_tys.is_empty() && deferred_aliases.is_empty()) {
            break;
        }
    }
    for (def, file) in remaining_impls.into_iter().chain(remaining_assoc_tys).chain(deferred_aliases) {
        if world.kind(def) == DefKind::TyAlias && !world.def_ty[def as usize].is_none() {
            continue;
        }
        if let Err(error) = lower_signature(world, items, def, file) {
            if collect_strict() && !world.ext.recs.is_empty() {
                let path = items.files.get(file as usize).map(|f| f.path.as_str()).unwrap_or("<unknown>");
                let item = world.name(def);
                panic!("NANORUST_FRONT_STRICT collect failure in {path} item {item}: {error:?}");
            }
            items.signature_errors.push((def, error));
            world.def_ty[def as usize] = Ty::NONE;
        }
    }
    for (def, file) in &pending {
        let k = world.kind(*def);
        if matches!(
            k,
            DefKind::Fn | DefKind::AssocFn | DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::TyAlias
        ) {
            let _ = collect_bounds(world, items, *def, *file);
        }
    }
    for _round in 0..8 {
        let mut progress = false;
        for &(def, file) in &const_defs {
            if !world.const_values.contains_key(&def) && try_eval_const_def(world, items, def, file) {
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
    for (def, file) in &pending {
        let kind = world.kind(*def);
        if matches!(kind, DefKind::TyAlias | DefKind::Impl | DefKind::AssocTy) {
            continue;
        }
        if world.ext.def_src.contains_key(def) && matches!(kind, DefKind::Fn | DefKind::AssocFn) && !world.ext_def_ty(*def).is_none() {
            continue;
        }
        if let Err(error) = lower_signature(world, items, *def, *file) {
            if collect_strict() && !world.ext.recs.is_empty() {
                let path = items.files.get(*file as usize).map(|f| f.path.as_str()).unwrap_or("<unknown>");
                let item = world.name(*def);
                panic!("NANORUST_FRONT_STRICT collect failure in {path} item {item}: {error:?}");
            }
            items.signature_errors.push((*def, error));
            world.def_ty[*def as usize] = if matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Union) {
                Tys::ERROR
            } else {
                Ty::NONE
            };
        } else if matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Union)
            && !world.ext.def_src.contains_key(def)
            && world.def_ty[*def as usize] == Tys::ERROR
        {
            world.def_ty[*def as usize] = Ty::NONE;
        }
    }
    if !world.const_exprs.is_empty() {
        let mut imp_keys: Vec<u32> = world.impl_self.keys().copied().collect();
        imp_keys.sort_unstable();
        for imp in imp_keys {
            if let Some(&sty) = world.impl_self.get(&imp)
                && world.tys.has_alias(sty)
            {
                let norm = world.normalize_deep(sty);
                if norm != sty {
                    std::sync::Arc::make_mut(&mut world.impl_self).insert(imp, norm);
                }
            }
            if let Some((td, args)) = world.impl_trait.get(&imp).cloned()
                && args.iter().any(|&a| world.tys.has_alias(a))
            {
                let norm_args: Vec<Ty> = args.into_iter().map(|a| world.normalize_deep(a)).collect();
                std::sync::Arc::make_mut(&mut world.impl_trait).insert(imp, (td, norm_args));
            }
        }
    }
    let by_adt = std::sync::Arc::make_mut(&mut world.trait_impls_by_adt);
    let non_adt = std::sync::Arc::make_mut(&mut world.trait_impls_non_adt);
    let mut traits = world.trait_impls.keys().copied().collect::<Vec<_>>();
    traits.sort_unstable();
    for trait_def in traits {
        for &imp in &world.trait_impls[&trait_def] {
            if let Some(&self_ty) = world.impl_self.get(&imp) {
                if world.tys.kind(self_ty) == K::Adt {
                    let v = by_adt.entry((trait_def, world.tys.a(self_ty))).or_default();
                    if !v.contains(&imp) {
                        v.push(imp);
                    }
                } else {
                    let v = non_adt.entry(trait_def).or_default();
                    if !v.contains(&imp) {
                        v.push(imp);
                    }
                }
            }
        }
    }
    if !world.const_exprs.is_empty() {
        for &(def, _) in &pending {
            let ty = world.def_ty[def as usize];
            if !ty.is_none() && world.tys.has_alias(ty) {
                world.def_ty[def as usize] = world.normalize_deep(ty);
            }
            if matches!(world.kind(def), DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Variant)
                && world.def_fields[def as usize]
                    .iter()
                    .any(|f| !f.ty.is_none() && world.tys.has_alias(f.ty))
            {
                let mut fields = world.def_fields[def as usize].clone();
                for f in &mut fields {
                    if !f.ty.is_none() && world.tys.has_alias(f.ty) {
                        f.ty = world.normalize_deep(f.ty);
                    }
                }
                world.def_fields[def as usize] = fields;
            }
        }
    }
    let mut default_assoc_consts: Vec<(u32, u32, u32, u32)> = Vec::new();
    let mut local_trait_impls: Vec<(u32, u32, Ty)> = world
        .impl_trait
        .iter()
        .filter_map(|(&imp, &(td, _))| {
            let sty = world.impl_self.get(&imp).copied()?;
            (!world.tys.has_param(sty)).then_some((imp, td, sty))
        })
        .collect();
    local_trait_impls.sort_unstable_by_key(|&(imp, _, _)| imp);
    for (imp, td, sty) in local_trait_impls {
        let mut tconsts: Vec<(u32, u32)> = world
            .trait_items
            .iter()
            .filter_map(|(&(t, sym), &mdef)| (t == td && world.kind(mdef) == DefKind::AssocConst).then_some((sym, mdef)))
            .collect();
        tconsts.sort_unstable_by_key(|&(sym, mdef)| (mdef, sym));
        for (sym, tc_def) in tconsts {
            if world.impl_items.contains_key(&(imp, sym)) {
                continue;
            }
            let Some(&tc_file) = items.def_file.get(&tc_def) else {
                continue;
            };
            let tc_node = world.def_node[tc_def as usize];
            let has_expr = items.files[tc_file as usize]
                .src()
                .children(tc_node)
                .into_iter()
                .any(|c| items.files[tc_file as usize].src().kind(c).category() == nanorust_syntax::Category::Expr);
            if !has_expr {
                continue;
            }
            let synth = world.add_def(DefKind::AssocConst, sym, imp, tc_node);
            let tc_ty = world.def_ty[tc_def as usize];
            if !tc_ty.is_none() {
                let sub_ty = world.tys.subst(tc_ty, &[sty]);
                world.def_ty[synth as usize] = world.normalize_deep(sub_ty);
            }
            std::sync::Arc::make_mut(&mut world.impl_items).insert((imp, sym), synth);
            default_assoc_consts.push((synth, tc_def, tc_file, imp));
        }
    }
    for _round in 0..8 {
        let mut progress = false;
        for &(def, file) in &const_defs {
            if !world.const_values.contains_key(&def) && try_eval_const_def(world, items, def, file) {
                progress = true;
            }
        }
        for &(synth, tc_def, tc_file, imp) in &default_assoc_consts {
            if world.const_values.contains_key(&synth) {
                continue;
            }
            let Some(&sty) = world.impl_self.get(&imp) else {
                continue;
            };
            let tc_node = world.def_node[tc_def as usize];
            let expr = {
                let src = items.files[tc_file as usize].src();
                src.children(tc_node)
                    .into_iter()
                    .find(|&c| src.kind(c).category() == nanorust_syntax::Category::Expr)
            };
            let Some(expr) = expr else {
                continue;
            };
            let tc_mod = module_of(world, tc_def);
            let prev = CTFE_EXPECTED_TY.with(|cell| cell.replace(world.def_ty[synth as usize]));
            let value = eval_const_with_self(world, items, tc_file, tc_mod, sty, expr, 0);
            CTFE_EXPECTED_TY.with(|cell| cell.set(prev));
            if let Some(val) = value {
                std::sync::Arc::make_mut(&mut world.const_values).insert(synth, val);
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
    let by_method = std::sync::Arc::make_mut(&mut world.trait_impls_by_method);
    for (&(imp, msym), &mdef) in world.impl_items.iter() {
        if world.impl_trait.contains_key(&imp) && world.def_kind[mdef as usize] == DefKind::AssocFn {
            by_method.entry(msym).or_default().push(imp);
        }
    }
    for v in by_method.values_mut() {
        v.sort_unstable();
        v.dedup();
    }
    world.preload_ext_opaque_meta();
    world.sync_nrx_meta();
    Ok(())
}

thread_local! {
    static ALIAS_LOWER_STACK: std::cell::RefCell<Vec<u32>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub fn ensure_ty_alias_lowered(world: &mut World, items: &Items, def: u32) -> Option<Ty> {
    let cur = world.def_ty[def as usize];
    if !cur.is_none() {
        return (cur != Tys::ERROR).then_some(cur);
    }
    if !items.def_file.contains_key(&def) {
        let ext = world.ext_def_ty(def);
        return (!ext.is_none() && ext != Tys::ERROR).then_some(ext);
    }
    let file = *items.def_file.get(&def)?;
    if lower_signature(world, items, def, file).is_ok() {
        let lowered = world.def_ty[def as usize];
        if !lowered.is_none() && lowered != Tys::ERROR {
            return Some(lowered);
        }
    }
    None
}

fn lower_signature(world: &mut World, items: &Items, def: u32, file: u32) -> R<()> {
    let node = world.def_node[def as usize];
    let kind = world.kind(def);
    let parent = world.def_parent[def as usize];
    let self_ty = if matches!(kind, DefKind::AssocFn | DefKind::AssocConst | DefKind::AssocTy) && world.kind(parent) == DefKind::Trait {
        world.tys.param(0)
    } else if matches!(kind, DefKind::AssocFn | DefKind::AssocConst | DefKind::AssocTy) {
        world.impl_self.get(&parent).copied().unwrap_or(Ty::NONE)
    } else if matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Union) {
        let count = world.def_params[def as usize];
        let args: Vec<Ty> = (0..count).map(|index| world.tys.param(index)).collect();
        world.tys.adt(def, &args)
    } else {
        Ty::NONE
    };
    let body_scope = items.body_scopes.get(&def).map(Vec::as_slice).unwrap_or(&[]);
    let cx = TyCx {
        items,
        module: module_of(world, def),
        self_ty,
        params: items.params.get(&def).cloned().unwrap_or_default(),
        file,
        body_scope,
        owner: def,
    };
    let src = items.files[file as usize].src();
    match kind {
        DefKind::Fn | DefKind::AssocFn => {
            let mut inputs = Vec::new();
            let mut output = Tys::UNIT;
            let mut is_variadic = false;
            let mut extra_bounds: Vec<(Ty, u32, Vec<Ty>)> = Vec::new();
            let mut extra_proj: Vec<(Ty, u32, u32, Ty)> = Vec::new();
            for child in src.children(node) {
                match src.kind(child) {
                    N::SelfParam => {
                        if self_ty.is_none() {
                            return unsupported("self parameter outside an impl", child);
                        }
                        let typed = src
                            .children(child)
                            .into_iter()
                            .find(|&node| src.kind(node).category() == nanorust_syntax::Category::Ty);
                        let ty = if let Some(explicit) = typed {
                            cx.lower_ty(world, explicit)?
                        } else if src.tok(src.after_attrs(child)) == T::And {
                            let mutable = (src.lo(child)..src.hi(child)).any(|token| src.tok(token) == T::KwMut);
                            world.tys.reference(self_ty, mutable)
                        } else {
                            self_ty
                        };
                        world.def_has_self.insert(def);
                        inputs.push(ty);
                    }
                    N::Param => {
                        let parts = src.children(child);
                        let mut position = TyPosition::Parameter {
                            bounds: &mut extra_bounds,
                            projections: &mut extra_proj,
                        };
                        let ty = cx.lower_ty_inner(world, *parts.last().expect("parameter type"), &mut position)?;
                        inputs.push(ty);
                    }
                    N::Variadic => {
                        is_variadic = true;
                    }
                    N::RetTy => {
                        let ret_node = src.children(child)[0];
                        if src.kind(ret_node) == N::TyImplTrait {
                            let name = world.syms.intern(&format!("__opaque_{def}"));
                            let opaque_def = world.add_def(DefKind::Opaque, name, def, ret_node);
                            world.tys.opaque_defs.insert(opaque_def);
                            let pcount = world.def_params[def as usize];
                            world.def_params[opaque_def as usize] = pcount;
                            let p_args: Vec<Ty> = (0..pcount).map(|i| world.tys.param(i)).collect();
                            let opaque_ty = world.tys.adt(opaque_def, &p_args);
                            let mut obounds = Vec::new();
                            let mut oproj = Vec::new();
                            for bchild in src.children(ret_node) {
                                if src.kind(bchild) != N::TraitBound {
                                    continue;
                                }
                                let Some(path) = src.children(bchild).into_iter().find(|c| src.kind(*c) == N::Path) else {
                                    continue;
                                };
                                let Some((trait_def, last_seg)) = resolve_bound_trait(world, &cx, &src, path) else {
                                    return unsupported("unresolved impl Trait bound", bchild);
                                };
                                let mut proj_tmp = Vec::new();
                                let mut ignore_b = Vec::new();
                                let bargs = lower_trait_bound_args(
                                    world,
                                    &cx,
                                    &src,
                                    last_seg,
                                    opaque_ty,
                                    trait_def,
                                    &mut ignore_b,
                                    &mut proj_tmp,
                                    false,
                                )?;
                                obounds.push((trait_def, bargs));
                                for (_, td, asym, eq_ty) in proj_tmp {
                                    oproj.push((td, asym, eq_ty));
                                }
                            }
                            std::sync::Arc::make_mut(&mut world.opaque_owner).insert(opaque_def, def);
                            std::sync::Arc::make_mut(&mut world.opaque_bounds).insert(opaque_def, obounds);
                            std::sync::Arc::make_mut(&mut world.opaque_proj).insert(opaque_def, oproj);
                            output = opaque_ty;
                        } else {
                            output = cx.lower_ty_in_ret(world, ret_node)?;
                        }
                    }
                    _ => {}
                }
            }
            let is_async = (src.after_attrs(node)..src.hi(node))
                .take_while(|&token| src.tok(token) != T::KwFn)
                .any(|token| src.tok(token) == T::KwAsync);
            if is_async && !world.async_fns.contains(&def) {
                std::sync::Arc::make_mut(&mut world.async_fns).insert(def);
                if world.tys.kind(output) == K::Adt && world.kind(world.tys.a(output)) == DefKind::Opaque {
                    let opaque_def = world.tys.a(output);
                    let out_ty = world
                        .opaque_proj
                        .get(&opaque_def)
                        .and_then(|projs| projs.first().map(|p| p.2))
                        .unwrap_or(Tys::UNIT);
                    std::sync::Arc::make_mut(&mut world.async_opaque).insert(def, opaque_def);
                    std::sync::Arc::make_mut(&mut world.async_output).insert(def, out_ty);
                    if !world.opaque_owner.contains_key(&opaque_def) {
                        std::sync::Arc::make_mut(&mut world.opaque_owner).insert(opaque_def, def);
                    }
                } else {
                    let name = world.syms.intern(&format!("__async_{def}"));
                    let opaque_def = world.add_def(DefKind::Opaque, name, def, node);
                    world.tys.opaque_defs.insert(opaque_def);
                    let pcount = world.def_params[def as usize];
                    world.def_params[opaque_def as usize] = pcount;
                    let p_args: Vec<Ty> = (0..pcount).map(|i| world.tys.param(i)).collect();
                    let opaque_ty = world.tys.adt(opaque_def, &p_args);
                    if let Some(future_def) = world
                        .lang_def("future_trait")
                        .or_else(|| world.path_def("core::future::future::Future"))
                        .or_else(|| world.path_def("core::future::Future"))
                    {
                        let out_sym = world.syms.intern("Output");
                        std::sync::Arc::make_mut(&mut world.opaque_bounds).insert(opaque_def, vec![(future_def, Vec::new())]);
                        std::sync::Arc::make_mut(&mut world.opaque_proj).insert(opaque_def, vec![(future_def, out_sym, output)]);
                    }
                    std::sync::Arc::make_mut(&mut world.opaque_owner).insert(opaque_def, def);
                    std::sync::Arc::make_mut(&mut world.async_opaque).insert(def, opaque_def);
                    std::sync::Arc::make_mut(&mut world.async_output).insert(def, output);
                    output = opaque_ty;
                }
            }
            inputs.push(output);
            let flags = if is_variadic { crate::ty::FN_PTR_VARIADIC } else { 0 };
            world.def_ty[def as usize] = world.tys.fn_ptr(&inputs, flags);
            if !extra_bounds.is_empty() {
                std::sync::Arc::make_mut(&mut world.bounds)
                    .entry(def)
                    .or_default()
                    .extend(extra_bounds);
            }
            if !extra_proj.is_empty() {
                std::sync::Arc::make_mut(&mut world.proj_bounds)
                    .entry(def)
                    .or_default()
                    .extend(extra_proj);
            }
        }
        DefKind::Struct | DefKind::Union => {
            world.def_fields[def as usize] = lower_fields(world, &cx, &src, node)?;
        }
        DefKind::Enum => {
            if let Some(repr) = enum_repr_attr(&src, node) {
                std::sync::Arc::make_mut(&mut world.def_repr).insert(def, repr);
            }
            let mut next_discr: u128 = 0;
            for variant in world.def_variants[def as usize].clone() {
                let variant_node = world.def_node[variant as usize];
                let fields = lower_fields(world, &cx, &src, variant_node)?;
                world.def_fields[variant as usize] = fields;
                if let Some(discr) = src
                    .children(variant_node)
                    .into_iter()
                    .find(|child| src.kind(*child) == N::Discriminant)
                {
                    let expr = src.children(discr)[0];
                    let Some(ConstVal::Int(value)) = eval_const(world, items, file, module_of(world, def), expr, 0) else {
                        return unsupported("enum discriminant that is not a literal", discr);
                    };
                    next_discr = value;
                }
                world.def_discr[variant as usize] = next_discr;
                next_discr = next_discr.wrapping_add(1);
            }
        }
        DefKind::Const | DefKind::Static | DefKind::AssocConst => {
            let ty_node = src
                .children(node)
                .into_iter()
                .find(|child| src.kind(*child).category() == nanorust_syntax::Category::Ty);
            let Some(ty_node) = ty_node else {
                return unsupported("const without a type", node);
            };
            world.def_ty[def as usize] = cx.lower_ty(world, ty_node)?;
            if kind == DefKind::Static
                && let Some(init) = src
                    .children(node)
                    .into_iter()
                    .find(|child| src.kind(*child).category() == nanorust_syntax::Category::Expr)
                && src.kind(init) == N::ExprCall
            {
                let call_ch = src.children(init);
                if call_ch.len() == 2
                    && src.kind(call_ch[0]) == N::ExprPath
                    && src.ident(src.lo(call_ch[0])) == "__nr_tls"
                    && src.kind(call_ch[1]) == N::ExprPath
                {
                    let init_name = src.ident(src.lo(call_ch[1]));
                    if let Some(sym) = world.syms.get(init_name)
                        && let Some(init_fn) = body_scope
                            .iter()
                            .rev()
                            .find_map(|&(name, item, is_type)| (name == sym && !is_type && world.kind(item) == DefKind::Fn).then_some(item))
                            .or_else(|| world.values_ns.get(&(cx.module, sym)).copied())
                    {
                        std::sync::Arc::make_mut(&mut world.tls_statics).insert(def, init_fn);
                    }
                }
            }
            if kind == DefKind::Static {
                let sty = world.def_ty[def as usize];
                if world.tys.kind(sty) == K::Adt
                    && world.path_small(world.tys.a(sty)).ends_with("::LazyLock")
                    && !world.tys.args_of(sty).is_empty()
                {
                    let inner_ty = world.tys.arg(sty, 0);
                    if let Some(ConstVal::Tuple(elems)) = world.const_values.get(&def)
                        && elems.len() == 2
                        && matches!(elems[0], ConstVal::StdInit(StdInitKind::OnceLock))
                        && let ConstVal::Struct(init_fn, _) = elems[1]
                    {
                        world.def_ty[init_fn as usize] = world.tys.fn_ptr(&[inner_ty], 0);
                    } else if let Some(init) = src
                        .children(node)
                        .into_iter()
                        .find(|child| src.kind(*child).category() == nanorust_syntax::Category::Expr)
                        && src.kind(init) == N::ExprCall
                    {
                        let call_ch = src.children(init);
                        if call_ch.len() == 2
                            && src.kind(call_ch[0]) == N::ExprPath
                            && src.kind(call_ch[1]) == N::ExprPath
                            && let Some(&callee_p) = src.children(call_ch[0]).first()
                            && let Some(&arg_p) = src.children(call_ch[1]).first()
                        {
                            let csegs = segments(&src, callee_p);
                            if csegs.len() >= 2
                                && seg_name(&src, csegs[csegs.len() - 1]) == "new"
                                && seg_name(&src, csegs[csegs.len() - 2]) == "LazyLock"
                                && let Some(fdef) = lazy_initializer_path(world, items, cx.module, &src, arg_p, inner_ty)
                                && matches!(world.kind(fdef), DefKind::Fn | DefKind::AssocFn)
                            {
                                std::sync::Arc::make_mut(&mut world.const_values).insert(
                                    def,
                                    ConstVal::Tuple(vec![ConstVal::StdInit(StdInitKind::OnceLock), ConstVal::Struct(fdef, Vec::new())]),
                                );
                            }
                        }
                    }
                }
            }
            if matches!(kind, DefKind::Const | DefKind::AssocConst)
                && !world.const_values.contains_key(&def)
                && let Some(init_expr) = src
                    .children(node)
                    .into_iter()
                    .find(|child| src.kind(*child).category() == nanorust_syntax::Category::Expr)
                && let Some(expr_ty) = cx.lower_const_arg(world, init_expr)
            {
                std::sync::Arc::make_mut(&mut world.const_exprs).insert(def, expr_ty);
            }
            items_body_const(def);
        }
        DefKind::TyAlias => {
            let cyclic = ALIAS_LOWER_STACK.with(|stack| {
                let mut s = stack.borrow_mut();
                if s.contains(&def) {
                    true
                } else {
                    s.push(def);
                    false
                }
            });
            if cyclic {
                return unsupported("cyclic type alias", node);
            }
            struct AliasStackGuard;
            impl Drop for AliasStackGuard {
                fn drop(&mut self) {
                    ALIAS_LOWER_STACK.with(|stack| {
                        stack.borrow_mut().pop();
                    });
                }
            }
            let _guard = AliasStackGuard;
            let ty_node = src
                .children(node)
                .into_iter()
                .find(|child| src.kind(*child).category() == nanorust_syntax::Category::Ty);
            if let Some(ty_node) = ty_node {
                world.def_ty[def as usize] = cx.lower_ty(world, ty_node)?;
            }
        }
        DefKind::AssocTy => {
            let ty_node = src
                .children(node)
                .into_iter()
                .find(|child| src.kind(*child).category() == nanorust_syntax::Category::Ty);
            if let Some(ty_node) = ty_node {
                world.def_ty[def as usize] = cx.lower_ty(world, ty_node)?;
            }
        }
        DefKind::Impl => {
            let children = src.children(node);
            let trait_ref = children.iter().copied().find(|child| src.kind(*child) == N::TraitRef);
            let Some(ty_node) = children
                .iter()
                .copied()
                .find(|child| src.kind(*child).category() == nanorust_syntax::Category::Ty)
            else {
                return unsupported("impl without a self type", node);
            };
            let ty = cx.lower_ty(world, ty_node)?;
            std::sync::Arc::make_mut(&mut world.impl_self).insert(def, ty);
            let mut cx = cx;
            cx.self_ty = ty;
            if let Some(trait_ref) = trait_ref {
                let path = src.children(trait_ref)[0];
                let Some((PathRes::Def(trait_def), segs)) = cx.resolve_path(world, path) else {
                    return unsupported("unresolved trait", trait_ref);
                };
                if world.kind(trait_def) != DefKind::Trait {
                    return unsupported("impl of a non-trait", trait_ref);
                }
                let mut args = Vec::new();
                if let Some(generic) = seg_generic_args(&src, *segs.last().expect("segment")) {
                    for arg in src.children(generic) {
                        if src.kind(arg) == N::Lifetime {
                            args.push(Tys::REGION);
                            continue;
                        }
                        if src.kind(arg) == N::ConstArg {
                            if let Some(cty) = cx.lower_const_arg(world, arg) {
                                args.push(cty);
                                continue;
                            }
                            return unsupported("trait generic argument kind", arg);
                        }
                        if src.kind(arg).category() != nanorust_syntax::Category::Ty {
                            return unsupported("trait generic argument kind", arg);
                        }
                        let ty = match cx.lower_ty(world, arg) {
                            Ok(t) => t,
                            Err(err) => match cx.lower_const_arg(world, arg) {
                                Some(cty) => cty,
                                None => return Err(err),
                            },
                        };
                        args.push(ty);
                    }
                }
                fill_trait_defaults(world, items, trait_def, ty, &mut args);
                std::sync::Arc::make_mut(&mut world.impl_trait).insert(def, (trait_def, args));
                std::sync::Arc::make_mut(&mut world.trait_impls)
                    .entry(trait_def)
                    .or_default()
                    .push(def);
                return Ok(());
            }
            if world.tys.kind(ty) == K::Adt {
                let adt = world.tys.a(ty);
                std::sync::Arc::make_mut(&mut world.inherent).entry(adt).or_default().push(def);
            } else if world.tys.kind(ty) == K::Dyn {
                if let Some((principal, _)) = world.dyn_principal_trait(world.tys.a(ty)) {
                    std::sync::Arc::make_mut(&mut world.inherent)
                        .entry(principal)
                        .or_default()
                        .push(def);
                }
            } else {
                return unsupported("inherent impl on a non-ADT type", node);
            }
        }
        _ => {}
    }
    Ok(())
}

fn items_body_const(_def: u32) {}

fn collect_static_callbacks(world: &mut World, items: &mut Items, owner: u32, file: u32, node: u32) -> Vec<u32> {
    let mut callbacks = Vec::new();
    let src = items.files[file as usize].src();
    let mut stack = vec![node];
    while let Some(parent) = stack.pop() {
        for child in src.children(parent) {
            if src.kind(child) == N::ExprClosure {
                if matches!(src.kind(parent), N::ExprCall | N::FieldInit) && !cfg_off(&src, items.cfg_for(file), parent) {
                    let name = world.syms.intern(&format!("{{closure#{child}}}"));
                    let def = world.add_def(DefKind::Fn, name, owner, child);
                    items.def_file.insert(def, file);
                    items.const_fn_items.insert((file, child), def);
                    items.bodies.push(def);
                    callbacks.push((child, def));
                }
            } else if matches!(
                src.kind(child),
                N::ExprCall | N::ExprArray | N::ExprRef | N::ExprParen | N::ExprStruct | N::FieldInit | N::ExprTuple
            ) {
                stack.push(child);
            }
        }
    }
    let mut modules = Vec::new();
    let module = module_of(world, owner);
    for (closure, def) in callbacks {
        collect_body_items_nested(world, items, (file, closure), module, def, &[], &mut modules);
    }
    modules
}

fn static_closure_field(world: &mut World, items: &Items, file: u32, node: u32, ty: Ty) -> Option<ConstVal> {
    let def = *items.const_fn_items.get(&(file, node))?;
    if ty.is_none() || world.tys.kind(ty) != K::FnPtr || world.tys.has_param(ty) {
        return None;
    }
    world.def_ty[def as usize] = ty;
    Some(ConstVal::Struct(def, Vec::new()))
}

fn static_callback(world: &mut World, items: &Items, file: u32, node: u32, callee: u32, index: usize) -> Option<ConstVal> {
    let def = *items.const_fn_items.get(&(file, node))?;
    let owner = world.def_parent[def as usize];
    if owner != NONE && world.kind(owner) == DefKind::Static {
        let expected = world.def_ty[owner as usize];
        let sig = world.ext_def_ty(callee);
        let mut bindings = Vec::new();
        if !expected.is_none()
            && !world.tys.has_param(expected)
            && !sig.is_none()
            && world.tys.kind(sig) == K::FnPtr
            && let Some((&result, params)) = world.tys.args_small(sig).split_last()
            && let Some(&param) = params.get(index)
            && world.tys.has_param(param)
            && world.match_ty(result, expected, &mut bindings)
            && bindings.iter().all(|t| !t.is_none())
        {
            let callback = world.subst_ty(param, &bindings);
            if world.tys.kind(callback) == K::FnPtr && !world.tys.has_param(callback) {
                return static_closure_field(world, items, file, node, callback);
            }
        }
    }
    let Some(&callee_file) = items.def_file.get(&callee) else {
        return static_ext_callback(world, def, callee, index);
    };
    let src = items.files[callee_file as usize].src();
    let callee_node = world.def_node[callee as usize];
    let param = src
        .children(callee_node)
        .into_iter()
        .filter(|&n| src.kind(n) == N::Param)
        .nth(index)?;
    let ty_node = *src.children(param).last()?;
    let cx = TyCx {
        items,
        module: module_of(world, callee),
        self_ty: Ty::NONE,
        params: Vec::new(),
        file: callee_file,
        body_scope: &[],
        owner: callee,
    };
    let ty = cx.lower_ty(world, ty_node).ok()?;
    if world.tys.kind(ty) != K::FnPtr || world.tys.has_param(ty) {
        return None;
    }
    world.def_ty[def as usize] = ty;
    Some(ConstVal::Struct(def, Vec::new()))
}

fn static_ext_callback(world: &mut World, def: u32, callee: u32, index: usize) -> Option<ConstVal> {
    let sig = world.ext_def_ty(callee);
    if sig.is_none() || world.tys.kind(sig) != K::FnPtr {
        return None;
    }
    let ty = *world.tys.args_of(sig).get(index)?;
    if world.tys.kind(ty) != K::FnPtr || world.tys.has_param(ty) {
        return None;
    }
    world.def_ty[def as usize] = ty;
    Some(ConstVal::Struct(def, Vec::new()))
}

fn ext_wake_ctor(world: &mut World, def: u32, args: &[ConstVal]) -> Option<ConstVal> {
    if world.kind(def) != DefKind::AssocFn || world.name(def) != "new" {
        return None;
    }
    let sig = world.ext_def_ty(def);
    if sig.is_none() || world.tys.kind(sig) != K::FnPtr {
        return None;
    }
    let ret = *world.tys.args_of(sig).last()?;
    if world.tys.kind(ret) != K::Adt {
        return None;
    }
    let adt = world.tys.a(ret);
    if !world.path_eq(adt, "core::task::wake::RawWaker") && !world.path_eq(adt, "core::task::wake::RawWakerVTable") {
        return None;
    }
    world.load_adt(adt);
    (world.def_fields[adt as usize].len() == args.len()).then(|| ConstVal::Struct(adt, args.to_vec()))
}

fn lazy_initializer_path(world: &mut World, items: &Items, module: u32, src: &Src, path: u32, inner: Ty) -> Option<u32> {
    if let Some(def) = resolve_const_path_def(world, items, module, Ty::NONE, src, path, false) {
        return Some(def);
    }
    let segs = segments(src, path);
    let (&last, prefix) = segs.split_last()?;
    if prefix.is_empty() || seg_name(src, last) != "default" {
        return None;
    }
    let PathRes::Def(owner) = resolve_module_path(world, items, module, src, prefix, 0)? else {
        return None;
    };
    let tr = world.path_def("core::default::Default")?;
    if owner != tr {
        let target = if world.kind(owner) == DefKind::TyAlias {
            let ty = world.ext_def_ty(owner);
            if ty.is_none() || world.tys.kind(ty) != K::Adt {
                return None;
            }
            world.tys.a(ty)
        } else {
            owner
        };
        if world.tys.kind(inner) != K::Adt || world.tys.a(inner) != target {
            return None;
        }
    }
    world.trait_method(tr, "default")
}

fn maybe_collect_lazylock_init(world: &mut World, items: &mut Items, def: u32, enclosing_def: u32, file: u32, node: u32) -> Option<u32> {
    let closure_node = {
        let src = items.files[file as usize].src();
        let init = src
            .children(node)
            .into_iter()
            .find(|child| src.kind(*child).category() == nanorust_syntax::Category::Expr)?;
        if src.kind(init) != N::ExprCall {
            return None;
        }
        let call_ch = src.children(init);
        if call_ch.len() != 2 || src.kind(call_ch[0]) != N::ExprPath || src.kind(call_ch[1]) != N::ExprClosure {
            return None;
        }
        let callee_p = *src.children(call_ch[0]).first()?;
        let csegs = segments(&src, callee_p);
        if csegs.len() < 2 || seg_name(&src, csegs[csegs.len() - 1]) != "new" || seg_name(&src, csegs[csegs.len() - 2]) != "LazyLock" {
            return None;
        }
        let has_params = src.children(call_ch[1]).into_iter().any(|c| src.kind(c) == N::ClosureParam);
        if has_params {
            return None;
        }
        call_ch[1]
    };
    let synth_name = world.syms.intern(&format!("__nr_lazy_init_{def}"));
    let init_fn = world.add_def(DefKind::Fn, synth_name, enclosing_def, closure_node);
    items.def_file.insert(init_fn, file);
    items.bodies.push(init_fn);
    std::sync::Arc::make_mut(&mut world.const_values).insert(
        def,
        ConstVal::Tuple(vec![
            ConstVal::StdInit(StdInitKind::OnceLock),
            ConstVal::Struct(init_fn, Vec::new()),
        ]),
    );
    Some(init_fn)
}

fn primitive_limit_call(src: &Src, segs: &[u32]) -> Option<ConstVal> {
    let &[receiver, method] = segs else { return None };
    let kind = K::from_prim_name(seg_name(src, receiver))?;
    let constant = match seg_name(src, method) {
        "max_value" => "MAX",
        "min_value" => "MIN",
        _ => return None,
    };
    prim_assoc_const(kind, constant).map(|(_, val)| val)
}

pub fn scalar_assoc_const(world: &World, receiver: Ty, name: &str) -> Option<(Ty, ConstVal)> {
    let kind = world.tys.kind(receiver);
    if kind != K::Adt {
        return prim_assoc_const(kind, name);
    }
    if !world.path_eq(world.tys.a(receiver), "core::num::nonzero::NonZero") {
        return None;
    }
    let inner = world.tys.kind(*world.tys.args_of(receiver).first()?);
    if !inner.is_int() {
        return None;
    }
    match name {
        "MIN" if !inner.is_signed() => Some((receiver, ConstVal::Int(1))),
        "MIN" | "MAX" => Some((receiver, prim_assoc_const(inner, name)?.1)),
        "BITS" => prim_assoc_const(inner, name),
        _ => None,
    }
}

pub fn prim_assoc_const(kind: K, name: &str) -> Option<(Ty, ConstVal)> {
    if !(kind.is_int() || kind.is_float() || kind == K::Char) {
        return None;
    }
    let ty = Tys::prim(kind);
    let val = match (kind, name) {
        (K::U8, "MIN") => 0u128,
        (K::U8, "MAX") => u8::MAX as u128,
        (K::U8, "BITS") => return Some((Tys::U32, ConstVal::Int(8))),
        (K::U16, "MIN") => 0u128,
        (K::U16, "MAX") => u16::MAX as u128,
        (K::U16, "BITS") => return Some((Tys::U32, ConstVal::Int(16))),
        (K::U32, "MIN") => 0u128,
        (K::U32, "MAX") => u32::MAX as u128,
        (K::U32, "BITS") => return Some((Tys::U32, ConstVal::Int(32))),
        (K::U64, "MIN") => 0u128,
        (K::U64, "MAX") => u64::MAX as u128,
        (K::U64, "BITS") => return Some((Tys::U32, ConstVal::Int(64))),
        (K::U128, "MIN") => 0u128,
        (K::U128, "MAX") => u128::MAX,
        (K::U128, "BITS") => return Some((Tys::U32, ConstVal::Int(128))),
        (K::Usize, "MIN") => 0u128,
        (K::Usize, "MAX") => u64::MAX as u128,
        (K::Usize, "BITS") => return Some((Tys::U32, ConstVal::Int(64))),
        (K::I8, "MIN") => (i8::MIN as i128) as u128,
        (K::I8, "MAX") => i8::MAX as u128,
        (K::I8, "BITS") => return Some((Tys::U32, ConstVal::Int(8))),
        (K::I16, "MIN") => (i16::MIN as i128) as u128,
        (K::I16, "MAX") => i16::MAX as u128,
        (K::I16, "BITS") => return Some((Tys::U32, ConstVal::Int(16))),
        (K::I32, "MIN") => (i32::MIN as i128) as u128,
        (K::I32, "MAX") => i32::MAX as u128,
        (K::I32, "BITS") => return Some((Tys::U32, ConstVal::Int(32))),
        (K::I64, "MIN") => (i64::MIN as i128) as u128,
        (K::I64, "MAX") => i64::MAX as u128,
        (K::I64, "BITS") => return Some((Tys::U32, ConstVal::Int(64))),
        (K::I128, "MIN") => i128::MIN as u128,
        (K::I128, "MAX") => i128::MAX as u128,
        (K::I128, "BITS") => return Some((Tys::U32, ConstVal::Int(128))),
        (K::Isize, "MIN") => (i64::MIN as i128) as u128,
        (K::Isize, "MAX") => i64::MAX as u128,
        (K::Isize, "BITS") => return Some((Tys::U32, ConstVal::Int(64))),
        (K::F32, "INFINITY") => return Some((Tys::prim(K::F32), ConstVal::Float((f32::INFINITY as f64).to_bits()))),
        (K::F32, "NEG_INFINITY") => return Some((Tys::prim(K::F32), ConstVal::Float((f32::NEG_INFINITY as f64).to_bits()))),
        (K::F32, "NAN") => return Some((Tys::prim(K::F32), ConstVal::Float((f32::NAN as f64).to_bits()))),
        (K::F32, "MIN") => return Some((Tys::prim(K::F32), ConstVal::Float((f32::MIN as f64).to_bits()))),
        (K::F32, "MAX") => return Some((Tys::prim(K::F32), ConstVal::Float((f32::MAX as f64).to_bits()))),
        (K::F32, "MIN_POSITIVE") => return Some((Tys::prim(K::F32), ConstVal::Float((f32::MIN_POSITIVE as f64).to_bits()))),
        (K::F32, "EPSILON") => return Some((Tys::prim(K::F32), ConstVal::Float((f32::EPSILON as f64).to_bits()))),
        (K::F32, "RADIX") => return Some((Tys::U32, ConstVal::Int(f32::RADIX as u128))),
        (K::F32, "MANTISSA_DIGITS") => return Some((Tys::U32, ConstVal::Int(f32::MANTISSA_DIGITS as u128))),
        (K::F32, "DIGITS") => return Some((Tys::U32, ConstVal::Int(f32::DIGITS as u128))),
        (K::F32, "MIN_EXP") => return Some((Tys::I32, ConstVal::Int((f32::MIN_EXP as i128) as u128))),
        (K::F32, "MAX_EXP") => return Some((Tys::I32, ConstVal::Int((f32::MAX_EXP as i128) as u128))),
        (K::F32, "MIN_10_EXP") => return Some((Tys::I32, ConstVal::Int((f32::MIN_10_EXP as i128) as u128))),
        (K::F32, "MAX_10_EXP") => return Some((Tys::I32, ConstVal::Int((f32::MAX_10_EXP as i128) as u128))),
        (K::F64, "INFINITY") => return Some((Tys::F64, ConstVal::Float(f64::INFINITY.to_bits()))),
        (K::F64, "NEG_INFINITY") => return Some((Tys::F64, ConstVal::Float(f64::NEG_INFINITY.to_bits()))),
        (K::F64, "NAN") => return Some((Tys::F64, ConstVal::Float(f64::NAN.to_bits()))),
        (K::F64, "MIN") => return Some((Tys::F64, ConstVal::Float(f64::MIN.to_bits()))),
        (K::F64, "MAX") => return Some((Tys::F64, ConstVal::Float(f64::MAX.to_bits()))),
        (K::F64, "MIN_POSITIVE") => return Some((Tys::F64, ConstVal::Float(f64::MIN_POSITIVE.to_bits()))),
        (K::F64, "EPSILON") => return Some((Tys::F64, ConstVal::Float(f64::EPSILON.to_bits()))),
        (K::F64, "RADIX") => return Some((Tys::U32, ConstVal::Int(f64::RADIX as u128))),
        (K::F64, "MANTISSA_DIGITS") => return Some((Tys::U32, ConstVal::Int(f64::MANTISSA_DIGITS as u128))),
        (K::F64, "DIGITS") => return Some((Tys::U32, ConstVal::Int(f64::DIGITS as u128))),
        (K::F64, "MIN_EXP") => return Some((Tys::I32, ConstVal::Int((f64::MIN_EXP as i128) as u128))),
        (K::F64, "MAX_EXP") => return Some((Tys::I32, ConstVal::Int((f64::MAX_EXP as i128) as u128))),
        (K::F64, "MIN_10_EXP") => return Some((Tys::I32, ConstVal::Int((f64::MIN_10_EXP as i128) as u128))),
        (K::F64, "MAX_10_EXP") => return Some((Tys::I32, ConstVal::Int((f64::MAX_10_EXP as i128) as u128))),
        (K::Char, "MAX") => return Some((Tys::CHAR, ConstVal::Char(char::MAX as u32))),
        (K::Char, "REPLACEMENT_CHARACTER") => return Some((Tys::CHAR, ConstVal::Char(char::REPLACEMENT_CHARACTER as u32))),
        _ => return None,
    };
    Some((ty, ConstVal::Int(val)))
}

fn scoped_const_call(world: &mut World, items: &Items, def: u32, file: u32, expr: u32) -> Option<ConstVal> {
    let src = items.files[file as usize].src();
    if src.kind(expr) != N::ExprCall {
        return None;
    }
    let children = src.children(expr);
    let &callee = children.first()?;
    if src.kind(callee) != N::ExprPath {
        return None;
    }
    let segs = segments(&src, *src.children(callee).first()?);
    let (&last, prefix) = segs.split_last()?;
    let first = world.syms.get(seg_name(&src, *prefix.first()?))?;
    let module = module_of(world, def);
    let owner = if prefix.len() == 1 {
        let uses = items.body_uses.get(&def)?;
        let mut found = None;
        for &item in uses {
            let Some(tree) = src.first_child_of_kind(item, N::UseTree) else {
                continue;
            };
            let Some(path) = src.first_child_of_kind(tree, N::Path) else {
                continue;
            };
            let parts = segments(&src, path);
            let Some(&leaf) = parts.last() else { continue };
            let hi = src.hi(tree);
            let alias = if hi >= 2 && src.tok(hi - 2) == T::KwAs {
                src.ident(hi - 1)
            } else {
                seg_name(&src, leaf)
            };
            if world.syms.get(alias) == Some(first)
                && let Some(PathRes::Def(target)) = resolve_module_path(world, items, module, &src, &parts, 0)
            {
                found = Some(target);
            }
        }
        found?
    } else {
        let scope = items.body_scopes.get(&def)?;
        let &(_, parent, _) = scope.iter().rev().find(|&&(sym, _, is_type)| sym == first && is_type)?;
        if world.kind(parent) != DefKind::Mod {
            return None;
        }
        let PathRes::Def(owner) = resolve_module_path(world, items, parent, &src, &prefix[1..], 0)? else {
            return None;
        };
        owner
    };
    let name = world.syms.get(seg_name(&src, last))?;
    let mut candidates = world
        .inherent
        .get(&owner)?
        .iter()
        .filter_map(|&imp| world.impl_items.get(&(imp, name)));
    let &target = candidates.next()?;
    if candidates.next().is_some() || world.kind(target) != DefKind::AssocFn {
        return None;
    }
    let target_file = *items.def_file.get(&target)?;
    let source = items.files[target_file as usize].src();
    if !source.has_token(world.def_node[target as usize], T::KwConst, 10) {
        return None;
    }
    let mut args = Vec::new();
    for (index, &arg) in children[1..].iter().enumerate() {
        args.push(if src.kind(arg) == N::ExprClosure {
            static_callback(world, items, file, arg, target, index)?
        } else {
            eval_const_with_self(world, items, file, module, Ty::NONE, arg, 1)?
        });
    }
    let mut budget = CTFE_STEPS_MAX;
    if prefix.len() == 1 {
        let receiver = world.def_ty[def as usize];
        return ctfe_call_fn(world, items, target, &mut args, receiver, 1, &mut budget);
    }
    eval_const_fn(world, items, target, args, 1, &mut budget)
}

pub(crate) fn eval_body_const_call(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    self_ty: Ty,
    expr: u32,
    locals: &[(String, ConstVal)],
) -> Option<ConstVal> {
    let src = items.files[file as usize].src();
    if src.kind(expr) != N::ExprCall {
        return None;
    }
    let children = src.children(expr);
    let callee = *children.first()?;
    if src.kind(callee) != N::ExprPath {
        return None;
    }
    let path = *src.children(callee).first()?;
    let seg = *segments(&src, path).last()?;
    seg_generic_args(&src, seg)?;
    let def = resolve_const_path_def_in_file(world, items, file, module, self_ty, &src, path, false)?;
    if world.kind(def) != DefKind::Fn {
        return None;
    }
    let mut env = locals
        .iter()
        .map(|(name, value)| CtfeBinding {
            name: name.clone(),
            value: value.clone(),
            ty: Ty::NONE,
        })
        .collect::<Vec<_>>();
    let given = const_segment_args(world, items, file, module, self_ty, def, &src, seg, &env, 0)?;
    let full = fill_const_type_args(world, items, def, given)?;
    let mut bindings = Vec::new();
    for (index, arg) in full.into_iter().enumerate() {
        if world.tys.kind(arg) == K::ConstInt {
            let binding = ctfe_const_param_binding(world, items, def, index as u32, arg)?;
            bindings.push((binding.name, binding.value));
        }
    }
    if bindings.is_empty() {
        return None;
    }
    let mut budget = CTFE_STEPS_MAX;
    let mut args = Vec::with_capacity(children.len() - 1);
    for &child in &children[1..] {
        args.push(ctfe_val(ctfe_expr(world, items, file, module, child, &mut env, 0, &mut budget)?)?);
    }
    eval_const_fn_with_consts(world, items, def, args, &bindings, 1, &mut budget)
}

fn eval_const_with_scope(world: &mut World, items: &Items, def: u32, file: u32, module: u32, self_ty: Ty, expr: u32) -> Option<ConstVal> {
    let scope = items.body_scopes.get(&def)?.clone();
    let mut env = Vec::new();
    for (sym, sdef, is_type) in scope {
        if is_type || def == sdef {
            continue;
        }
        let value = match world.kind(sdef) {
            DefKind::Static => ConstVal::StaticRef(sdef),
            DefKind::Const => {
                let Some(value) = world.const_values.get(&sdef) else { continue };
                value.clone()
            }
            _ => continue,
        };
        let name = world.syms.str(sym).to_string();
        let ty = world.def_ty[sdef as usize];
        env.push(CtfeBinding { name, value, ty });
    }
    if env.is_empty() {
        return None;
    }
    let mut budget = CTFE_STEPS_MAX;
    let previous = CTFE_SELF_TY.with(|cell| cell.replace(self_ty));
    let result = ctfe_expr(world, items, file, module, expr, &mut env, 0, &mut budget);
    CTFE_SELF_TY.with(|cell| cell.set(previous));
    match result? {
        CtfeCtrl::Val(v) | CtfeCtrl::Ret(v) => Some(v),
        _ => None,
    }
}

fn try_eval_const_def(world: &mut World, items: &Items, def: u32, file: u32) -> bool {
    let node = world.def_node[def as usize];
    let src = items.files[file as usize].src();
    let expr = src
        .children(node)
        .into_iter()
        .find(|child| src.kind(*child).category() == nanorust_syntax::Category::Expr);
    let Some(expr) = expr else { return false };
    let module = module_of(world, def);
    let self_ty = if world.kind(def) == DefKind::AssocConst {
        let parent = world.def_parent[def as usize];
        world.impl_self.get(&parent).copied().unwrap_or(Ty::NONE)
    } else {
        Ty::NONE
    };
    let def_expected = world.def_ty[def as usize];
    let prev_exp = CTFE_EXPECTED_TY.with(|c| {
        c.replace(if !def_expected.is_none() && !world.tys.has_param(def_expected) {
            def_expected
        } else {
            Ty::NONE
        })
    });
    let evaluated = scoped_const_call(world, items, def, file, expr)
        .or_else(|| eval_const_with_scope(world, items, def, file, module, self_ty, expr))
        .or_else(|| eval_body_const_call(world, items, file, module, self_ty, expr, &[]))
        .or_else(|| eval_const_with_self(world, items, file, module, self_ty, expr, 0));
    CTFE_EXPECTED_TY.with(|c| c.set(prev_exp));
    let val = if let Some(v) = evaluated {
        v
    } else if src.kind(expr) == N::ExprCall
        && !world.def_ty[def as usize].is_none()
        && world.tys.kind(world.def_ty[def as usize]) == K::Adt
        && world
            .tys
            .args_of(world.def_ty[def as usize])
            .iter()
            .any(|&a| world.tys.kind(a) == K::ConstInt)
    {
        let adt_ty = world.def_ty[def as usize];
        let const_vals: Vec<u128> = world
            .tys
            .args_of(adt_ty)
            .iter()
            .filter(|&&a| world.tys.kind(a) == K::ConstInt)
            .map(|&a| world.tys.const_int_val(a))
            .collect();
        let children = src.children(expr);
        let Some(callee) = children.first().copied() else { return false };
        if src.kind(callee) != N::ExprPath {
            return false;
        }
        let Some(path) = src.children(callee).first().copied() else {
            return false;
        };
        let Some(fn_def) = resolve_const_path_def(world, items, module, self_ty, &src, path, false) else {
            return false;
        };
        if !matches!(world.kind(fn_def), DefKind::Fn | DefKind::AssocFn) {
            return false;
        }
        let mut args = Vec::with_capacity(children.len() - 1);
        for &arg in &children[1..] {
            let Some(av) = eval_const_with_self(world, items, file, module, self_ty, arg, 1) else {
                return false;
            };
            args.push(av);
        }
        let Some(&fn_file) = items.def_file.get(&fn_def) else {
            return false;
        };
        let fn_src = items.files[fn_file as usize].src();
        let mut cnames: Vec<String> = Vec::new();
        let mut scan_nodes = Vec::new();
        let parent = world.def_parent[fn_def as usize];
        if parent != NONE && world.kind(parent) == DefKind::Impl {
            scan_nodes.push(world.def_node[parent as usize]);
        }
        scan_nodes.push(world.def_node[fn_def as usize]);
        for snode in scan_nodes {
            for c in fn_src.children(snode) {
                if fn_src.kind(c) == N::Generics {
                    for p in fn_src.children(c) {
                        if fn_src.kind(p) == N::ConstParam
                            && let Some(tok) = fn_src.keyword_ident(p, T::KwConst)
                        {
                            cnames.push(fn_src.ident(tok).to_string());
                        }
                    }
                }
            }
        }
        let bindings: Vec<(String, ConstVal)> = cnames.into_iter().zip(const_vals.into_iter().map(ConstVal::Int)).collect();
        if bindings.is_empty() {
            return false;
        }
        let mut budget = CTFE_STEPS_MAX;
        let Some(v) = eval_const_fn_with_consts(world, items, fn_def, args, &bindings, 1, &mut budget) else {
            return false;
        };
        v
    } else if src.kind(expr) == N::ExprCall
        && !world.def_ty[def as usize].is_none()
        && world.tys.kind(world.def_ty[def as usize]) == K::Array
    {
        let expected_len = world.tys.b(world.def_ty[def as usize]) as u128;
        let children = src.children(expr);
        let Some(callee) = children.first().copied() else { return false };
        if src.kind(callee) != N::ExprPath {
            return false;
        }
        let Some(path) = src.children(callee).first().copied() else {
            return false;
        };
        let Some(fn_def) = resolve_const_path_def(world, items, module, self_ty, &src, path, false) else {
            return false;
        };
        if world.kind(fn_def) != DefKind::Fn {
            return false;
        }
        let mut args = Vec::with_capacity(children.len() - 1);
        for &arg in &children[1..] {
            let Some(av) = eval_const_with_self(world, items, file, module, self_ty, arg, 1) else {
                return false;
            };
            args.push(av);
        }
        let fn_file = match items.def_file.get(&fn_def) {
            Some(&f) => f,
            None => return false,
        };
        let fn_src = items.files[fn_file as usize].src();
        let fn_node = world.def_node[fn_def as usize];
        let mut const_param_name: Option<String> = None;
        for c in fn_src.children(fn_node) {
            if fn_src.kind(c) == N::Generics {
                for p in fn_src.children(c) {
                    if fn_src.kind(p) == N::ConstParam {
                        const_param_name = Some(fn_src.ident(fn_src.lo(p) + 1).to_string());
                        break;
                    }
                }
            }
        }
        let Some(cname) = const_param_name else { return false };
        let mut budget = CTFE_STEPS_MAX;
        let Some(v) = eval_const_fn_with_consts(world, items, fn_def, args, &[(cname, ConstVal::Int(expected_len))], 1, &mut budget) else {
            return false;
        };
        v
    } else {
        return false;
    };
    let Some(val) = finalize_const_value(world, items, def, val) else {
        return false;
    };
    std::sync::Arc::make_mut(&mut world.const_values).insert(def, val);
    true
}

fn finalize_const_value(world: &mut World, items: &Items, def: u32, val: ConstVal) -> Option<ConstVal> {
    let val = inline_static_reads(world, items, def, val, 0)?;
    let ty = world.def_ty[def as usize];
    if ty.is_none() || world.tys.has_param(ty) {
        return Some(val);
    }
    Some(promote_unsized_refs(world, def, val, ty, 0))
}

fn inline_static_reads(world: &mut World, items: &Items, current: u32, val: ConstVal, depth: u32) -> Option<ConstVal> {
    if depth > CTFE_DEPTH_MAX {
        return Some(val);
    }
    let each = |world: &mut World, vals: Vec<ConstVal>| -> Option<Vec<ConstVal>> {
        vals.into_iter()
            .map(|v| inline_static_reads(world, items, current, v, depth + 1))
            .collect()
    };
    match val {
        ConstVal::Ref(inner) if matches!(*inner, ConstVal::StaticRef(_)) => Some(ConstVal::Ref(inner)),
        ConstVal::Ref(inner) => Some(ConstVal::Ref(Box::new(inline_static_reads(
            world,
            items,
            current,
            *inner,
            depth + 1,
        )?))),
        ConstVal::Array(vals) => Some(ConstVal::Array(each(world, vals)?)),
        ConstVal::Tuple(vals) => Some(ConstVal::Tuple(each(world, vals)?)),
        ConstVal::Struct(def, vals) => Some(ConstVal::Struct(def, each(world, vals)?)),
        ConstVal::Repeat(inner, count) => Some(ConstVal::Repeat(
            Box::new(inline_static_reads(world, items, current, *inner, depth + 1)?),
            count,
        )),
        ConstVal::StaticRef(sdef) => {
            let Some(&file) = items.def_file.get(&sdef) else {
                return Some(ConstVal::StaticRef(sdef));
            };
            if sdef == current || !static_holds_pointer(world, items, sdef, file) {
                return Some(ConstVal::StaticRef(sdef));
            }
            if !world.const_values.contains_key(&sdef) {
                try_eval_const_def(world, items, sdef, file);
            }
            world.const_values.get(&sdef).cloned()
        }
        other => Some(other),
    }
}

fn static_holds_pointer(world: &World, items: &Items, sdef: u32, file: u32) -> bool {
    let ty = world.def_ty[sdef as usize];
    if !ty.is_none() {
        return matches!(world.tys.kind(ty), K::Ref | K::FnPtr);
    }
    let src = items.files[file as usize].src();
    src.children(world.def_node[sdef as usize])
        .into_iter()
        .find(|child| src.kind(*child).category() == nanorust_syntax::Category::Ty)
        .is_some_and(|ty_node| matches!(src.kind(ty_node), N::TyRef | N::TyFnPtr))
}

pub(crate) fn promotable_adt_ty(world: &mut World, def: u32) -> Option<Ty> {
    let adt = if world.kind(def) == DefKind::Variant {
        world.def_parent[def as usize]
    } else {
        def
    };
    if adt == NONE || !matches!(world.kind(adt), DefKind::Struct | DefKind::Enum | DefKind::Union) {
        return None;
    }
    let count = world.def_params[adt as usize] as usize;
    if count == 0 {
        return Some(world.tys.adt(adt, &[]));
    }
    let kinds = world.param_kinds(adt)?;
    if kinds.len() == count && kinds.iter().all(|&k| k == nanorust_export::schema::PARAM_LIFETIME) {
        return Some(world.tys.adt(adt, &vec![Tys::REGION; count]));
    }
    None
}

fn promote_unsized_refs(world: &mut World, owner: u32, val: ConstVal, ty: Ty, depth: u32) -> ConstVal {
    if depth > CTFE_DEPTH_MAX || ty.is_none() {
        return val;
    }
    let kind = world.tys.kind(ty);
    match val {
        ConstVal::Ref(inner) if kind.is_ref() => {
            let pointee = world.tys.inner(ty);
            let pointee_kind = world.tys.kind(pointee);
            match *inner {
                ConstVal::Struct(sdef, fields) if pointee_kind == K::Dyn => {
                    let Some(source) = promotable_adt_ty(world, sdef) else {
                        return ConstVal::Ref(Box::new(ConstVal::Struct(sdef, fields)));
                    };
                    let promoted = promote_unsized_refs(world, owner, ConstVal::Struct(sdef, fields), source, depth + 1);
                    let name = world.syms.intern("{promoted}");
                    let parent = world.def_parent[owner as usize];
                    let hidden = world.add_def(DefKind::Static, name, parent, NONE);
                    world.def_ty[hidden as usize] = source;
                    std::sync::Arc::make_mut(&mut world.const_values).insert(hidden, promoted);
                    ConstVal::Ref(Box::new(ConstVal::StaticRef(hidden)))
                }
                ConstVal::StaticRef(sdef) => ConstVal::Ref(Box::new(ConstVal::StaticRef(sdef))),
                other => ConstVal::Ref(Box::new(promote_unsized_refs(world, owner, other, pointee, depth + 1))),
            }
        }
        ConstVal::Array(vals) if matches!(kind, K::Array | K::Slice) => {
            let elem = world.tys.inner(ty);
            ConstVal::Array(
                vals.into_iter()
                    .map(|v| promote_unsized_refs(world, owner, v, elem, depth + 1))
                    .collect(),
            )
        }
        ConstVal::Repeat(inner, count) if matches!(kind, K::Array | K::Slice) => {
            let elem = world.tys.inner(ty);
            ConstVal::Repeat(Box::new(promote_unsized_refs(world, owner, *inner, elem, depth + 1)), count)
        }
        ConstVal::Tuple(vals) if kind == K::Tuple && world.tys.args_of(ty).len() == vals.len() => {
            let elems = world.tys.args_of(ty).to_vec();
            ConstVal::Tuple(
                vals.into_iter()
                    .zip(elems)
                    .map(|(v, t)| promote_unsized_refs(world, owner, v, t, depth + 1))
                    .collect(),
            )
        }
        ConstVal::Struct(sdef, vals) if kind == K::Adt => {
            let adt = world.tys.a(ty);
            world.load_adt(adt);
            let args = world.tys.args_of(ty).to_vec();
            let fields = world.def_fields[sdef as usize].clone();
            if fields.len() != vals.len() {
                return ConstVal::Struct(sdef, vals);
            }
            let promoted = vals
                .into_iter()
                .zip(fields)
                .map(|(v, f)| {
                    let fty = world.tys.subst(f.ty, &args);
                    promote_unsized_refs(world, owner, v, fty, depth + 1)
                })
                .collect();
            ConstVal::Struct(sdef, promoted)
        }
        other => other,
    }
}

pub(crate) fn retry_eval_local_consts(world: &mut World, items: &Items, local_defs_end: u32) {
    let limit = local_defs_end.min(world.def_kind.len() as u32);
    for _ in 0..12 {
        let mut progress = false;
        for def in 0..limit {
            if !matches!(world.kind(def), DefKind::Const | DefKind::AssocConst | DefKind::Static)
                || world.const_values.contains_key(&def)
                || world.def_node[def as usize] == NONE
            {
                continue;
            }
            let Some(&file) = items.def_file.get(&def) else {
                continue;
            };
            if try_eval_const_def(world, items, def, file) {
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
}

pub fn eval_const_usize(world: &mut World, items: &Items, file: u32, module: u32, node: u32, depth: u32) -> Option<u32> {
    eval_const(world, items, file, module, node, depth).and_then(const_usize)
}

fn const_usize(value: ConstVal) -> Option<u32> {
    match value {
        ConstVal::Int(v) => u32::try_from(v).ok(),
        _ => None,
    }
}

pub fn eval_const_def_with_expected(world: &mut World, items: &Items, def: u32, expected: Ty) -> Option<ConstVal> {
    if let Some(v) = world.const_values.get(&def) {
        return Some(v.clone());
    }
    let file = *items.def_file.get(&def)?;
    let node = world.def_node[def as usize];
    if node == NONE {
        return None;
    }
    let src = items.files[file as usize].src();
    let expr = src
        .children(node)
        .into_iter()
        .find(|&child| src.kind(child).category() == nanorust_syntax::Category::Expr)?;
    let module = module_of(world, def);
    let self_ty = if world.kind(def) == DefKind::AssocConst {
        let parent = world.def_parent[def as usize];
        world.impl_self.get(&parent).copied().unwrap_or(Ty::NONE)
    } else {
        Ty::NONE
    };
    let prev_exp = CTFE_EXPECTED_TY.with(|c| {
        c.replace(if !expected.is_none() && !world.tys.has_param(expected) {
            expected
        } else {
            Ty::NONE
        })
    });
    let val = scoped_const_call(world, items, def, file, expr)
        .or_else(|| eval_const_with_scope(world, items, def, file, module, self_ty, expr))
        .or_else(|| eval_body_const_call(world, items, file, module, self_ty, expr, &[]))
        .or_else(|| eval_const_with_self(world, items, file, module, self_ty, expr, 0));
    CTFE_EXPECTED_TY.with(|c| c.set(prev_exp));
    let val = finalize_const_value(world, items, def, val?)?;
    if !const_def_is_generic(world, items, def) {
        std::sync::Arc::make_mut(&mut world.const_values).insert(def, val.clone());
    }
    Some(val)
}

pub fn eval_const(world: &mut World, items: &Items, file: u32, module: u32, node: u32, depth: u32) -> Option<ConstVal> {
    eval_const_with_self(world, items, file, module, Ty::NONE, node, depth)
}

fn const_shorthand_callback(world: &mut World, items: &Items, module: u32, field: Field) -> Option<ConstVal> {
    if field.ty.is_none() || world.tys.kind(field.ty) != K::FnPtr {
        return None;
    }
    let def = lookup_in(world, items, module, field.name, false, 0)?;
    if world.kind(def) != DefKind::Fn
        || world.foreign_defs.contains(&def)
        || world.def_params[def as usize] != 0
        || world.def_ty[def as usize] != field.ty
    {
        return None;
    }
    let file = *items.def_file.get(&def)?;
    let src = items.files[file as usize].src();
    let node = world.def_node[def as usize];
    if node == NONE
        || src.kind(node) != N::ItemFn
        || (src.after_attrs(node)..src.hi(node))
            .take_while(|&token| src.tok(token) != T::KwFn)
            .any(|token| matches!(src.tok(token), T::KwUnsafe | T::KwExtern))
    {
        return None;
    }
    Some(ConstVal::Struct(def, Vec::new()))
}

fn const_fn_pointer_cast(world: &mut World, items: &Items, file: u32, module: u32, target: u32, value: &ConstVal) -> Option<Ty> {
    let ConstVal::Struct(def, fields) = value else { return None };
    if !fields.is_empty() || !matches!(world.kind(*def), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let cx = TyCx {
        items,
        module,
        self_ty: CTFE_SELF_TY.with(|c| c.get()),
        params: Vec::new(),
        file,
        body_scope: &[],
        owner: NONE,
    };
    let ty = cx.lower_ty(world, target).ok()?;
    (world.tys.kind(ty) == K::FnPtr && world.def_ty[*def as usize] == ty).then_some(ty)
}

fn float_from_bits(kind: K, value: ConstVal) -> Option<ConstVal> {
    let ConstVal::Int(bits) = value else { return None };
    match kind {
        K::F64 => Some(ConstVal::Float(u64::try_from(bits).ok()?)),
        K::F32 => Some(ConstVal::Float(f64::from(f32::from_bits(u32::try_from(bits).ok()?)).to_bits())),
        _ => None,
    }
}

pub fn eval_const_with_self(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    self_ty: Ty,
    node: u32,
    depth: u32,
) -> Option<ConstVal> {
    eval_with_field_values(world, items, file, module, self_ty, node, depth, &[])
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_with_field_values(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    self_ty: Ty,
    node: u32,
    depth: u32,
    evaluated: &[(u32, ConstVal)],
) -> Option<ConstVal> {
    if depth > CTFE_DEPTH_MAX {
        return None;
    }
    let src = items.files[file as usize].src();
    match src.kind(node) {
        N::ExprParen => {
            let inner = src.children(node).first().copied()?;
            eval_const_with_self(world, items, file, module, self_ty, inner, depth + 1)
        }
        N::ExprIf => {
            let kids = src.children(node);
            if kids.len() < 2 {
                return None;
            }
            let ConstVal::Bool(cond) = eval_const_with_self(world, items, file, module, self_ty, kids[0], depth + 1)? else {
                return None;
            };
            if cond {
                eval_const_with_self(world, items, file, module, self_ty, kids[1], depth + 1)
            } else if let Some(&els) = kids.get(2) {
                eval_const_with_self(world, items, file, module, self_ty, els, depth + 1)
            } else {
                Some(ConstVal::Tuple(Vec::new()))
            }
        }
        N::ExprConstBlock | N::ExprBlock | N::Block | N::StmtExpr | N::ExprMatch | N::ExprField | N::ExprIndex | N::ExprLoop => {
            let children = src.children(node);
            if !matches!(src.kind(node), N::ExprField | N::ExprLoop)
                && children.len() == 1
                && let Some(v) = eval_const_with_self(world, items, file, module, self_ty, children[0], depth + 1)
            {
                return Some(v);
            }
            let target = if src.kind(node) == N::ExprConstBlock {
                children.first().copied()?
            } else {
                node
            };
            let mut env = Vec::new();
            let mut budget = CTFE_STEPS_MAX;
            let prev_self = CTFE_SELF_TY.with(|c| c.replace(self_ty));
            let result = ctfe_expr(world, items, file, module, target, &mut env, depth + 1, &mut budget);
            CTFE_SELF_TY.with(|c| c.set(prev_self));
            match result? {
                CtfeCtrl::Val(v) | CtfeCtrl::Ret(v) => Some(v),
                _ => None,
            }
        }
        N::ExprArray => {
            let children = src.children(node);
            let exprs: Vec<u32> = children.iter().copied().filter(|&c| src.kind(c) != N::Attr).collect();
            if exprs.len() == 2 && src.tok(src.hi(exprs[0])) == T::Semi {
                let val = eval_const_with_self(world, items, file, module, self_ty, exprs[0], depth + 1)?;
                let count_val = eval_const_with_self(world, items, file, module, self_ty, exprs[1], depth + 1)?;
                let count = match count_val {
                    ConstVal::Int(v) => v as usize,
                    _ => return None,
                };
                if count > 64 {
                    return Some(ConstVal::Repeat(Box::new(val), count));
                }
                return Some(ConstVal::Array(vec![val; count]));
            }
            let mut elems = Vec::with_capacity(exprs.len());
            for child in exprs {
                if cfg_off(&src, items.cfg_for(file), child) {
                    continue;
                }
                elems.push(eval_const_with_self(world, items, file, module, self_ty, child, depth + 1)?);
            }
            Some(ConstVal::Array(elems))
        }
        N::ExprRange => {
            let children = src.children(node);
            let inclusive = (src.lo(node)..src.hi(node)).any(|tok| src.tok(tok) == T::Eq && src.tok(tok - 1) == T::Dot);
            if children.len() == 2 && inclusive {
                let lo = eval_const_with_self(world, items, file, module, self_ty, children[0], depth + 1)?;
                let hi = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)?;
                let def = world.lang_def("RangeInclusive")?;
                return Some(ConstVal::Struct(def, vec![lo, hi, ConstVal::Bool(false)]));
            }
            if children.len() == 2 && !inclusive {
                let lo = eval_const_with_self(world, items, file, module, self_ty, children[0], depth + 1)?;
                let hi = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)?;
                let def = world.lang_def("Range")?;
                return Some(ConstVal::Struct(def, vec![lo, hi]));
            }
            None
        }
        N::ExprMac => {
            let name = src.text(src.lo(node));
            if name == "env" {
                let mut cur = src.lo(node);
                while cur < src.hi(node) {
                    if matches!(src.tok(cur), T::Str | T::RawStr) {
                        let bytes = crate::lower::unescape_bytes(src.text(cur))?;
                        let key = String::from_utf8(bytes).ok()?;
                        if let Ok(val) = std::env::var(&key) {
                            return Some(ConstVal::Str(val));
                        }
                        if key == "CARGO_PKG_VERSION" {
                            return Some(ConstVal::Str("0.1.0".to_string()));
                        }
                        return None;
                    }
                    cur += 1;
                }
                return None;
            }
            if name == "concat" {
                let mut out = String::new();
                let mut cur = src.lo(node) + 1;
                let hi = src.hi(node);
                while cur < hi {
                    match src.tok(cur) {
                        T::Str | T::RawStr => {
                            let bytes = crate::lower::unescape_bytes(src.text(cur))?;
                            out.push_str(&String::from_utf8(bytes).ok()?);
                        }
                        T::Ident if src.text(cur) == "env" && cur + 1 < hi && src.tok(cur + 1) == T::Bang => {
                            cur += 2;
                            while cur < hi && !matches!(src.tok(cur), T::Str | T::RawStr) {
                                cur += 1;
                            }
                            if cur < hi {
                                let bytes = crate::lower::unescape_bytes(src.text(cur))?;
                                let key = String::from_utf8(bytes).ok()?;
                                let val = std::env::var(&key).unwrap_or_else(|_| {
                                    if key == "CARGO_PKG_VERSION" {
                                        "0.1.0".to_string()
                                    } else {
                                        String::new()
                                    }
                                });
                                out.push_str(&val);
                            }
                        }
                        T::Int => out.push_str(src.text(cur)),
                        T::KwTrue => out.push_str("true"),
                        T::KwFalse => out.push_str("false"),
                        _ => {}
                    }
                    cur += 1;
                }
                return Some(ConstVal::Str(out));
            }
            None
        }
        N::ExprTuple => {
            let children = src.children(node);
            let mut elems = Vec::with_capacity(children.len());
            for child in children {
                if src.kind(child) == N::Attr || cfg_off(&src, items.cfg_for(file), child) {
                    continue;
                }
                elems.push(eval_const_with_self(world, items, file, module, self_ty, child, depth + 1)?);
            }
            Some(ConstVal::Tuple(elems))
        }
        N::ExprRef => {
            let inner = src.children(node).into_iter().find(|&c| src.kind(c) != N::Attr)?;
            let val = eval_const_with_self(world, items, file, module, self_ty, inner, depth + 1)?;
            Some(ConstVal::Ref(Box::new(val)))
        }
        N::ExprRepeat => {
            let children = src.children(node);
            if children.len() < 2 {
                return None;
            }
            let val = eval_const_with_self(world, items, file, module, self_ty, children[0], depth + 1)?;
            let count = match eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)? {
                ConstVal::Int(v) => u32::try_from(v).ok()? as usize,
                _ => return None,
            };
            if count > 64 {
                return Some(ConstVal::Repeat(Box::new(val), count));
            }
            Some(ConstVal::Array(vec![val; count]))
        }
        N::ExprLit => {
            let tok = src.lo(node);
            let text = src.text(tok);
            match src.tok(tok) {
                T::Int => Some(ConstVal::Int(crate::check::parse_int(text)?)),
                T::Float => {
                    let cleaned = text.trim_end_matches("f32").trim_end_matches("f64").replace('_', "");
                    let parsed: f64 = cleaned.parse().ok()?;
                    Some(ConstVal::Float(parsed.to_bits()))
                }
                T::KwTrue => Some(ConstVal::Bool(true)),
                T::KwFalse => Some(ConstVal::Bool(false)),
                T::Char => Some(ConstVal::Char(crate::lower::char_value(text)?)),
                T::Byte => Some(ConstVal::Int(*crate::lower::unescape_bytes(text)?.first()? as u128)),
                T::Str | T::RawStr => {
                    let bytes = crate::lower::unescape_bytes(text)?;
                    Some(ConstVal::Str(String::from_utf8(bytes).ok()?))
                }
                T::ByteStr | T::RawByteStr => Some(ConstVal::Bytes(crate::lower::unescape_bytes(text)?)),
                T::CStr | T::RawCStr => {
                    let mut bytes = crate::lower::unescape_bytes(text)?;
                    bytes.push(0);
                    Some(ConstVal::Bytes(bytes))
                }
                _ => None,
            }
        }
        N::ExprUnary => {
            let inner = src.children(node).first().copied()?;
            let val = eval_const_with_self(world, items, file, module, self_ty, inner, depth + 1)?;
            match (src.tok(src.lo(node)), val) {
                (T::Minus, ConstVal::Int(v)) => Some(ConstVal::Int(v.wrapping_neg())),
                (T::Minus, ConstVal::Float(bits)) => Some(ConstVal::Float((-f64::from_bits(bits)).to_bits())),
                (T::Bang, ConstVal::Bool(b)) => Some(ConstVal::Bool(!b)),
                (T::Bang, ConstVal::Int(v)) => Some(ConstVal::Int(!v)),
                (T::Star, ConstVal::Bytes(bytes)) => {
                    Some(ConstVal::Array(bytes.into_iter().map(|b| ConstVal::Int(u128::from(b))).collect()))
                }
                _ => None,
            }
        }
        N::ExprCast => {
            let children = src.children(node);
            if children.len() < 2 {
                return None;
            }
            let val = eval_const_with_self(world, items, file, module, self_ty, children[0], depth + 1)?;
            let ty_node = children[1];
            if const_fn_pointer_cast(world, items, file, module, ty_node, &val).is_some() {
                return Some(val);
            }
            let prim = if src.kind(ty_node) == N::TyPath {
                let path = src.children(ty_node)[0];
                let segs = segments(&src, path);
                if segs.len() == 1 {
                    K::from_prim_name(seg_name(&src, segs[0])).or_else(|| {
                        let tycx = TyCx {
                            items,
                            module,
                            self_ty: CTFE_SELF_TY.with(|c| c.get()),
                            params: Vec::new(),
                            file,
                            body_scope: &[],
                            owner: NONE,
                        };
                        let ty = tycx.lower_ty(world, ty_node).ok()?;
                        let k = world.tys.kind(ty);
                        if k.is_int() { Some(k) } else { None }
                    })
                } else {
                    None
                }
            } else if src.kind(ty_node) == N::TyPtr {
                Some(K::Usize)
            } else if src.kind(ty_node) == N::TyInfer {
                let expected = CTFE_EXPECTED_TY.with(|cell| cell.get());
                (!expected.is_none()).then(|| world.tys.kind(expected)).filter(|kind| kind.is_int())
            } else {
                None
            }?;
            let raw = match val {
                ConstVal::Int(v) => v,
                ConstVal::Bool(b) => u128::from(b),
                ConstVal::Char(c) => u128::from(c),
                ConstVal::Struct(def, ref fields) if fields.is_empty() && world.kind(def) == DefKind::Variant => {
                    world.def_discr[def as usize]
                }
                _ => return None,
            };
            if prim == K::F64 {
                let f = if (raw >> 127) != 0 { (raw as i128) as f64 } else { raw as f64 };
                return Some(ConstVal::Float(f.to_bits()));
            }
            if prim == K::F32 {
                let f = if (raw >> 127) != 0 { (raw as i128) as f32 } else { raw as f32 };
                return Some(ConstVal::Float((f as f64).to_bits()));
            }
            let bits = prim.int_bytes() * 8;
            if bits == 0 {
                return None;
            }
            let masked = if prim.is_signed() {
                match bits {
                    8 => (raw as i8) as i128 as u128,
                    16 => (raw as i16) as i128 as u128,
                    32 => (raw as i32) as i128 as u128,
                    64 => (raw as i64) as i128 as u128,
                    _ => raw,
                }
            } else if bits == 128 {
                raw
            } else {
                raw & ((1u128 << bits) - 1)
            };
            Some(ConstVal::Int(masked))
        }
        N::ExprBinary => {
            let children = src.children(node);
            if children.len() < 2 {
                return None;
            }
            let l = eval_const_with_self(world, items, file, module, self_ty, children[0], depth + 1)?;
            let r = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)?;
            let mut op = String::new();
            for tok in src.hi(children[0])..src.lo(children[1]) {
                op.push_str(src.text(tok));
            }
            match (l, r) {
                (ConstVal::Int(a), ConstVal::Int(b)) => match op.as_str() {
                    "+" => Some(ConstVal::Int(a.wrapping_add(b))),
                    "-" => Some(ConstVal::Int(a.wrapping_sub(b))),
                    "*" => Some(ConstVal::Int(a.wrapping_mul(b))),
                    "/" => (b != 0).then(|| ConstVal::Int(a / b)),
                    "%" => (b != 0).then(|| ConstVal::Int(a % b)),
                    "<<" => Some(ConstVal::Int(a.wrapping_shl(b as u32))),
                    ">>" => Some(ConstVal::Int(a.wrapping_shr(b as u32))),
                    "&" => Some(ConstVal::Int(a & b)),
                    "|" => Some(ConstVal::Int(a | b)),
                    "^" => Some(ConstVal::Int(a ^ b)),
                    "==" => Some(ConstVal::Bool(a == b)),
                    "!=" => Some(ConstVal::Bool(a != b)),
                    "<" => Some(ConstVal::Bool(a < b)),
                    "<=" => Some(ConstVal::Bool(a <= b)),
                    ">" => Some(ConstVal::Bool(a > b)),
                    ">=" => Some(ConstVal::Bool(a >= b)),
                    _ => None,
                },
                (ConstVal::Bool(a), ConstVal::Bool(b)) => match op.as_str() {
                    "&&" => Some(ConstVal::Bool(a && b)),
                    "||" => Some(ConstVal::Bool(a || b)),
                    "==" => Some(ConstVal::Bool(a == b)),
                    "!=" => Some(ConstVal::Bool(a != b)),
                    _ => None,
                },
                (ConstVal::Float(a), ConstVal::Float(b)) => {
                    let fa = f64::from_bits(a);
                    let fb = f64::from_bits(b);
                    match op.as_str() {
                        "+" => Some(ConstVal::Float((fa + fb).to_bits())),
                        "-" => Some(ConstVal::Float((fa - fb).to_bits())),
                        "*" => Some(ConstVal::Float((fa * fb).to_bits())),
                        "/" => Some(ConstVal::Float((fa / fb).to_bits())),
                        "==" => Some(ConstVal::Bool(fa == fb)),
                        "!=" => Some(ConstVal::Bool(fa != fb)),
                        "<" => Some(ConstVal::Bool(fa < fb)),
                        "<=" => Some(ConstVal::Bool(fa <= fb)),
                        ">" => Some(ConstVal::Bool(fa > fb)),
                        ">=" => Some(ConstVal::Bool(fa >= fb)),
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        N::ExprStruct => {
            let children = src.children(node);
            let path = *children.first()?;
            let def = resolve_const_path_def(world, items, module, self_ty, &src, path, true)
                .or_else(|| block_struct(world, items, file, &src, path))?;
            if !matches!(world.kind(def), DefKind::Struct | DefKind::Variant) {
                return None;
            }
            if world.kind(def) == DefKind::Variant {
                let parent = world.def_parent[def as usize];
                if parent != NONE {
                    world.load_adt(parent);
                }
            } else {
                world.load_adt(def);
            }
            let fields = world.def_fields[def as usize].clone();
            if fields.is_empty() && children.len() == 1 {
                return Some(ConstVal::Struct(def, Vec::new()));
            }
            let mut values: Vec<Option<ConstVal>> = vec![None; fields.len()];
            let mut base_vals: Option<Vec<ConstVal>> = None;
            for &child in &children[1..] {
                if cfg_off(&src, items.cfg_for(file), child) {
                    continue;
                }
                if src.kind(child) == N::StructBase {
                    let base_expr = *src.children(child).last()?;
                    let base = eval_const_with_self(world, items, file, module, self_ty, base_expr, depth + 1)?;
                    if let ConstVal::Struct(bdef, bvals) = base
                        && bdef == def
                        && bvals.len() == fields.len()
                    {
                        base_vals = Some(bvals);
                        continue;
                    }
                    return None;
                }
                if src.kind(child) != N::FieldInit {
                    return None;
                }
                let fname = world.syms.intern(src.ident(src.after_attrs(child)));
                let fidx = fields.iter().position(|f| f.name == fname)?;
                let fexpr = *src.children(child).last()?;
                values[fidx] = Some(if let Some((_, val)) = evaluated.iter().find(|(expr, _)| *expr == fexpr) {
                    val.clone()
                } else if src.kind(fexpr) == N::ExprPath && !src.has_children(fexpr) {
                    const_shorthand_callback(world, items, module, fields[fidx])?
                } else if src.kind(fexpr) == N::ExprClosure {
                    static_closure_field(world, items, file, fexpr, fields[fidx].ty)?
                } else {
                    let fty = fields[fidx].ty;
                    let prev_exp = CTFE_EXPECTED_TY.with(|c| {
                        c.replace(if !fty.is_none() && !world.tys.has_param(fty) {
                            fty
                        } else {
                            Ty::NONE
                        })
                    });
                    let v = eval_const_with_self(world, items, file, module, self_ty, fexpr, depth + 1);
                    CTFE_EXPECTED_TY.with(|c| c.set(prev_exp));
                    v?
                });
            }
            let mut out = Vec::with_capacity(fields.len());
            for (idx, v) in values.into_iter().enumerate() {
                if let Some(val) = v {
                    out.push(val);
                } else if let Some(ref bvals) = base_vals {
                    out.push(bvals[idx].clone());
                } else {
                    return None;
                }
            }
            Some(ConstVal::Struct(def, out))
        }
        N::ExprMethod => {
            let children = src.children(node);
            let recv_node = *children.first()?;
            let dot = src.hi(recv_node);
            if src.tok(dot) != T::Dot {
                return None;
            }
            let method = src.ident(dot + 1);
            if method == "unwrap" && children.len() == 1 {
                let value = eval_const_with_self(world, items, file, module, self_ty, recv_node, depth + 1)?;
                return unwrap_const_option(world, value);
            }
            if matches!(method, "len_utf8" | "len_utf16")
                && children.len() == 1
                && let ConstVal::Char(raw) = eval_const_with_self(world, items, file, module, self_ty, recv_node, depth + 1)?
            {
                let ch = char::from_u32(raw)?;
                let len = if method == "len_utf8" { ch.len_utf8() } else { ch.len_utf16() };
                return Some(ConstVal::Int(len as u128));
            }
            if method == "len" && children.len() == 1 {
                if let Some(mut recv) = eval_const_with_self(world, items, file, module, self_ty, recv_node, depth + 1) {
                    while let ConstVal::Ref(inner) = recv {
                        recv = *inner;
                    }
                    let res = match recv {
                        ConstVal::Array(v) => Some(ConstVal::Int(v.len() as u128)),
                        ConstVal::Repeat(_, c) => Some(ConstVal::Int(c as u128)),
                        ConstVal::Bytes(b) => Some(ConstVal::Int(b.len() as u128)),
                        ConstVal::Str(s) => Some(ConstVal::Int(s.len() as u128)),
                        _ => None,
                    };
                    if res.is_some() {
                        return res;
                    }
                }
                if src.kind(recv_node) == N::ExprPath
                    && let Some(&p) = src.children(recv_node).first()
                    && let Some(d) = resolve_const_path_def(world, items, module, self_ty, &src, p, false)
                {
                    let dty = world.def_ty[d as usize];
                    if !dty.is_none() && world.tys.kind(dty) == K::Array {
                        return Some(ConstVal::Int(world.tys.b(dty) as u128));
                    }
                    if let Some(&dfile) = items.def_file.get(&d) {
                        let dnode = world.def_node[d as usize];
                        let dsrc = items.files[dfile as usize].src();
                        if let Some(ty_n) = dsrc
                            .children(dnode)
                            .into_iter()
                            .find(|&c| dsrc.kind(c).category() == nanorust_syntax::Category::Ty)
                            && dsrc.kind(ty_n) == N::TyArray
                            && let Some(&len_n) = dsrc.children(ty_n).get(1)
                            && let Some(n) = eval_const_usize(world, items, dfile, module_of(world, d), len_n, depth + 1)
                        {
                            return Some(ConstVal::Int(u128::from(n)));
                        }
                    }
                }
                return None;
            }
            if method == "as_bytes" && children.len() == 1 {
                let mut recv = eval_const_with_self(world, items, file, module, self_ty, recv_node, depth + 1)?;
                while let ConstVal::Ref(inner) = recv {
                    recv = *inner;
                }
                if let ConstVal::Str(s) = recv {
                    return Some(ConstVal::Bytes(s.into_bytes()));
                }
            }
            if matches!(
                method,
                "ilog10"
                    | "ilog2"
                    | "trailing_zeros"
                    | "leading_zeros"
                    | "count_ones"
                    | "count_zeros"
                    | "reverse_bits"
                    | "next_multiple_of"
                    | "next_power_of_two"
                    | "saturating_add"
                    | "saturating_sub"
                    | "saturating_mul"
                    | "div_ceil"
                    | "pow"
                    | "max"
                    | "min"
            ) {
                let recv = eval_const_with_self(world, items, file, module, self_ty, recv_node, depth + 1)?;
                let mut margs = Vec::with_capacity(children.len().saturating_sub(1));
                for &arg in &children[1..] {
                    if src.kind(arg).category() == nanorust_syntax::Category::Expr {
                        margs.push(eval_const_with_self(world, items, file, module, self_ty, arg, depth + 1)?);
                    }
                }
                let res = match (recv, method, margs.as_slice()) {
                    (ConstVal::Int(v), "ilog10", []) if v > 0 => Some(ConstVal::Int(v.ilog10() as u128)),
                    (ConstVal::Int(v), "ilog2", []) if v > 0 => Some(ConstVal::Int(v.ilog2() as u128)),
                    (ConstVal::Int(v), "trailing_zeros", []) => Some(ConstVal::Int(if v == 0 { 64 } else { v.trailing_zeros() as u128 })),
                    (ConstVal::Int(v), "leading_zeros", []) => Some(ConstVal::Int((v as u64).leading_zeros() as u128)),
                    (ConstVal::Int(v), "count_ones", []) => Some(ConstVal::Int(v.count_ones() as u128)),
                    (ConstVal::Int(v), "count_zeros", []) => {
                        let mut bits: u32 = 0;
                        if src.kind(recv_node) == N::ExprPath
                            && let Some(&p) = src.children(recv_node).first()
                        {
                            if let Some(d) = resolve_const_path_def(world, items, module, self_ty, &src, p, false) {
                                let dty = world.def_ty[d as usize];
                                if !dty.is_none() && world.tys.kind(dty).is_int() {
                                    bits = world.tys.kind(dty).int_bytes() * 8;
                                }
                            }
                            if bits == 0 && !self_ty.is_none() && world.tys.kind(self_ty).is_int() {
                                bits = world.tys.kind(self_ty).int_bytes() * 8;
                            }
                        } else if src.kind(recv_node) == N::ExprLit {
                            let text = src.text(src.lo(recv_node));
                            for (suf, b) in [
                                ("u128", 128),
                                ("i128", 128),
                                ("u64", 64),
                                ("i64", 64),
                                ("usize", 64),
                                ("isize", 64),
                                ("u32", 32),
                                ("i32", 32),
                                ("u16", 16),
                                ("i16", 16),
                                ("u8", 8),
                                ("i8", 8),
                            ] {
                                if text.ends_with(suf) {
                                    bits = b;
                                    break;
                                }
                            }
                        } else if !self_ty.is_none() && world.tys.kind(self_ty).is_int() {
                            bits = world.tys.kind(self_ty).int_bytes() * 8;
                        }
                        if bits > 0 {
                            let masked = if bits == 128 { v } else { v & ((1u128 << bits) - 1) };
                            Some(ConstVal::Int(u128::from(bits - masked.count_ones())))
                        } else {
                            None
                        }
                    }
                    (ConstVal::Int(v), "next_power_of_two", []) => (v as u64).checked_next_power_of_two().map(|n| ConstVal::Int(n as u128)),
                    (left @ ConstVal::Struct(_, _), "saturating_add", [right]) => {
                        let sum = const_duration(world, &left)?.saturating_add(const_duration(world, right)?);
                        const_duration_val(world, sum.as_secs(), sum.subsec_nanos())
                    }
                    (left @ ConstVal::Struct(_, _), "saturating_mul", [ConstVal::Int(factor)]) => {
                        let product = const_duration(world, &left)?.saturating_mul(u32::try_from(*factor).ok()?);
                        const_duration_val(world, product.as_secs(), product.subsec_nanos())
                    }
                    (ConstVal::Int(a), "saturating_add", [ConstVal::Int(b)]) => Some(ConstVal::Int(a.wrapping_add(*b))),
                    (ConstVal::Int(a), "saturating_sub", [ConstVal::Int(b)]) => Some(ConstVal::Int(a.saturating_sub(*b))),
                    (ConstVal::Int(a), "saturating_mul", [ConstVal::Int(b)]) => Some(ConstVal::Int(a.wrapping_mul(*b))),
                    (ConstVal::Int(a), "div_ceil", [ConstVal::Int(b)]) if *b != 0 => Some(ConstVal::Int(a.div_ceil(*b))),
                    (ConstVal::Int(a), "next_multiple_of", [ConstVal::Int(b)]) if *b != 0 => Some(ConstVal::Int(a.next_multiple_of(*b))),
                    (ConstVal::Int(v), "reverse_bits", []) => {
                        let mut bits: u32 = 0;
                        if src.kind(recv_node) == N::ExprPath
                            && let Some(&p) = src.children(recv_node).first()
                            && let Some(d) = resolve_const_path_def(world, items, module, self_ty, &src, p, false)
                        {
                            let dty = world.def_ty[d as usize];
                            if !dty.is_none() && world.tys.kind(dty).is_int() {
                                bits = world.tys.kind(dty).int_bytes() * 8;
                            }
                        } else if src.kind(recv_node) == N::ExprCast
                            && let Some(&tn) = src.children(recv_node).get(1)
                        {
                            let ty = ctfe_numeric_ty(&src, tn);
                            if !ty.is_none() && world.tys.kind(ty).is_int() {
                                bits = world.tys.kind(ty).int_bytes() * 8;
                            }
                        }
                        let rev = match bits {
                            8 => u128::from((v as u8).reverse_bits()),
                            16 => u128::from((v as u16).reverse_bits()),
                            32 => u128::from((v as u32).reverse_bits()),
                            128 => v.reverse_bits(),
                            _ => u128::from((v as u64).reverse_bits()),
                        };
                        Some(ConstVal::Int(rev))
                    }
                    (ConstVal::Int(a), "pow", [ConstVal::Int(b)]) => Some(ConstVal::Int(a.wrapping_pow(*b as u32))),
                    (ConstVal::Int(a), "max", [ConstVal::Int(b)]) => Some(ConstVal::Int(a.max(*b))),
                    (ConstVal::Int(a), "min", [ConstVal::Int(b)]) => Some(ConstVal::Int(a.min(*b))),
                    _ => None,
                };
                if res.is_some() {
                    return res;
                }
            }
            let mut env = Vec::new();
            let mut budget = CTFE_STEPS_MAX;
            let previous = CTFE_SELF_TY.with(|c| c.replace(self_ty));
            let result = ctfe_expr(world, items, file, module, node, &mut env, depth + 1, &mut budget);
            CTFE_SELF_TY.with(|c| c.set(previous));
            ctfe_val(result?)
        }
        N::ExprCall => {
            let children = src.children(node);
            let callee = *children.first()?;
            if src.kind(callee) != N::ExprPath {
                return None;
            }
            let path = *src.children(callee).first()?;
            let segs = segments(&src, path);
            if children.len() == 2 && is_str_from_utf8(world, items, module, &src, &segs) {
                let bytes = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)?;
                let mut budget = CTFE_STEPS_MAX;
                return ctfe_from_utf8(world, bytes, &mut budget);
            }
            if children.len() == 1 {
                if let Some(limit) = primitive_limit_call(&src, &segs) {
                    return Some(limit);
                }
                let last = seg_name(&src, *segs.last()?);
                if matches!(last, "null" | "null_mut") {
                    return Some(ConstVal::Int(0));
                }
                if matches!(last, "size_of" | "align_of")
                    && let Some(ga) = seg_generic_args(&src, *segs.last()?)
                    && let Some(&targ) = src.children(ga).first()
                {
                    let tycx = TyCx {
                        items,
                        module,
                        self_ty,
                        params: Vec::new(),
                        file,
                        body_scope: &[],
                        owner: NONE,
                    };
                    if let Ok(ty) = tycx.lower_ty(world, targ)
                        && ty != Tys::ERROR
                        && !world.tys.has_param(ty)
                        && let Ok(lid) = crate::layout::layout(world, ty)
                    {
                        let lay = &world.layouts[lid as usize];
                        let v = if last == "size_of" { lay.size as u128 } else { lay.align as u128 };
                        return Some(ConstVal::Int(v));
                    }
                }
                if segs.len() >= 2 && last == "uninit" && seg_name(&src, segs[segs.len() - 2]) == "MaybeUninit" {
                    return Some(ConstVal::Uninit);
                }
                if segs.len() >= 2 && last == "new" {
                    let owner = seg_name(&src, segs[segs.len() - 2]);
                    match owner {
                        "Once" => return Some(ConstVal::StdInit(StdInitKind::Once)),
                        "OnceLock" => return Some(ConstVal::StdInit(StdInitKind::OnceLock)),
                        "Condvar" => return Some(ConstVal::Int(0)),
                        "Vec" | "String" => return Some(ConstVal::StdInit(StdInitKind::VecEmpty)),
                        "BTreeMap" | "BTreeSet" => return Some(ConstVal::StdInit(StdInitKind::BTreeMapEmpty)),
                        _ => {}
                    }
                }
            }
            if segs.len() >= 2 && seg_name(&src, segs[segs.len() - 2]) == "Duration" {
                let method = seg_name(&src, segs[segs.len() - 1]);
                let secs_nanos = match (method, children.len()) {
                    ("from_secs", 2) => {
                        let ConstVal::Int(s) = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)? else {
                            return None;
                        };
                        Some((s as u64, 0u32))
                    }
                    ("from_millis", 2) => {
                        let ConstVal::Int(ms) = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)? else {
                            return None;
                        };
                        Some(((ms / 1000) as u64, ((ms % 1000) * 1_000_000) as u32))
                    }
                    ("from_micros", 2) => {
                        let ConstVal::Int(us) = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)? else {
                            return None;
                        };
                        Some(((us / 1_000_000) as u64, ((us % 1_000_000) * 1_000) as u32))
                    }
                    ("from_nanos", 2) => {
                        let ConstVal::Int(ns) = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)? else {
                            return None;
                        };
                        Some(((ns / 1_000_000_000) as u64, (ns % 1_000_000_000) as u32))
                    }
                    ("from_mins", 2) => {
                        let ConstVal::Int(m) = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)? else {
                            return None;
                        };
                        Some(((m * 60) as u64, 0u32))
                    }
                    ("from_hours", 2) => {
                        let ConstVal::Int(h) = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)? else {
                            return None;
                        };
                        Some(((h * 3600) as u64, 0u32))
                    }
                    ("new", 3) => {
                        let ConstVal::Int(s) = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)? else {
                            return None;
                        };
                        let ConstVal::Int(ns) = eval_const_with_self(world, items, file, module, self_ty, children[2], depth + 1)? else {
                            return None;
                        };
                        Some((s.wrapping_add(ns / 1_000_000_000) as u64, (ns % 1_000_000_000) as u32))
                    }
                    _ => None,
                };
                if let Some((secs, nanos)) = secs_nanos
                    && let Some(val) = const_duration_val(world, secs, nanos)
                {
                    return Some(val);
                }
            }
            if segs.len() >= 2 && children.len() == 2 {
                let method = seg_name(&src, segs[segs.len() - 1]);
                let owner = seg_name(&src, segs[segs.len() - 2]);
                if method == "from_bits" && matches!(owner, "f32" | "f64") {
                    let value = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)?;
                    return float_from_bits(K::from_prim_name(owner)?, value);
                }
                if method == "new" && nonzero_new_owner(world, items, module, &src, path) {
                    let ConstVal::Int(value) = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)? else {
                        return None;
                    };
                    return const_nonzero_new(world, value);
                }
                if method == "new_unchecked" && is_nonzero_wrapper(world, items, module, &src, &segs[..segs.len() - 1]) {
                    let value = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)?;
                    return const_nonzero(value);
                }
                if method == "new" {
                    if owner.starts_with("Atomic") || matches!(owner, "Cell" | "UnsafeCell" | "ManuallyDrop") {
                        return eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1);
                    }
                    if owner == "Mutex" {
                        let inner = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)?;
                        return Some(ConstVal::StdInit(StdInitKind::Mutex(Box::new(inner))));
                    }
                    if owner == "RwLock" {
                        let inner = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)?;
                        return Some(ConstVal::StdInit(StdInitKind::RwLock(Box::new(inner))));
                    }
                }
                if matches!(method, "from_le_bytes" | "from_be_bytes" | "from_ne_bytes")
                    && let Some(kind) = K::from_prim_name(owner)
                    && kind.is_int()
                    && let Some(val) = eval_const_with_self(world, items, file, module, self_ty, children[1], depth + 1)
                {
                    return integer_from_bytes(kind, method, val);
                }
            }
            let receiver = const_receiver_for_path(world, items, file, module, self_ty, &src, path, &[], depth + 1)?;
            let def = block_struct(world, items, file, &src, path)
                .or_else(|| resolve_const_path_def_in_file(world, items, file, module, receiver, &src, path, false))?;
            if matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn) {
                let mut args = Vec::with_capacity(children.len() - 1);
                for (index, &arg) in children[1..].iter().enumerate() {
                    args.push(if src.kind(arg) == N::ExprClosure {
                        static_callback(world, items, file, arg, def, index)?
                    } else {
                        eval_const_with_self(world, items, file, module, self_ty, arg, depth + 1)?
                    });
                }
                let mut budget = CTFE_STEPS_MAX;
                if world.kind(def) == DefKind::AssocFn {
                    return ctfe_call_fn(world, items, def, &mut args, receiver, depth + 1, &mut budget);
                }
                return eval_const_fn(world, items, def, args, depth + 1, &mut budget);
            }
            if !matches!(world.kind(def), DefKind::Struct | DefKind::Variant) {
                return None;
            }
            if world.kind(def) == DefKind::Variant {
                let p = world.def_parent[def as usize];
                if p != NONE {
                    world.load_adt(p);
                }
            } else {
                world.load_adt(def);
            }
            if world.kind(def) == DefKind::Struct && !world.def_ctor_fn.contains(def) {
                return None;
            }
            let field_defs = world.def_fields[def as usize].clone();
            let fields = field_defs.len();
            if children.len() - 1 != fields {
                return None;
            }
            let owner = if world.kind(def) == DefKind::Variant {
                world.def_parent[def as usize]
            } else {
                def
            };
            let expected = CTFE_EXPECTED_TY.with(|c| c.get());
            let adt_args = [expected, self_ty]
                .into_iter()
                .find(|&ty| !ty.is_none() && world.tys.kind(ty) == K::Adt && world.tys.a(ty) == owner)
                .map(|ty| world.tys.args_of(ty).to_vec())
                .unwrap_or_default();
            let mut out = Vec::with_capacity(fields);
            for (idx, &arg) in children[1..].iter().enumerate() {
                let raw_fty = field_defs[idx].ty;
                let fty = if !raw_fty.is_none() && !adt_args.is_empty() {
                    world.subst_ty(raw_fty, &adt_args)
                } else {
                    raw_fty
                };
                let prev_exp = CTFE_EXPECTED_TY.with(|c| {
                    c.replace(if !fty.is_none() && !world.tys.has_param(fty) {
                        fty
                    } else {
                        Ty::NONE
                    })
                });
                let v = if src.kind(arg) == N::ExprClosure {
                    static_closure_field(world, items, file, arg, fty)
                } else {
                    eval_const_with_self(world, items, file, module, self_ty, arg, depth + 1)
                };
                CTFE_EXPECTED_TY.with(|c| c.set(prev_exp));
                out.push(v?);
            }
            Some(ConstVal::Struct(def, out))
        }
        N::ExprPath | N::TyPath => {
            let path = src.children(node).first().copied()?;
            let path_kids = src.children(path);
            if path_kids.len() >= 3
                && src.kind(path_kids[0]).category() == nanorust_syntax::Category::Ty
                && src.kind(path_kids[1]) == N::Path
                && src.kind(path_kids[2]) == N::PathSeg
            {
                let tycx = TyCx {
                    items,
                    module,
                    self_ty,
                    params: Vec::new(),
                    file,
                    body_scope: &[],
                    owner: NONE,
                };
                if let Ok(qself_ty) = tycx.lower_ty(world, path_kids[0])
                    && qself_ty != Tys::ERROR
                    && !world.tys.has_param(qself_ty)
                    && let Some((PathRes::Def(trait_def), _)) = tycx.resolve_path(world, path_kids[1])
                    && world.kind(trait_def) == DefKind::Trait
                {
                    let assoc_sym = world.syms.intern(seg_name(&src, path_kids[2]));
                    let imps = world.trait_impls.get(&trait_def).cloned().unwrap_or_default();
                    let mut found_def = None;
                    for imp in imps {
                        let Some(&imp_self) = world.impl_self.get(&imp) else { continue };
                        if imp_self == qself_ty
                            && let Some(&item) = world.impl_items.get(&(imp, assoc_sym))
                            && world.kind(item) == DefKind::AssocConst
                        {
                            found_def = Some(item);
                            break;
                        }
                    }
                    if let Some(assoc_def) = found_def {
                        if let Some(val) = world.const_values.get(&assoc_def) {
                            return Some(val.clone());
                        }
                        if let Some(&def_file) = items.def_file.get(&assoc_def) {
                            let def_node = world.def_node[assoc_def as usize];
                            let def_src = items.files[def_file as usize].src();
                            if let Some(expr) = def_src
                                .children(def_node)
                                .into_iter()
                                .find(|child| def_src.kind(*child).category() == nanorust_syntax::Category::Expr)
                            {
                                let def_mod = module_of(world, assoc_def);
                                if let Some(val) = eval_const_with_self(world, items, def_file, def_mod, qself_ty, expr, depth + 1) {
                                    std::sync::Arc::make_mut(&mut world.const_values).insert(assoc_def, val.clone());
                                    return Some(val);
                                }
                            }
                        }
                    }
                }
            }
            if path_kids.len() == 2
                && src.kind(path_kids[0]) == N::TyPath
                && src.kind(path_kids[1]) == N::PathSeg
                && let Some(&qp) = src.children(path_kids[0]).first()
            {
                let qsegs = segments(&src, qp);
                if qsegs.len() == 1 {
                    let qt = seg_name(&src, qsegs[0]);
                    let cname = seg_name(&src, path_kids[1]);
                    let pkind = if qt == "Self" && !self_ty.is_none() {
                        Some(world.tys.kind(self_ty))
                    } else {
                        K::from_prim_name(qt)
                    };
                    if let Some(pk) = pkind
                        && let Some((_, val)) = prim_assoc_const(pk, cname)
                    {
                        return Some(val);
                    }
                }
            }
            let segs = segments(&src, path);
            if segs.len() == 2
                && let Some(kind) = K::from_prim_name(seg_name(&src, segs[0]))
                && let Some((_, val)) = prim_assoc_const(kind, seg_name(&src, segs[1]))
            {
                return Some(val);
            }
            if segs.len() == 2
                && seg_name(&src, segs[0]) == "Self"
                && !self_ty.is_none()
                && let Some((_, val)) = prim_assoc_const(world.tys.kind(self_ty), seg_name(&src, segs[1]))
            {
                return Some(val);
            }
            let receiver = const_receiver_for_path(world, items, file, module, self_ty, &src, path, &[], depth + 1)?;
            if !receiver.is_none() {
                let last_name = path_kids
                    .last()
                    .copied()
                    .filter(|&k| src.kind(k) == N::PathSeg)
                    .map(|s| seg_name(&src, s))
                    .or_else(|| segs.last().map(|&s| seg_name(&src, s)));
                if let Some(lname) = last_name
                    && let Some((_, val)) = scalar_assoc_const(world, receiver, lname)
                {
                    return Some(val);
                }
            }
            if let &[target, member] = path_kids.as_slice()
                && src.kind(target).category() == nanorust_syntax::Category::Ty
                && src.kind(member) == N::PathSeg
                && !receiver.is_none()
                && world.tys.kind(receiver) == K::Adt
                && world.ext.def_src.contains_key(&world.tys.a(receiver))
                && !world.tys.has_param(receiver)
            {
                let mut found = None;
                for (item, pattern) in world.ext_assoc_consts(receiver, seg_name(&src, member)) {
                    let mut binds = Vec::new();
                    if world.match_ty(pattern, receiver, &mut binds) {
                        if found.is_some() {
                            return None;
                        }
                        found = Some((item, binds));
                    }
                }
                if let Some((item, binds)) = found {
                    if let Some(value) = world.ext_const_val(item) {
                        return Some(value);
                    }
                    if let Some(expr) = world.const_expr_for(item)
                        && !binds.iter().any(|arg| arg.is_none())
                    {
                        let value = world.subst_ty(expr, &binds);
                        let value = world.normalize_deep(value);
                        let ty = world.ext_def_ty(item);
                        if world.tys.kind(value) == K::ConstInt && !ty.is_none() && world.tys.kind(ty).is_int() {
                            return Some(ConstVal::Int(world.tys.const_int_val(value)));
                        }
                    }
                }
            }
            let def = resolve_const_path_def_in_file(world, items, file, module, receiver, &src, path, false)?;
            if world.kind(def) == DefKind::Static {
                return Some(ConstVal::StaticRef(def));
            }
            let generic = const_def_is_generic(world, items, def);
            if !generic {
                if let Some(val) = world.const_values.get(&def) {
                    return Some(val.clone());
                }
                if let Some(val) = world.ext_const_val(def) {
                    return Some(val);
                }
            }
            if let Some(val) = eval_ext_std_const(world, def) {
                return Some(val);
            }
            if generic && world.kind(def) == DefKind::AssocConst && !receiver.is_none() {
                let mut budget = CTFE_STEPS_MAX;
                if let Some(val) = ctfe_eval_assoc_const(world, items, def, receiver, depth + 1, &mut budget) {
                    return Some(val);
                }
            }
            if let Some((rec_id, mc_row)) = world.ext_const_mir(def) {
                let rec = world.ext.recs[rec_id as usize];
                let row = mc_row as usize;
                if rec.u8(nanorust_export::section::S::McKind, row) == nanorust_export::schema::MC_INT {
                    return Some(ConstVal::Int(rec.u128(nanorust_export::section::S::McValue, row)));
                }
            }
            if matches!(world.kind(def), DefKind::Variant | DefKind::Struct) {
                if world.kind(def) == DefKind::Variant {
                    let p = world.def_parent[def as usize];
                    if p != NONE {
                        world.load_adt(p);
                    }
                } else {
                    world.load_adt(def);
                }
                if !world.def_ctor_fn.contains(def) && world.def_fields[def as usize].is_empty() {
                    return Some(ConstVal::Struct(def, Vec::new()));
                }
            }
            if matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn) {
                if world.def_params[def as usize] == 0 {
                    return Some(ConstVal::Struct(def, Vec::new()));
                }
                let segment = *path_kids.last()?;
                let supplied = const_segment_args(world, items, file, module, self_ty, def, &src, segment, &[], depth)?;
                let args = fill_const_type_args(world, items, def, supplied)?;
                return Some(ConstVal::Function(world.tys.fn_def(def, &args)));
            }
            if !matches!(world.kind(def), DefKind::Const | DefKind::AssocConst) {
                return None;
            }
            let def_file = *items.def_file.get(&def)?;
            let def_node = world.def_node[def as usize];
            let def_src = items.files[def_file as usize].src();
            let expr = def_src
                .children(def_node)
                .into_iter()
                .find(|child| def_src.kind(*child).category() == nanorust_syntax::Category::Expr)?;
            let def_mod = module_of(world, def);
            let def_self = if world.kind(def) == DefKind::AssocConst {
                if generic && !receiver.is_none() {
                    receiver
                } else {
                    let parent = world.def_parent[def as usize];
                    world.impl_self.get(&parent).copied().unwrap_or(Ty::NONE)
                }
            } else {
                Ty::NONE
            };
            let val = eval_const_with_self(world, items, def_file, def_mod, def_self, expr, depth + 1)?;
            let val = if generic {
                val
            } else {
                finalize_const_value(world, items, def, val)?
            };
            if !generic {
                std::sync::Arc::make_mut(&mut world.const_values).insert(def, val.clone());
            }
            Some(val)
        }
        _ => None,
    }
}

fn wrap_const_int_for_ty(world: &mut World, ty: Ty, value: u128, depth: u8) -> Option<ConstVal> {
    if depth > 8 {
        return None;
    }
    let k = world.tys.kind(ty);
    if k.is_int() {
        return Some(ConstVal::Int(value));
    }
    if k == K::Adt {
        let def = world.tys.a(ty);
        world.load_adt(def);
        if world.kind(def) == DefKind::Struct && world.def_fields[def as usize].len() == 1 {
            let inner_ty = world.def_fields[def as usize][0].ty;
            let inner = wrap_const_int_for_ty(world, inner_ty, value, depth + 1)?;
            return Some(ConstVal::Struct(def, vec![inner]));
        }
    }
    None
}

fn const_duration(world: &World, value: &ConstVal) -> Option<std::time::Duration> {
    fn scalar(mut value: &ConstVal) -> Option<u128> {
        while let ConstVal::Struct(_, fields) = value {
            let [inner] = fields.as_slice() else { return None };
            value = inner;
        }
        let ConstVal::Int(raw) = value else { return None };
        Some(*raw)
    }
    let ConstVal::Struct(def, fields) = value else { return None };
    if !world.path_eq(*def, "core::time::Duration") {
        return None;
    }
    let [secs, nanos] = fields.as_slice() else { return None };
    let secs = u64::try_from(scalar(secs)?).ok()?;
    let nanos = u32::try_from(scalar(nanos)?).ok()?;
    (nanos < 1_000_000_000).then(|| std::time::Duration::new(secs, nanos))
}

fn const_duration_val(world: &mut World, secs: u64, nanos: u32) -> Option<ConstVal> {
    let dur_def = world.path_def("core::time::Duration")?;
    world.load_adt(dur_def);
    let fields = world.def_fields[dur_def as usize].clone();
    if fields.len() != 2 {
        return None;
    }
    let f0 = wrap_const_int_for_ty(world, fields[0].ty, u128::from(secs), 0)?;
    let f1 = wrap_const_int_for_ty(world, fields[1].ty, u128::from(nanos), 0)?;
    Some(ConstVal::Struct(dur_def, vec![f0, f1]))
}

fn const_nonzero(value: ConstVal) -> Option<ConstVal> {
    match value {
        ConstVal::Int(n) if n != 0 => Some(value),
        ConstVal::FieldAddr(..) => Some(value),
        _ => None,
    }
}

fn is_nonzero_wrapper(world: &mut World, items: &Items, module: u32, src: &Src, owner: &[u32]) -> bool {
    let Some(&last) = owner.last() else { return false };
    if seg_name(src, last).starts_with("NonZero") {
        return true;
    }
    matches!(
        resolve_module_path(world, items, module, src, owner, 0),
        Some(PathRes::Def(def)) if world.path_eq(def, "core::ptr::non_null::NonNull")
    )
}

fn nonzero_new_owner(world: &mut World, items: &Items, module: u32, src: &Src, path: u32) -> bool {
    let segs = segments(src, path);
    if segs.len() >= 2 {
        return is_nonzero_wrapper(world, items, module, src, &segs[..segs.len() - 1]);
    }
    let kids = src.children(path);
    if kids.len() >= 2
        && src.kind(kids[0]) == N::TyPath
        && let Some(&qpath) = src.children(kids[0]).first()
    {
        let qsegs = segments(src, qpath);
        return !qsegs.is_empty() && is_nonzero_wrapper(world, items, module, src, &qsegs);
    }
    false
}

fn block_struct(world: &World, items: &Items, file: u32, src: &Src, path: u32) -> Option<u32> {
    if items.body_struct_names.is_empty() {
        return None;
    }
    let [segment] = *segments(src, path).as_slice() else { return None };
    let name = seg_name(src, segment);
    if !items.body_struct_names.contains(&(file, world.syms.get(name)?)) {
        return None;
    }
    for node in path + 1..src.ast.kind.len() as u32 {
        if src.first(node) > path {
            continue;
        }
        if matches!(src.kind(node), N::ItemFn | N::ItemMod) {
            break;
        }
        if src.kind(node) != N::Block {
            continue;
        }
        for stmt in src.children(node) {
            if src.kind(stmt) == N::StmtItem
                && let Some(item) = src.first_child_of_kind(stmt, N::ItemStruct)
                && let Some(&def) = items.body_item_defs.get(&(file, item))
                && world.name(def) == name
            {
                return Some(def);
            }
        }
    }
    None
}

pub(crate) fn resolve_const_path_def(
    world: &mut World,
    items: &Items,
    module: u32,
    self_ty: Ty,
    src: &Src,
    path: u32,
    types_ns: bool,
) -> Option<u32> {
    let path_kids = src.children(path);
    if path_kids.len() >= 2 && src.kind(path_kids[0]).category() == nanorust_syntax::Category::Ty {
        let assoc_seg = *path_kids.last()?;
        if src.kind(assoc_seg) == N::PathSeg {
            let assoc_sym = world.syms.intern(seg_name(src, assoc_seg));
            let qself = if src.kind(path_kids[0]) == N::TyPath
                && let Some(&qp) = src.children(path_kids[0]).first()
            {
                let qsegs = segments(src, qp);
                if qsegs.len() == 1 {
                    let qt = seg_name(src, qsegs[0]);
                    if qt == "Self" {
                        self_ty
                    } else if let Some(pk) = K::from_prim_name(qt) {
                        Tys::prim(pk)
                    } else {
                        let qsym = world.syms.intern(qt);
                        lookup_in(world, items, module, qsym, true, 0)
                            .or_else(|| world.prelude_def(qt, true))
                            .map(|d| world.tys.adt(d, &[]))
                            .unwrap_or(Ty::NONE)
                    }
                } else if let Some(PathRes::Def(d)) = resolve_module_path(world, items, module, src, &qsegs, 0)
                    && matches!(world.kind(d), DefKind::Struct | DefKind::Enum | DefKind::Union)
                {
                    world.tys.adt(d, &[])
                } else {
                    Ty::NONE
                }
            } else {
                Ty::NONE
            };
            let trait_def = if path_kids.len() >= 3 && src.kind(path_kids[1]) == N::Path {
                let tsegs = segments(src, path_kids[1]);
                match resolve_module_path(world, items, module, src, &tsegs, 0) {
                    Some(PathRes::Def(td)) if world.kind(td) == DefKind::Trait => Some(td),
                    _ => None,
                }
            } else {
                None
            };
            if !qself.is_none() {
                let mut best: Option<(u32, u32)> = None;
                for (&imp, &imp_self) in world.impl_self.iter() {
                    if imp_self == qself
                        && trait_def.is_none_or(|td| world.impl_trait.get(&imp).is_some_and(|(it, _)| *it == td))
                        && let Some(&item) = world.impl_items.get(&(imp, assoc_sym))
                        && best.is_none_or(|(bimp, _)| imp < bimp)
                    {
                        best = Some((imp, item));
                    }
                }
                if let Some((_, item)) = best {
                    return Some(item);
                }
                if let Some(td) = trait_def
                    && let Some(&item) = world.trait_items.get(&(td, assoc_sym))
                {
                    return Some(item);
                }
            }
        }
    }
    let segs = segments(src, path);
    if segs.len() == 1 {
        let text = seg_name(src, segs[0]);
        if text == "Self" && !self_ty.is_none() && world.tys.kind(self_ty) == K::Adt {
            return Some(world.tys.a(self_ty));
        }
        let sym = world.syms.intern(text);
        return lookup_in(world, items, module, sym, types_ns, 0).or_else(|| world.prelude_def(text, types_ns));
    }
    let (last, prefix) = segs.split_last()?;
    let name = world.syms.intern(seg_name(src, *last));
    let parent_def = if prefix.len() == 1 && seg_name(src, prefix[0]) == "Self" {
        if !self_ty.is_none() && world.tys.kind(self_ty) == K::Adt {
            world.tys.a(self_ty)
        } else if !self_ty.is_none() {
            let mut best: Option<(u32, u32)> = None;
            for (&imp, &imp_self) in world.impl_self.iter() {
                if imp_self == self_ty
                    && let Some(&item) = world.impl_items.get(&(imp, name))
                    && world.kind(item) == DefKind::AssocConst
                    && best.is_none_or(|(bimp, _)| imp < bimp)
                {
                    best = Some((imp, item));
                }
            }
            return best.map(|(_, item)| item);
        } else {
            return None;
        }
    } else if let Some(found) = resolve_module_path(world, items, module, src, prefix, 0) {
        match found {
            PathRes::Def(parent) | PathRes::Module(parent) => {
                if matches!(world.kind(parent), DefKind::Mod | DefKind::Crate)
                    && prefix.len() == 1
                    && member(world, items, parent, name, types_ns, 0).is_none()
                    && let Some(kind) = K::from_prim_name(seg_name(src, prefix[0]))
                {
                    let prim_ty = Tys::prim(kind);
                    let mut best: Option<(u32, u32)> = None;
                    for (&imp, &imp_self) in world.impl_self.iter() {
                        if imp_self == prim_ty
                            && let Some(&item) = world.impl_items.get(&(imp, name))
                            && world.kind(item) == DefKind::AssocConst
                            && best.is_none_or(|(bimp, _)| imp < bimp)
                        {
                            best = Some((imp, item));
                        }
                    }
                    return best.map(|(_, item)| item);
                }
                parent
            }
            _ => return None,
        }
    } else if prefix.len() == 1
        && let Some(kind) = K::from_prim_name(seg_name(src, prefix[0]))
    {
        let prim_ty = Tys::prim(kind);
        let mut best: Option<(u32, u32)> = None;
        for (&imp, &imp_self) in world.impl_self.iter() {
            if imp_self == prim_ty
                && let Some(&item) = world.impl_items.get(&(imp, name))
                && world.kind(item) == DefKind::AssocConst
                && best.is_none_or(|(bimp, _)| imp < bimp)
            {
                best = Some((imp, item));
            }
        }
        return best.map(|(_, item)| item);
    } else {
        return None;
    };
    let mut parent_def = parent_def;
    let mut alias_hops = 0u8;
    while world.kind(parent_def) == DefKind::TyAlias && alias_hops < 8 {
        let target = world.def_ty[parent_def as usize];
        if target.is_none() || world.tys.kind(target) != K::Adt {
            return None;
        }
        parent_def = world.tys.a(target);
        alias_hops += 1;
    }
    match world.kind(parent_def) {
        DefKind::Mod | DefKind::Crate => member(world, items, parent_def, name, types_ns, 0),
        DefKind::Enum => {
            world.load_adt(parent_def);
            if let Some(&variant) = world.def_variants[parent_def as usize]
                .iter()
                .find(|&&v| world.def_name[v as usize] == name)
            {
                return Some(variant);
            }
            for imp in world.inherent.get(&parent_def).cloned().unwrap_or_default() {
                if let Some(&item) = world.impl_items.get(&(imp, name)) {
                    return Some(item);
                }
            }
            let adt_ty = world.tys.adt(parent_def, &[]);
            let name_str = world.syms.str(name).to_string();
            let ext_consts = world.ext_assoc_consts(adt_ty, &name_str);
            if let Some((d, _)) = ext_consts.first() {
                return Some(*d);
            }
            let ext_fns = world.ext_methods_sym(adt_ty, name, false);
            ext_fns.first().map(|(d, _)| *d)
        }
        DefKind::Struct | DefKind::Union => {
            if let Some(imps) = world.inherent.get(&parent_def) {
                for &imp in imps {
                    if let Some(&item) = world.impl_items.get(&(imp, name)) {
                        return Some(item);
                    }
                }
            }
            let mut best: Option<(u32, u32)> = None;
            for (&imp, &imp_self) in world.impl_self.iter() {
                if world.tys.kind(imp_self) == K::Adt
                    && world.tys.a(imp_self) == parent_def
                    && let Some(&item) = world.impl_items.get(&(imp, name))
                    && world.kind(item) == DefKind::AssocConst
                    && best.is_none_or(|(bimp, _)| imp < bimp)
                {
                    best = Some((imp, item));
                }
            }
            if let Some((_, item)) = best {
                return Some(item);
            }
            let adt_ty = world.tys.adt(parent_def, &[]);
            let name_str = world.syms.str(name).to_string();
            let ext_consts = world.ext_assoc_consts(adt_ty, &name_str);
            if let Some((d, _)) = ext_consts.first() {
                return Some(*d);
            }
            let ext_fns = world.ext_methods_sym(adt_ty, name, false);
            ext_fns.first().map(|(d, _)| *d)
        }
        _ => None,
    }
}

const CTFE_STEPS_MAX: u32 = 2_000_000;
const CTFE_DEPTH_MAX: u32 = 128;
const CTFE_AGGREGATE_REPEAT_MAX: usize = 4096;

enum CtfeCtrl {
    Val(ConstVal),
    Ret(ConstVal),
    Break(ConstVal, Ty),
    Continue,
}

fn projected_const(world: &mut World, parent: u32, index: usize, args: &[Ty], name: &str) -> Option<(u32, Vec<Ty>)> {
    let param = world.tys.param(index as u32);
    let bounds = world.bounds.get(&parent)?.clone();
    let mut resolved = None;
    for (ty, trait_def, bound_args) in bounds {
        if ty != param {
            continue;
        }
        let Some(item) = world.trait_assoc_const(trait_def, name) else {
            continue;
        };
        let mut call_args = vec![*args.get(index)?];
        for arg in bound_args {
            call_args.push(world.subst_ty(arg, args));
        }
        let target = world.resolve_trait_call(item, &call_args)?;
        if resolved.as_ref().is_some_and(|prior| *prior != target) {
            return None;
        }
        resolved = Some(target);
    }
    resolved
}

pub(crate) fn eval_const_instance(world: &mut World, items: &Items, def: u32, args: &[Ty]) -> Option<ConstVal> {
    let mut budget = CTFE_STEPS_MAX;
    ctfe_const_instance(world, items, def, args, 0, &mut budget)
}

fn ctfe_const_instance(world: &mut World, items: &Items, def: u32, args: &[Ty], depth: u32, budget: &mut u32) -> Option<ConstVal> {
    if depth > CTFE_DEPTH_MAX || *budget == 0 {
        return None;
    }
    let file = *items.def_file.get(&def)?;
    let parent = world.def_parent[def as usize];
    let (params, concrete) = if world.kind(parent) == DefKind::Trait {
        let &[ty] = args else { return None };
        if world.tys.has_param(ty) {
            return None;
        }
        (&[][..], ty)
    } else {
        let params = items.params.get(&parent)?;
        if params.len() != args.len() {
            return None;
        }
        let self_ty = world.impl_self.get(&parent).copied()?;
        (params.as_slice(), world.subst_ty(self_ty, args))
    };
    let src = items.files[file as usize].src();
    let node = world.def_node[def as usize];
    let body = src
        .children(node)
        .into_iter()
        .find(|&child| src.kind(child).category() == nanorust_syntax::Category::Expr)?;
    let mut env = Vec::new();
    for (index, &arg) in args.iter().take(params.len()).enumerate() {
        if world.tys.kind(arg) == K::ConstInt {
            env.push(ctfe_const_param_binding(world, items, parent, index as u32, arg)?);
        }
    }
    let module = module_of(world, def);
    let previous = CTFE_SELF_TY.with(|cell| cell.replace(concrete));
    let instance = CTFE_INSTANCE.with(|cell| cell.replace((def, world.tys.tuple(args))));
    let declared = world.def_ty[def as usize];
    let expected = if declared.is_none() {
        Ty::NONE
    } else {
        world.subst_ty(declared, args)
    };
    let old_expected = CTFE_EXPECTED_TY.with(|cell| cell.replace(expected));
    let result = ctfe_expr(world, items, file, module, body, &mut env, depth, budget);
    CTFE_EXPECTED_TY.with(|cell| cell.set(old_expected));
    CTFE_INSTANCE.with(|cell| cell.set(instance));
    CTFE_SELF_TY.with(|cell| cell.set(previous));
    ctfe_val(result?)
}

pub fn eval_const_fn(world: &mut World, items: &Items, def: u32, args: Vec<ConstVal>, depth: u32, budget: &mut u32) -> Option<ConstVal> {
    if world.ext.def_src.contains_key(&def) {
        return crate::program::eval_imported_const_fn(world, def, &args);
    }
    eval_const_fn_with_consts(world, items, def, args, &[], depth, budget)
}

fn eval_const_fn_with_consts(
    world: &mut World,
    items: &Items,
    def: u32,
    args: Vec<ConstVal>,
    const_bindings: &[(String, ConstVal)],
    depth: u32,
    budget: &mut u32,
) -> Option<ConstVal> {
    if depth > CTFE_DEPTH_MAX || *budget == 0 {
        return None;
    }
    let file = *items.def_file.get(&def)?;
    let fn_node = world.def_node[def as usize];
    let module = module_of(world, def);
    let src = items.files[file as usize].src();
    let mut param_pats = Vec::new();
    let mut body = NONE;
    for child in src.children(fn_node) {
        match src.kind(child) {
            N::SelfParam => {
                param_pats.push((NONE, Ty::NONE));
            }
            N::Param => {
                let pchildren = src.children(child);
                if let Some(&pat) = pchildren.first() {
                    let ty = ctfe_param_ty(world, def, param_pats.len(), &src, pchildren.get(1).copied());
                    param_pats.push((pat, ty));
                }
            }
            N::Block | N::ExprBlock => body = child,
            _ => {}
        }
    }
    if body == NONE || param_pats.len() != args.len() {
        return None;
    }
    let fn_self_ty = if world.kind(def) == DefKind::AssocFn {
        let parent = world.def_parent[def as usize];
        world.impl_self.get(&parent).copied().unwrap_or(Ty::NONE)
    } else {
        Ty::NONE
    };
    let mut env = Vec::with_capacity(const_bindings.len() + args.len() + 8);
    for (name, value) in const_bindings {
        env.push(CtfeBinding {
            name: name.clone(),
            value: value.clone(),
            ty: Ty::NONE,
        });
    }
    for ((pat, ty), value) in param_pats.into_iter().zip(args) {
        if pat == NONE {
            let ty = if ty.is_none() && !world.tys.has_param(fn_self_ty) {
                fn_self_ty
            } else {
                ty
            };
            env.push(CtfeBinding {
                name: "self".to_string(),
                value,
                ty,
            });
        } else {
            ctfe_bind_pat(&src, pat, value, ty, &mut env)?;
        }
    }
    let prev_self = CTFE_SELF_TY.with(|c| c.replace(fn_self_ty));
    let res = ctfe_expr(world, items, file, module, body, &mut env, depth + 1, budget);
    CTFE_SELF_TY.with(|c| c.set(prev_self));
    match res? {
        CtfeCtrl::Val(v) | CtfeCtrl::Ret(v) => Some(v),
        _ => None,
    }
}

#[derive(Clone)]
struct CtfeBinding {
    name: String,
    value: ConstVal,
    ty: Ty,
}

fn const_def_is_generic(world: &World, items: &Items, def: u32) -> bool {
    if world.def_params.get(def as usize).copied().unwrap_or(0) != 0 {
        return true;
    }
    let parent = world.def_parent.get(def as usize).copied().unwrap_or(NONE);
    if parent == NONE || !matches!(world.kind(parent), DefKind::Impl | DefKind::Trait) {
        return false;
    }
    world.def_params.get(parent as usize).copied().unwrap_or(0) != 0
        || items.params.get(&parent).is_some_and(|params| !params.is_empty())
        || world.def_param_kinds.get(&parent).is_some_and(|kinds| !kinds.is_empty())
}

#[allow(clippy::too_many_arguments)]
fn ctfe_const_arg_ty(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    self_ty: Ty,
    node: u32,
    env: &[CtfeBinding],
    depth: u32,
) -> Option<Ty> {
    if depth > CTFE_DEPTH_MAX {
        return None;
    }
    let src = items.files[file as usize].src();
    let node = if src.kind(node) == N::ConstArg {
        src.children(node).first().copied().unwrap_or(node)
    } else {
        node
    };
    let mut local = env.to_vec();
    let mut budget = CTFE_STEPS_MAX;
    let previous = CTFE_SELF_TY.with(|cell| cell.replace(self_ty));
    let result = ctfe_expr(world, items, file, module, node, &mut local, depth + 1, &mut budget);
    CTFE_SELF_TY.with(|cell| cell.set(previous));
    let value = match result? {
        CtfeCtrl::Val(value) => value,
        _ => return None,
    };
    const_val_to_const_ty(world, &value)
}

#[allow(clippy::too_many_arguments)]
fn const_segment_args(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    self_ty: Ty,
    def: u32,
    src: &Src,
    seg: u32,
    env: &[CtfeBinding],
    depth: u32,
) -> Option<Vec<Ty>> {
    let Some(generic) = seg_generic_args(src, seg) else {
        return Some(Vec::new());
    };
    let local_names = items.params.get(&def).cloned();
    let mut kinds = world.def_param_kinds.get(&def).cloned();
    if kinds.is_none() && world.ext.def_src.contains_key(&def) {
        kinds = world.param_kinds(def);
    }
    let mut count = world.def_params.get(def as usize).copied().unwrap_or(0) as usize;
    if count == 0 {
        count = kinds.as_ref().map_or_else(|| local_names.as_ref().map_or(0, Vec::len), Vec::len);
    }
    let mut non_lifetime = Vec::with_capacity(count);
    for index in 0..count {
        let is_lifetime = if let Some(kinds) = &kinds {
            kinds.get(index) == Some(&nanorust_export::schema::PARAM_LIFETIME)
        } else if let Some(names) = &local_names {
            names.get(index).is_some_and(|&sym| world.syms.str(sym).starts_with('\''))
        } else {
            false
        };
        if !is_lifetime {
            non_lifetime.push(index);
        }
    }
    let mut args = Vec::new();
    let mut arg_index = 0usize;
    for arg in src.children(generic) {
        if src.kind(arg) == N::Lifetime {
            continue;
        }
        let param_index = *non_lifetime.get(arg_index)?;
        arg_index += 1;
        let is_const = kinds
            .as_ref()
            .is_some_and(|kinds| kinds.get(param_index) == Some(&nanorust_export::schema::PARAM_CONST));
        let category = src.kind(arg).category();
        if is_const || src.kind(arg) == N::ConstArg || category == nanorust_syntax::Category::Expr {
            args.push(ctfe_const_arg_ty(world, items, file, module, self_ty, arg, env, depth + 1)?);
        } else if category == nanorust_syntax::Category::Ty {
            let cx = TyCx {
                items,
                module,
                self_ty,
                params: Vec::new(),
                file,
                body_scope: &[],
                owner: NONE,
            };
            args.push(cx.lower_ty(world, arg).ok()?);
        } else {
            return None;
        }
    }
    Some(args)
}

fn fill_const_type_args(world: &mut World, items: &Items, def: u32, given: Vec<Ty>) -> Option<Vec<Ty>> {
    let local_names = items.params.get(&def).cloned();
    let mut kinds = world.def_param_kinds.get(&def).cloned();
    if kinds.is_none() && world.ext.def_src.contains_key(&def) {
        kinds = world.param_kinds(def);
    }
    let mut count = world.def_params.get(def as usize).copied().unwrap_or(0) as usize;
    if count == 0 {
        count = kinds.as_ref().map_or_else(|| local_names.as_ref().map_or(0, Vec::len), Vec::len);
    }
    let mut given = given.into_iter();
    let mut full = Vec::with_capacity(count);
    for index in 0..count {
        let is_lifetime = if let Some(kinds) = &kinds {
            kinds.get(index) == Some(&nanorust_export::schema::PARAM_LIFETIME)
        } else if let Some(names) = &local_names {
            names.get(index).is_some_and(|&sym| world.syms.str(sym).starts_with('\''))
        } else {
            false
        };
        if is_lifetime {
            full.push(Tys::REGION);
            continue;
        }
        if let Some(arg) = given.next() {
            full.push(arg);
            continue;
        }
        let default = if local_names.is_some() {
            local_param_default(world, items, def, index)
        } else {
            world.param_default(def, index)
        }?;
        let default = world.subst_ty(default, &full);
        full.push(default);
    }
    if given.next().is_some() {
        return None;
    }
    Some(full)
}

#[allow(clippy::too_many_arguments)]
fn const_receiver_ty(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    self_ty: Ty,
    src: &Src,
    path: u32,
    env: &[CtfeBinding],
    depth: u32,
) -> Option<Ty> {
    let path_kids = src.children(path);
    if path_kids.len() >= 2 && src.kind(path_kids[0]).category() == nanorust_syntax::Category::Ty {
        let cx = TyCx {
            items,
            module,
            self_ty,
            params: Vec::new(),
            file,
            body_scope: &[],
            owner: NONE,
        };
        return cx.lower_ty(world, path_kids[0]).ok();
    }
    let segs = segments(src, path);
    if segs.len() < 2 {
        return None;
    }
    let receiver = &segs[..segs.len() - 1];
    if receiver.len() == 1 && seg_name(src, receiver[0]) == "Self" {
        return (!self_ty.is_none()).then_some(self_ty);
    }
    let last = *receiver.last()?;
    let def = match resolve_module_path(world, items, module, src, receiver, 0) {
        Some(PathRes::Prim(kind)) => return Some(Tys::prim(kind)),
        Some(PathRes::Param(index)) => return Some(world.tys.param(index)),
        Some(PathRes::Def(def)) => def,
        _ => {
            if receiver.len() == 1
                && let Some(kind) = K::from_prim_name(seg_name(src, last))
            {
                return Some(Tys::prim(kind));
            }
            return None;
        }
    };
    let given = const_segment_args(world, items, file, module, self_ty, def, src, last, env, depth + 1)?;
    match world.kind(def) {
        DefKind::Struct | DefKind::Enum | DefKind::Union => {
            if let Some(full) = fill_const_type_args(world, items, def, given) {
                return Some(world.tys.adt(def, &full));
            }
            let expected = CTFE_EXPECTED_TY.with(|c| c.get());
            if !expected.is_none() && !world.tys.has_param(expected) && world.tys.kind(expected) == K::Adt && world.tys.a(expected) == def {
                return Some(expected);
            }
            None
        }
        DefKind::TyAlias => {
            let aliased = if items.def_file.contains_key(&def) {
                world.def_ty[def as usize]
            } else {
                world.ext_def_ty(def)
            };
            if aliased.is_none() {
                return None;
            }
            let full = fill_const_type_args(world, items, def, given)?;
            let substituted = world.subst_ty(aliased, &full);
            Some(world.normalize_deep(substituted))
        }
        _ => None,
    }
}

fn const_path_requires_explicit_receiver(world: &mut World, items: &Items, module: u32, src: &Src, path: u32) -> bool {
    let path_kids = src.children(path);
    if path_kids.len() >= 2 && src.kind(path_kids[0]).category() == nanorust_syntax::Category::Ty {
        return true;
    }
    let segs = segments(src, path);
    if segs.len() < 2 {
        return false;
    }
    let receiver = &segs[..segs.len() - 1];
    if receiver.len() == 1 {
        let name = seg_name(src, receiver[0]);
        if name == "Self" {
            return false;
        }
        if K::from_prim_name(name).is_some() {
            return true;
        }
    }
    match resolve_module_path(world, items, module, src, receiver, 0) {
        Some(PathRes::Def(def)) => matches!(world.kind(def), DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::TyAlias),
        Some(PathRes::Prim(_) | PathRes::Param(_)) => true,
        Some(PathRes::Module(_) | PathRes::SelfTy | PathRes::SelfValue) => false,
        None => true,
    }
}

#[allow(clippy::too_many_arguments)]
fn const_receiver_for_path(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    self_ty: Ty,
    src: &Src,
    path: u32,
    env: &[CtfeBinding],
    depth: u32,
) -> Option<Ty> {
    if let Some(receiver) = const_receiver_ty(world, items, file, module, self_ty, src, path, env, depth) {
        return Some(receiver);
    }
    if const_path_requires_explicit_receiver(world, items, module, src, path) {
        let path_kids = src.children(path);
        let has_qself = path_kids.len() >= 2 && src.kind(path_kids[0]).category() == nanorust_syntax::Category::Ty;
        let segs = segments(src, path);
        let has_explicit_args = segs.len() >= 2 && seg_generic_args(src, segs[segs.len() - 2]).is_some();
        if has_qself || has_explicit_args {
            return None;
        }
        return Some(Ty::NONE);
    }
    Some(self_ty)
}

#[allow(clippy::too_many_arguments)]
fn const_value_path_ty(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    self_ty: Ty,
    src: &Src,
    path: u32,
    env: &[CtfeBinding],
    depth: u32,
) -> Option<Ty> {
    if depth > CTFE_DEPTH_MAX {
        return None;
    }
    let segs = segments(src, path);
    let &seg = segs.last()?;
    let name = seg_name(src, seg);
    let def = if segs.len() == 1 {
        if name == "Self" {
            return (!self_ty.is_none()).then_some(self_ty);
        }
        if let Some(kind) = K::from_prim_name(name) {
            return Some(Tys::prim(kind));
        }
        let sym = world.syms.intern(name);
        lookup_in(world, items, module, sym, true, 0).or_else(|| world.prelude_def(name, true))?
    } else {
        match resolve_module_path(world, items, module, src, &segs, 0) {
            Some(PathRes::Def(def)) => def,
            Some(PathRes::Prim(kind)) => return Some(Tys::prim(kind)),
            Some(PathRes::SelfTy) => return (!self_ty.is_none()).then_some(self_ty),
            _ => return None,
        }
    };
    match world.kind(def) {
        DefKind::Struct | DefKind::Enum | DefKind::Union => {
            let given = const_segment_args(world, items, file, module, self_ty, def, src, seg, env, depth + 1)?;
            let full = fill_const_type_args(world, items, def, given)?;
            Some(world.tys.adt(def, &full))
        }
        DefKind::TyAlias => {
            let aliased = if items.def_file.contains_key(&def) {
                world.def_ty[def as usize]
            } else {
                world.ext_def_ty(def)
            };
            if aliased.is_none() {
                return None;
            }
            let given = const_segment_args(world, items, file, module, self_ty, def, src, seg, env, depth + 1)?;
            let full = fill_const_type_args(world, items, def, given)?;
            let substituted = world.subst_ty(aliased, &full);
            Some(world.normalize_deep(substituted))
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_const_path_def_in_file(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    self_ty: Ty,
    src: &Src,
    path: u32,
    types_ns: bool,
) -> Option<u32> {
    let kids = src.children(path);
    if kids.len() >= 2
        && src.kind(kids[0]).category() == nanorust_syntax::Category::Ty
        && let Some(&assoc_seg) = kids.last()
        && src.kind(assoc_seg) == N::PathSeg
    {
        let receiver = const_receiver_ty(world, items, file, module, self_ty, src, path, &[], 0)?;
        if !receiver.is_none() {
            let assoc_sym = world.syms.intern(seg_name(src, assoc_seg));
            let trait_def = if kids.len() >= 3 && src.kind(kids[1]) == N::Path {
                let tsegs = segments(src, kids[1]);
                match resolve_module_path(world, items, module, src, &tsegs, 0) {
                    Some(PathRes::Def(td)) if world.kind(td) == DefKind::Trait => Some(td),
                    _ => None,
                }
            } else {
                None
            };
            let candidates: Vec<(u32, Ty)> = world.impl_self.iter().map(|(&imp, &imp_self)| (imp, imp_self)).collect();
            let mut best: Option<(u32, u32)> = None;
            for (imp, imp_self) in candidates {
                let matches = imp_self == receiver || {
                    let mut binds = Vec::new();
                    world.match_ty(imp_self, receiver, &mut binds)
                };
                if matches
                    && trait_def.is_none_or(|td| world.impl_trait.get(&imp).is_some_and(|(it, _)| *it == td))
                    && let Some(&item) = world.impl_items.get(&(imp, assoc_sym))
                    && best.is_none_or(|(bimp, _)| imp < bimp)
                {
                    best = Some((imp, item));
                }
            }
            if let Some((_, item)) = best {
                return Some(item);
            }
            if let Some(td) = trait_def
                && let Some(&item) = world.trait_items.get(&(td, assoc_sym))
            {
                return Some(item);
            }
        }
    }
    if let Some(def) = resolve_const_path_def(world, items, module, self_ty, src, path, types_ns) {
        return Some(def);
    }
    let segs = segments(src, path);
    if types_ns || self_ty.is_none() || segs.len() < 2 || world.tys.has_param(self_ty) {
        return None;
    }
    let name = seg_name(src, *segs.last()?);
    let mut candidates = world
        .impl_trait
        .iter()
        .filter_map(|(&imp, (td, _))| (world.impl_self.get(&imp) == Some(&self_ty) && world.def_params[*td as usize] == 1).then_some(*td))
        .collect::<Vec<_>>();
    candidates.sort_unstable();
    candidates.dedup();
    let mut found = None;
    for td in candidates {
        let sym = world.def_name[td as usize];
        if lookup_in(world, items, module, sym, true, 0) == Some(td)
            && let Some(item) = world.trait_assoc_const(td, name)
        {
            if found.is_some() {
                return None;
            }
            found = Some(item);
        }
    }
    found
}

fn ctfe_const_param_binding(world: &mut World, items: &Items, owner: u32, index: u32, arg: Ty) -> Option<CtfeBinding> {
    if world.tys.kind(arg) != K::ConstInt {
        return None;
    }
    let name_sym = *items.params.get(&owner)?.get(index as usize)?;
    if name_sym == NONE {
        return None;
    }
    let ty = const_param_ty(world, items, owner, index);
    let raw = world.tys.const_int_val(arg);
    let value = match world.tys.kind(ty) {
        K::Bool if raw <= 1 => ConstVal::Bool(raw != 0),
        K::Char => ConstVal::Char(raw as u32),
        k if k.is_int() => ConstVal::Int(raw),
        _ => return None,
    };
    Some(CtfeBinding {
        name: world.syms.str(name_sym).to_string(),
        value,
        ty,
    })
}

fn ctfe_impl_context(world: &mut World, items: &Items, def: u32, self_ty: Ty) -> Option<Vec<CtfeBinding>> {
    if self_ty.is_none() || world.tys.has_param(self_ty) {
        return None;
    }
    let parent = world.def_parent.get(def as usize).copied().unwrap_or(NONE);
    if parent == NONE || world.kind(parent) != DefKind::Impl {
        return None;
    }
    let impl_self = *world.impl_self.get(&parent)?;
    let mut binds = Vec::new();
    if !world.match_ty(impl_self, self_ty, &mut binds) {
        return None;
    }
    let count = items.params.get(&parent).map_or(0, Vec::len);
    let mut out = Vec::new();
    for idx in 0..count {
        if let Some(&arg) = binds.get(idx).filter(|arg| !arg.is_none())
            && let Some(binding) = ctfe_const_param_binding(world, items, parent, idx as u32, arg)
        {
            out.push(binding);
        }
    }
    Some(out)
}

fn ctfe_eval_assoc_const(world: &mut World, items: &Items, def: u32, self_ty: Ty, depth: u32, budget: &mut u32) -> Option<ConstVal> {
    if depth > CTFE_DEPTH_MAX || *budget == 0 {
        return None;
    }
    if self_ty.is_none() || world.tys.has_param(self_ty) {
        return None;
    }
    let parent = world.def_parent[def as usize];
    if world.kind(parent) == DefKind::Trait {
        let (item, args) = world.resolve_trait_call(def, &[self_ty])?;
        return ctfe_const_instance(world, items, item, &args, depth + 1, budget);
    }
    let pattern = *world.impl_self.get(&parent)?;
    let mut args = Vec::new();
    if !world.match_ty(pattern, self_ty, &mut args) {
        return None;
    }
    ctfe_const_instance(world, items, def, &args, depth + 1, budget)
}

fn ctfe_call_fn(
    world: &mut World,
    items: &Items,
    def: u32,
    args: &mut [ConstVal],
    caller_self: Ty,
    depth: u32,
    budget: &mut u32,
) -> Option<ConstVal> {
    if depth > CTFE_DEPTH_MAX || *budget == 0 {
        return None;
    }
    *budget = budget.checked_sub(1)?;
    if let Some(value) = crate::program::eval_imported_const_fn(world, def, args) {
        return Some(value);
    }
    if !items.def_file.contains_key(&def)
        && let Some(value) = ext_wake_ctor(world, def, args)
    {
        return Some(value);
    }
    if world.ext.def_src.contains_key(&def) && world.name(def) == "new" && matches!(args.len(), 4 | 8) {
        let sig = world.ext_def_ty(def);
        if !sig.is_none() && world.tys.kind(sig) == K::FnPtr {
            let ret = *world.tys.args_of(sig).last()?;
            if world.tys.kind(ret) == K::Adt {
                let adt = world.tys.a(ret);
                if args.len() == 4 && world.path_eq(adt, "core::net::ip_addr::Ipv4Addr") {
                    let bytes = args
                        .iter()
                        .map(|value| {
                            let ConstVal::Int(octet) = value else { return None };
                            u8::try_from(*octet).ok()
                        })
                        .collect::<Option<Vec<_>>>()?;
                    return Some(ConstVal::RawBytes(bytes));
                }
                if args.len() == 8 && world.path_eq(adt, "core::net::ip_addr::Ipv6Addr") {
                    let mut bytes = Vec::with_capacity(16);
                    for value in args {
                        let ConstVal::Int(segment) = value else { return None };
                        bytes.extend_from_slice(&u16::try_from(*segment).ok()?.to_be_bytes());
                    }
                    return Some(ConstVal::RawBytes(bytes));
                }
            }
        }
    }
    let file = *items.def_file.get(&def)?;
    let fn_node = world.def_node[def as usize];
    if fn_node == NONE {
        return None;
    }
    let module = module_of(world, def);
    let src = items.files[file as usize].src();
    let mut param_pats = Vec::new();
    let mut body = NONE;
    for child in src.children(fn_node) {
        match src.kind(child) {
            N::SelfParam => param_pats.push((NONE, Ty::NONE)),
            N::Param => {
                let pchildren = src.children(child);
                if let Some(&pat) = pchildren.first() {
                    let ty = ctfe_param_ty(world, def, param_pats.len(), &src, pchildren.get(1).copied());
                    param_pats.push((pat, ty));
                }
            }
            N::Block | N::ExprBlock => body = child,
            _ => {}
        }
    }
    if body == NONE || param_pats.len() != args.len() {
        return None;
    }
    let current_self = CTFE_SELF_TY.with(|cell| cell.get());
    let fn_self_ty = if world.kind(def) == DefKind::AssocFn {
        let parent = world.def_parent[def as usize];
        let impl_self = world.impl_self.get(&parent).copied().unwrap_or(Ty::NONE);
        let candidate = if !caller_self.is_none() { caller_self } else { current_self };
        if !candidate.is_none()
            && !world.tys.has_param(candidate)
            && (impl_self == candidate || {
                let mut binds = Vec::new();
                world.match_ty(impl_self, candidate, &mut binds)
            })
        {
            candidate
        } else if !impl_self.is_none() {
            impl_self
        } else {
            Ty::NONE
        }
    } else {
        Ty::NONE
    };
    let mut env = if !fn_self_ty.is_none() {
        ctfe_impl_context(world, items, def, fn_self_ty).unwrap_or_default()
    } else {
        Vec::new()
    };
    if world.kind(def) == DefKind::Fn && world.def_params[def as usize] > 0 {
        let expected = CTFE_EXPECTED_TY.with(|cell| cell.get());
        let sig = world.def_ty[def as usize];
        let mut binds = Vec::new();
        if !expected.is_none()
            && !world.tys.has_param(expected)
            && !sig.is_none()
            && world.tys.kind(sig) == K::FnPtr
            && let Some(&ret) = world.tys.args_of(sig).last()
            && world.match_ty(ret, expected, &mut binds)
        {
            for (index, arg) in binds.into_iter().enumerate() {
                if !arg.is_none()
                    && let Some(binding) = ctfe_const_param_binding(world, items, def, index as u32, arg)
                {
                    env.push(binding);
                }
            }
        }
    }
    let mut references = Vec::new();
    for ((pat, ty), slot) in param_pats.into_iter().zip(args) {
        let value = std::mem::replace(slot, ConstVal::Uninit);
        if matches!(value, ConstVal::Ref(_)) && pat != NONE && src.kind(pat) == N::PatIdent {
            references.push((slot, env.len()));
        }
        if pat == NONE {
            let ty = if ty.is_none() && !world.tys.has_param(fn_self_ty) {
                fn_self_ty
            } else {
                ty
            };
            env.push(CtfeBinding {
                name: "self".to_string(),
                value,
                ty,
            });
        } else {
            ctfe_bind_pat(&src, pat, value, ty, &mut env)?;
        }
    }
    let previous = CTFE_SELF_TY.with(|cell| cell.replace(fn_self_ty));
    let result = ctfe_expr(world, items, file, module, body, &mut env, depth + 1, budget);
    CTFE_SELF_TY.with(|cell| cell.set(previous));
    for (slot, index) in references {
        std::mem::swap(slot, &mut env.get_mut(index)?.value);
    }
    match result? {
        CtfeCtrl::Val(v) | CtfeCtrl::Ret(v) => Some(v),
        _ => None,
    }
}

fn ctfe_bind_pat(src: &Src, pat: u32, val: ConstVal, ty: Ty, env: &mut Vec<CtfeBinding>) -> Option<()> {
    match src.kind(pat) {
        N::PatWild => Some(()),
        N::PatIdent => {
            let tok = src.first_ident(pat)?;
            let name = src.ident(tok).to_string();
            if name != "_" {
                env.push(CtfeBinding { name, value: val, ty });
            }
            Some(())
        }
        N::PatTuple => {
            let ConstVal::Tuple(items) = val else {
                return None;
            };
            let subs = src.children(pat);
            if subs.len() != items.len() {
                return None;
            }
            for (sub, item) in subs.into_iter().zip(items) {
                ctfe_bind_pat(src, sub, item, Ty::NONE, env)?;
            }
            Some(())
        }
        _ => None,
    }
}

fn ctfe_lookup<'a>(env: &'a [CtfeBinding], name: &str) -> Option<&'a CtfeBinding> {
    env.iter().rev().find(|binding| binding.name == name)
}

fn ctfe_local_sequence<'a>(src: &Src, node: u32, env: &'a [CtfeBinding]) -> Option<(&'a ConstVal, Ty)> {
    if src.kind(node) != N::ExprPath || src.hi(node) != src.lo(node) + 1 {
        return None;
    }
    let binding = ctfe_lookup(env, src.ident(src.lo(node)))?;
    let mut value = &binding.value;
    while let ConstVal::Ref(inner) = value {
        value = inner;
    }
    match value {
        ConstVal::Array(_) | ConstVal::Repeat(..) | ConstVal::Bytes(_) | ConstVal::Str(_) => Some((value, binding.ty)),
        _ => None,
    }
}

fn ctfe_sequence_len(value: &ConstVal) -> Option<usize> {
    match value {
        ConstVal::Array(items) => Some(items.len()),
        ConstVal::Repeat(_, count) => Some(*count),
        ConstVal::Bytes(bytes) => Some(bytes.len()),
        ConstVal::Str(text) => Some(text.len()),
        _ => None,
    }
}

fn ctfe_sequence_at(value: &ConstVal, index: usize) -> Option<ConstVal> {
    match value {
        ConstVal::Array(items) => items.get(index).cloned(),
        ConstVal::Repeat(elem, count) if index < *count => Some((**elem).clone()),
        ConstVal::Bytes(bytes) => Some(ConstVal::Int(u128::from(*bytes.get(index)?))),
        _ => None,
    }
}

fn ctfe_lookup_mut<'a>(env: &'a mut [CtfeBinding], name: &str) -> Option<&'a mut ConstVal> {
    env.iter_mut()
        .rev()
        .find(|binding| binding.name == name)
        .map(|binding| &mut binding.value)
}

enum CtfeProjection<'a> {
    Deref,
    Field(&'a str),
    Index(usize),
}

#[allow(clippy::too_many_arguments)]
fn ctfe_place<'a>(
    world: &mut World,
    items: &'a Items,
    file: u32,
    module: u32,
    node: u32,
    env: &mut Vec<CtfeBinding>,
    depth: u32,
    budget: &mut u32,
) -> Option<(&'a str, Vec<CtfeProjection<'a>>)> {
    if depth > CTFE_DEPTH_MAX {
        return None;
    }
    *budget = budget.checked_sub(1)?;
    let src = items.files[file as usize].src();
    let kids = src.children(node);
    let base = *kids.first()?;
    match src.kind(node) {
        N::ExprPath => {
            let segs = segments(&src, base);
            let [seg] = &segs[..] else { return None };
            Some((seg_name(&src, *seg), Vec::new()))
        }
        N::ExprParen => ctfe_place(world, items, file, module, base, env, depth + 1, budget),
        N::ExprUnary if src.tok(src.lo(node)) == T::Star => {
            let (root, mut projections) = ctfe_place(world, items, file, module, base, env, depth + 1, budget)?;
            projections.push(CtfeProjection::Deref);
            Some((root, projections))
        }
        N::ExprField | N::ExprIndex => {
            let (root, mut projections) = ctfe_place(world, items, file, module, base, env, depth + 1, budget)?;
            let projection = if src.kind(node) == N::ExprField {
                let dot = src.hi(base);
                if src.tok(dot) != T::Dot || dot + 1 >= src.hi(node) {
                    return None;
                }
                CtfeProjection::Field(src.ident(dot + 1))
            } else {
                let index = ctfe_val(ctfe_expr(world, items, file, module, *kids.get(1)?, env, depth + 1, budget)?)?;
                CtfeProjection::Index(usize::try_from(ctfe_as_int(world, &index)?).ok()?)
            };
            projections.push(projection);
            Some((root, projections))
        }
        _ => None,
    }
}

fn ctfe_project_mut<'a>(
    world: &World,
    mut slot: &'a mut ConstVal,
    projections: &[CtfeProjection<'_>],
    budget: &mut u32,
) -> Option<&'a mut ConstVal> {
    for projection in projections {
        slot = match projection {
            CtfeProjection::Deref => {
                let ConstVal::Ref(inner) = slot else { return None };
                inner
            }
            CtfeProjection::Field(name) => ctfe_field_slot(world, slot, name)?,
            CtfeProjection::Index(index) => ctfe_array_slot(slot, *index, budget)?,
        };
    }
    Some(slot)
}

fn ctfe_pointed_field(base: ConstVal, index: u32) -> Option<ConstVal> {
    let ConstVal::Struct(_, fields) = base else { return None };
    fields.into_iter().nth(index as usize)
}

fn ctfe_field_index(world: &World, def: u32, name: &str) -> Option<usize> {
    if let Ok(index) = name.parse::<usize>() {
        return Some(index);
    }
    let sym = world.syms.get(name)?;
    world.def_fields[def as usize].iter().position(|field| field.name == sym)
}

fn ctfe_static_field(world: &World, items: &Items, mut value: &ConstVal, name: &str) -> Option<(u32, usize)> {
    while let ConstVal::Ref(inner) = value {
        value = inner;
    }
    let ConstVal::StaticRef(def) = value else { return None };
    let src = items.files[*items.def_file.get(def)? as usize].src();
    let node = world.def_node[*def as usize];
    if node == NONE
        || (src.after_attrs(node)..src.hi(node))
            .take_while(|&t| src.tok(t) != T::Colon)
            .any(|t| src.tok(t) == T::KwMut)
    {
        return None;
    }
    let ConstVal::Struct(adt, _) = world.const_values.get(def)? else {
        return None;
    };
    let sym = world.syms.get(name)?;
    let index = world.def_fields[*adt as usize].iter().position(|field| field.name == sym)?;
    Some((*def, index))
}

fn ctfe_field_slot<'a>(world: &World, value: &'a mut ConstVal, name: &str) -> Option<&'a mut ConstVal> {
    match value {
        ConstVal::Ref(inner) => ctfe_field_slot(world, inner, name),
        ConstVal::Struct(def, values) => values.get_mut(ctfe_field_index(world, *def, name)?),
        ConstVal::Tuple(values) => values.get_mut(name.parse::<usize>().ok()?),
        _ => None,
    }
}

fn ctfe_array_slot<'a>(value: &'a mut ConstVal, index: usize, budget: &mut u32) -> Option<&'a mut ConstVal> {
    if let ConstVal::Ref(inner) = value {
        return ctfe_array_slot(inner, index, budget);
    }
    if let ConstVal::Repeat(elem, count) = value {
        if index >= *count {
            return None;
        }
        if *count > CTFE_AGGREGATE_REPEAT_MAX
            && !matches!(
                elem.as_ref(),
                ConstVal::Int(_) | ConstVal::Float(_) | ConstVal::Bool(_) | ConstVal::Char(_)
            )
        {
            return None;
        }
        *budget = budget.checked_sub(u32::try_from(*count).ok()?)?;
        *value = ConstVal::Array(vec![(**elem).clone(); *count]);
    }
    let ConstVal::Array(values) = value else { return None };
    values.get_mut(index)
}

fn is_str_from_utf8(world: &mut World, items: &Items, module: u32, src: &Src, segs: &[u32]) -> bool {
    let [root, owner, method] = segs else { return false };
    if !matches!(seg_name(src, *root), "core" | "std") || seg_name(src, *owner) != "str" || seg_name(src, *method) != "from_utf8" {
        return false;
    }
    let sym = world.syms.intern(seg_name(src, *root));
    lookup_in(world, items, module, sym, true, 0).is_none_or(|def| world.ext.def_src.contains_key(&def))
}

fn integer_from_bytes(kind: K, method: &str, value: ConstVal) -> Option<ConstVal> {
    let mut bytes = match value {
        ConstVal::Bytes(bytes) => bytes,
        ConstVal::Array(elems) => elems
            .into_iter()
            .map(|elem| match elem {
                ConstVal::Int(v) => u8::try_from(v).ok(),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?,
        ConstVal::Repeat(elem, n) if n == kind.int_bytes() as usize => {
            let ConstVal::Int(byte) = *elem else { return None };
            vec![u8::try_from(byte).ok()?; n]
        }
        _ => return None,
    };
    if bytes.len() != kind.int_bytes() as usize {
        return None;
    }
    if method == "from_le_bytes" || (method == "from_ne_bytes" && cfg!(target_endian = "little")) {
        bytes.reverse();
    }
    Some(ConstVal::Int(bytes.into_iter().fold(0u128, |v, b| (v << 8) | u128::from(b))))
}

fn ctfe_from_utf8(world: &mut World, mut input: ConstVal, budget: &mut u32) -> Option<ConstVal> {
    while let ConstVal::Ref(inner) = input {
        input = *inner;
    }
    let byte = |value: &ConstVal| match value {
        ConstVal::Int(n) => u8::try_from(*n).ok(),
        _ => None,
    };
    let bytes = match input {
        ConstVal::Bytes(bytes) => bytes,
        ConstVal::Array(elements) if elements.len() <= *budget as usize => elements.iter().map(byte).collect::<Option<Vec<_>>>()?,
        ConstVal::Repeat(value, count) if count <= *budget as usize => vec![byte(&value)?; count],
        _ => return None,
    };
    *budget = budget.checked_sub(u32::try_from(bytes.len()).ok()?)?;
    match String::from_utf8(bytes) {
        Ok(text) => Some(ConstVal::Struct(world.prelude_def("Ok", false)?, vec![ConstVal::Str(text)])),
        Err(error) => {
            let err = error.utf8_error();
            let def = world
                .path_def("core::str::Utf8Error")
                .or_else(|| world.path_def("core::str::error::Utf8Error"))?;
            world.load_adt(def);
            let len = match err.error_len() {
                Some(n) => ConstVal::Struct(world.prelude_def("Some", false)?, vec![ConstVal::Int(n as u128)]),
                None => ConstVal::Struct(world.prelude_def("None", false)?, Vec::new()),
            };
            let mut fields = Vec::new();
            for field in &world.def_fields[def as usize] {
                fields.push(match world.syms.str(field.name) {
                    "valid_up_to" => ConstVal::Int(err.valid_up_to() as u128),
                    "error_len" => len.clone(),
                    _ => return None,
                });
            }
            if fields.len() != 2 {
                return None;
            }
            Some(ConstVal::Struct(
                world.prelude_def("Err", false)?,
                vec![ConstVal::Struct(def, fields)],
            ))
        }
    }
}

fn const_nonzero_new(world: &mut World, value: u128) -> Option<ConstVal> {
    Some(if value == 0 {
        ConstVal::Struct(world.prelude_def("None", false)?, Vec::new())
    } else {
        ConstVal::Struct(world.prelude_def("Some", false)?, vec![ConstVal::Int(value)])
    })
}

fn unwrap_const_option(world: &mut World, value: ConstVal) -> Option<ConstVal> {
    let ConstVal::Struct(variant, mut fields) = value else {
        return None;
    };
    if variant != world.prelude_def("Some", false)? || fields.len() != 1 {
        return None;
    }
    fields.pop()
}

fn ctfe_option_is_some(world: &mut World, value: &ConstVal) -> Option<bool> {
    let ConstVal::Struct(def, _) = value else { return None };
    if *def == world.prelude_def("Some", false)? {
        Some(true)
    } else if *def == world.prelude_def("None", false)? {
        Some(false)
    } else {
        None
    }
}

fn ctfe_as_int(world: &World, val: &ConstVal) -> Option<u128> {
    match val {
        ConstVal::Int(v) => Some(*v),
        ConstVal::Bool(b) => Some(u128::from(*b)),
        ConstVal::Char(c) => Some(u128::from(*c)),
        ConstVal::Struct(def, fields) if fields.is_empty() && world.kind(*def) == DefKind::Variant => Some(world.def_discr[*def as usize]),
        _ => None,
    }
}

fn ctfe_checked_mul(world: &mut World, int_kind: Option<K>, a: u128, b: u128) -> Option<CtfeCtrl> {
    let some_def = world.prelude_def("Some", false)?;
    let none_def = world.prelude_def("None", false)?;
    let product = match int_kind {
        Some(kind) if kind.is_signed() => {
            let limit = i128::MAX >> (128 - kind.int_bytes() * 8);
            (a as i128)
                .checked_mul(b as i128)
                .filter(|&v| (-limit - 1..=limit).contains(&v))
                .map(|v| v as u128)
        }
        Some(kind) => a.checked_mul(b).filter(|&v| v <= (u128::MAX >> (128 - kind.int_bytes() * 8))),
        None => a.checked_mul(b),
    };
    match product {
        Some(v) => Some(CtfeCtrl::Val(ConstVal::Struct(some_def, vec![ConstVal::Int(v)]))),
        None => Some(CtfeCtrl::Val(ConstVal::Struct(none_def, Vec::new()))),
    }
}

fn ctfe_val(ctrl: CtfeCtrl) -> Option<ConstVal> {
    match ctrl {
        CtfeCtrl::Val(v) => Some(v),
        _ => None,
    }
}

fn ctfe_eval_binop(world: &World, op: &str, l: ConstVal, r: ConstVal) -> Option<ConstVal> {
    match op {
        "&&" => match (l, r) {
            (ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a && b)),
            _ => None,
        },
        "||" => match (l, r) {
            (ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a || b)),
            _ => None,
        },
        "==" | "!=" => {
            let eq = match (&l, &r) {
                (ConstVal::Bool(a), ConstVal::Bool(b)) => a == b,
                (ConstVal::Str(a), ConstVal::Str(b)) => a == b,
                _ => ctfe_as_int(world, &l)? == ctfe_as_int(world, &r)?,
            };
            Some(ConstVal::Bool(if op == "==" { eq } else { !eq }))
        }
        "<" | "<=" | ">" | ">=" => {
            let a = ctfe_as_int(world, &l)?;
            let b = ctfe_as_int(world, &r)?;
            let signed = (a >> 127) != 0 || (b >> 127) != 0;
            let res = if signed {
                let sa = a as i128;
                let sb = b as i128;
                match op {
                    "<" => sa < sb,
                    "<=" => sa <= sb,
                    ">" => sa > sb,
                    _ => sa >= sb,
                }
            } else {
                match op {
                    "<" => a < b,
                    "<=" => a <= b,
                    ">" => a > b,
                    _ => a >= b,
                }
            };
            Some(ConstVal::Bool(res))
        }
        _ => {
            let a = ctfe_as_int(world, &l)?;
            let b = ctfe_as_int(world, &r)?;
            let out = match op {
                "+" => a.wrapping_add(b),
                "-" => a.wrapping_sub(b),
                "*" => a.wrapping_mul(b),
                "/" => a.checked_div(b)?,
                "%" => a.checked_rem(b)?,
                "<<" => a.wrapping_shl(b as u32),
                ">>" => {
                    if (a >> 127) != 0 {
                        ((a as i128).wrapping_shr(b as u32)) as u128
                    } else {
                        a.wrapping_shr(b as u32)
                    }
                }
                "&" => a & b,
                "|" => a | b,
                "^" => a ^ b,
                _ => return None,
            };
            Some(ConstVal::Int(out))
        }
    }
}

fn ctfe_mut_parameter(world: &World, items: &Items, def: u32, index: usize) -> bool {
    let sig = world.def_ty[def as usize];
    if !sig.is_none() && world.tys.kind(sig) == K::FnPtr {
        return world.tys.args_of(sig).get(index).is_some_and(|&ty| world.tys.kind(ty) == K::RefMut);
    }
    let Some(&file) = items.def_file.get(&def) else { return false };
    let src = items.files[file as usize].src();
    let node = world.def_node[def as usize];
    node != NONE
        && src
            .children(node)
            .into_iter()
            .filter(|&child| matches!(src.kind(child), N::Param | N::SelfParam))
            .nth(index)
            .and_then(|param| src.children(param).get(1).copied())
            .is_some_and(|ty| {
                src.kind(ty) == N::TyRef
                    && src
                        .children(ty)
                        .last()
                        .is_some_and(|&inner| (src.lo(ty)..src.lo(inner)).any(|tok| src.tok(tok) == T::KwMut))
            })
}

fn ctfe_param_ty(world: &mut World, def: u32, index: usize, src: &Src, ty_node: Option<u32>) -> Ty {
    let sig = world.def_ty[def as usize];
    if !sig.is_none()
        && world.tys.kind(sig) == K::FnPtr
        && let Some(&raw) = world.tys.args_of(sig).get(index)
        && let ty = world.normalize_deep(raw)
        && (world.tys.kind(ty).is_numeric()
            || (world.tys.kind(ty) == K::Ref && matches!(world.tys.kind(world.tys.inner(ty)), K::Array | K::Slice)))
    {
        return ty;
    }
    ty_node.map(|node| ctfe_numeric_ty(src, node)).unwrap_or(Ty::NONE)
}

fn ctfe_numeric_ty(src: &Src, ty_node: u32) -> Ty {
    if src.kind(ty_node) == N::TyPath
        && let Some(&p) = src.children(ty_node).first()
    {
        let segs = segments(src, p);
        if segs.len() == 1
            && let Some(k) = K::from_prim_name(seg_name(src, segs[0]))
            && (k.is_int() || k.is_float())
        {
            return Tys::prim(k);
        }
    }
    Ty::NONE
}

fn ctfe_vals_eq(world: &World, a: &ConstVal, b: &ConstVal) -> Option<bool> {
    match (a, b) {
        (ConstVal::Bool(x), ConstVal::Bool(y)) => Some(x == y),
        (ConstVal::Str(x), ConstVal::Str(y)) => Some(x == y),
        (ConstVal::StaticRef(x), ConstVal::StaticRef(y)) => Some(x == y),
        (ConstVal::Struct(da, fa), ConstVal::Struct(db, fb)) => {
            if da != db || fa.len() != fb.len() {
                return Some(false);
            }
            for (x, y) in fa.iter().zip(fb.iter()) {
                if !ctfe_vals_eq(world, x, y)? {
                    return Some(false);
                }
            }
            Some(true)
        }
        (ConstVal::Tuple(fa), ConstVal::Tuple(fb)) => {
            if fa.len() != fb.len() {
                return Some(false);
            }
            for (x, y) in fa.iter().zip(fb.iter()) {
                if !ctfe_vals_eq(world, x, y)? {
                    return Some(false);
                }
            }
            Some(true)
        }
        _ => Some(ctfe_as_int(world, a)? == ctfe_as_int(world, b)?),
    }
}

#[allow(clippy::too_many_arguments)]
fn ctfe_pat_match_bind(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    pat: u32,
    scrut: &ConstVal,
    env: &mut Vec<CtfeBinding>,
    depth: u32,
) -> Option<bool> {
    let src = items.files[file as usize].src();
    let scrut = if !matches!(
        src.kind(pat),
        N::PatWild | N::PatRest | N::PatParen | N::PatRef | N::PatIdent | N::PatOr
    ) {
        let mut s = scrut;
        while let ConstVal::Ref(v) = s {
            s = v.as_ref();
        }
        s
    } else {
        scrut
    };
    match src.kind(pat) {
        N::PatWild | N::PatRest => Some(true),
        N::PatParen => {
            let inner = *src.children(pat).first()?;
            ctfe_pat_match_bind(world, items, file, module, inner, scrut, env, depth)
        }
        N::PatRef => {
            let inner = *src.children(pat).first()?;
            let target = match scrut {
                ConstVal::Ref(v) => v.as_ref(),
                other => other,
            };
            ctfe_pat_match_bind(world, items, file, module, inner, target, env, depth)
        }
        N::PatIdent => {
            let tok = src.first_ident(pat)?;
            let name = src.ident(tok);
            let has_kw = (src.lo(pat)..tok).any(|t| matches!(src.tok(t), T::KwRef | T::KwMut));
            let sub = src.children(pat).first().copied();
            if !has_kw && sub.is_none() {
                let sym = world.syms.intern(name);
                if let Some(def) = lookup_in(world, items, module, sym, false, 0).or_else(|| world.prelude_def(name, false)) {
                    if let Some(val) = world.const_values.get(&def).cloned() {
                        return ctfe_vals_eq(world, scrut, &val);
                    }
                    if matches!(world.kind(def), DefKind::Variant | DefKind::Struct) && world.def_fields[def as usize].is_empty() {
                        let v = ConstVal::Struct(def, Vec::new());
                        return ctfe_vals_eq(world, scrut, &v);
                    }
                }
            }
            let saved = env.len();
            if let Some(sub_pat) = sub
                && !ctfe_pat_match_bind(world, items, file, module, sub_pat, scrut, env, depth)?
            {
                env.truncate(saved);
                return Some(false);
            }
            if name != "_" {
                env.push(CtfeBinding {
                    name: name.to_string(),
                    value: scrut.clone(),
                    ty: Ty::NONE,
                });
            }
            Some(true)
        }
        N::PatOr => {
            for sub in src.children(pat) {
                let saved = env.len();
                if ctfe_pat_match_bind(world, items, file, module, sub, scrut, env, depth)? {
                    return Some(true);
                }
                env.truncate(saved);
            }
            Some(false)
        }
        N::PatLit => {
            let lit = src.children(pat).first().copied()?;
            let v = eval_const_with_self(world, items, file, module, Ty::NONE, lit, depth + 1)?;
            ctfe_vals_eq(world, scrut, &v)
        }
        N::PatRange => {
            let kids = src.children(pat);
            if kids.len() != 2 {
                return None;
            }
            let lo = eval_const_with_self(world, items, file, module, Ty::NONE, kids[0], depth + 1)?;
            let hi = eval_const_with_self(world, items, file, module, Ty::NONE, kids[1], depth + 1)?;
            let s = ctfe_as_int(world, scrut)?;
            let l = ctfe_as_int(world, &lo)?;
            let h = ctfe_as_int(world, &hi)?;
            let inclusive = (src.hi(kids[0])..src.lo(kids[1])).any(|t| matches!(src.text(t), "..=" | "..." | "="));
            Some(s >= l && if inclusive { s <= h } else { s < h })
        }
        N::PatPath => {
            let path = src.children(pat).first().copied()?;
            let lexical_self = CTFE_SELF_TY.with(|cell| cell.get());
            let pat_self = match scrut {
                _ if !lexical_self.is_none() => lexical_self,
                ConstVal::Struct(d, _) => {
                    let adt = if world.kind(*d) == DefKind::Variant {
                        world.def_parent[*d as usize]
                    } else {
                        *d
                    };
                    if adt != NONE { world.tys.adt(adt, &[]) } else { Ty::NONE }
                }
                _ => Ty::NONE,
            };
            let def = resolve_const_path_def(world, items, module, pat_self, &src, path, false)?;
            let v = if let Some(val) = world.const_values.get(&def) {
                val.clone()
            } else if matches!(world.kind(def), DefKind::Variant | DefKind::Struct) {
                ConstVal::Struct(def, Vec::new())
            } else {
                return None;
            };
            ctfe_vals_eq(world, scrut, &v)
        }
        N::PatTuple => {
            let ConstVal::Tuple(vals) = scrut else {
                return Some(false);
            };
            let elems = src.children(pat);
            let rest = elems.iter().position(|e| src.kind(*e) == N::PatRest);
            let saved = env.len();
            if let Some(rpos) = rest {
                let prefix = rpos;
                let suffix = elems.len() - rpos - 1;
                if vals.len() < prefix + suffix {
                    return Some(false);
                }
                for i in 0..prefix {
                    if !ctfe_pat_match_bind(world, items, file, module, elems[i], &vals[i], env, depth)? {
                        env.truncate(saved);
                        return Some(false);
                    }
                }
                for j in 0..suffix {
                    if !ctfe_pat_match_bind(
                        world,
                        items,
                        file,
                        module,
                        elems[rpos + 1 + j],
                        &vals[vals.len() - suffix + j],
                        env,
                        depth,
                    )? {
                        env.truncate(saved);
                        return Some(false);
                    }
                }
                Some(true)
            } else {
                if elems.len() != vals.len() {
                    return Some(false);
                }
                for (&ep, v) in elems.iter().zip(vals.iter()) {
                    if !ctfe_pat_match_bind(world, items, file, module, ep, v, env, depth)? {
                        env.truncate(saved);
                        return Some(false);
                    }
                }
                Some(true)
            }
        }
        N::PatTupleStruct => {
            let ConstVal::Struct(sdef, vals) = scrut else {
                return Some(false);
            };
            let kids = src.children(pat);
            let path = *kids.first()?;
            let pat_self = {
                let adt = if world.kind(*sdef) == DefKind::Variant {
                    world.def_parent[*sdef as usize]
                } else {
                    *sdef
                };
                if adt != NONE { world.tys.adt(adt, &[]) } else { Ty::NONE }
            };
            let def = resolve_const_path_def(world, items, module, pat_self, &src, path, false)?;
            if def != *sdef {
                return Some(false);
            }
            let elems = &kids[1..];
            let rest = elems.iter().position(|e| src.kind(*e) == N::PatRest);
            let saved = env.len();
            if let Some(rpos) = rest {
                let prefix = rpos;
                let suffix = elems.len() - rpos - 1;
                if vals.len() < prefix + suffix {
                    return Some(false);
                }
                for i in 0..prefix {
                    if !ctfe_pat_match_bind(world, items, file, module, elems[i], &vals[i], env, depth)? {
                        env.truncate(saved);
                        return Some(false);
                    }
                }
                for j in 0..suffix {
                    if !ctfe_pat_match_bind(
                        world,
                        items,
                        file,
                        module,
                        elems[rpos + 1 + j],
                        &vals[vals.len() - suffix + j],
                        env,
                        depth,
                    )? {
                        env.truncate(saved);
                        return Some(false);
                    }
                }
                Some(true)
            } else {
                if elems.len() != vals.len() {
                    return Some(false);
                }
                for (&ep, v) in elems.iter().zip(vals.iter()) {
                    if !ctfe_pat_match_bind(world, items, file, module, ep, v, env, depth)? {
                        env.truncate(saved);
                        return Some(false);
                    }
                }
                Some(true)
            }
        }
        N::PatStruct => {
            let ConstVal::Struct(sdef, vals) = scrut else {
                return Some(false);
            };
            let kids = src.children(pat);
            let path = *kids.first()?;
            let pat_self = {
                let adt = if world.kind(*sdef) == DefKind::Variant {
                    world.def_parent[*sdef as usize]
                } else {
                    *sdef
                };
                if adt != NONE { world.tys.adt(adt, &[]) } else { Ty::NONE }
            };
            let def = resolve_const_path_def(world, items, module, pat_self, &src, path, true)
                .or_else(|| resolve_const_path_def(world, items, module, pat_self, &src, path, false))?;
            if def != *sdef {
                return Some(false);
            }
            let fields = world.def_fields[def as usize].clone();
            let saved = env.len();
            for &fp in &kids[1..] {
                match src.kind(fp) {
                    N::FieldsRest => {}
                    N::FieldPat => {
                        let tok = src.lo(fp);
                        let name_tok = if matches!(src.tok(tok), T::Ident | T::RawIdent | T::Int) && src.tok(tok + 1) == T::Colon {
                            tok
                        } else {
                            src.first_ident(fp).unwrap_or(tok)
                        };
                        let fsym = world.syms.intern(src.ident(name_tok));
                        let Some(fidx) = fields.iter().position(|f| f.name == fsym) else {
                            env.truncate(saved);
                            return Some(false);
                        };
                        let inner = *src.children(fp).first()?;
                        if !ctfe_pat_match_bind(world, items, file, module, inner, &vals[fidx], env, depth)? {
                            env.truncate(saved);
                            return Some(false);
                        }
                    }
                    _ => {
                        env.truncate(saved);
                        return None;
                    }
                }
            }
            Some(true)
        }
        N::PatSlice => {
            let target = match scrut {
                ConstVal::Ref(v) => v.as_ref(),
                other => other,
            };
            let (is_bytes, len) = match target {
                ConstVal::Bytes(b) => (true, b.len()),
                ConstVal::Array(a) => (false, a.len()),
                _ => return Some(false),
            };
            let elems = src.children(pat);
            let rest = elems.iter().position(|elem| {
                let k = src.kind(*elem);
                k == N::PatRest || (k == N::PatIdent && src.children(*elem).first().is_some_and(|c| src.kind(*c) == N::PatRest))
            });
            let get_elem = |i: usize| -> ConstVal {
                match target {
                    ConstVal::Bytes(b) => ConstVal::Int(u128::from(b[i])),
                    ConstVal::Array(a) => a[i].clone(),
                    _ => unreachable!(),
                }
            };
            let saved = env.len();
            if let Some(rpos) = rest {
                let prefix = rpos;
                let suffix = elems.len() - rpos - 1;
                if len < prefix + suffix {
                    return Some(false);
                }
                for i in 0..prefix {
                    let ev = get_elem(i);
                    if !ctfe_pat_match_bind(world, items, file, module, elems[i], &ev, env, depth)? {
                        env.truncate(saved);
                        return Some(false);
                    }
                }
                for j in 0..suffix {
                    let ev = get_elem(len - suffix + j);
                    if !ctfe_pat_match_bind(world, items, file, module, elems[rpos + 1 + j], &ev, env, depth)? {
                        env.truncate(saved);
                        return Some(false);
                    }
                }
                let rest_pat = elems[rpos];
                if src.kind(rest_pat) == N::PatIdent
                    && let Some(tok) = src.first_ident(rest_pat)
                {
                    let rname = src.ident(tok);
                    if rname != "_" {
                        let sub_val = if is_bytes {
                            let ConstVal::Bytes(b) = target else { unreachable!() };
                            ConstVal::Bytes(b[prefix..len - suffix].to_vec())
                        } else {
                            let ConstVal::Array(a) = target else { unreachable!() };
                            ConstVal::Array(a[prefix..len - suffix].to_vec())
                        };
                        env.push(CtfeBinding {
                            name: rname.to_string(),
                            value: sub_val,
                            ty: Ty::NONE,
                        });
                    }
                }
                Some(true)
            } else {
                if elems.len() != len {
                    return Some(false);
                }
                for (i, &ep) in elems.iter().enumerate() {
                    let ev = get_elem(i);
                    if !ctfe_pat_match_bind(world, items, file, module, ep, &ev, env, depth)? {
                        env.truncate(saved);
                        return Some(false);
                    }
                }
                Some(true)
            }
        }
        _ => None,
    }
}

thread_local! {
    static CTFE_INSTANCE: std::cell::Cell<(u32, Ty)> = const { std::cell::Cell::new((NONE, Ty::NONE)) };
    static CTFE_SELF_TY: std::cell::Cell<Ty> = const { std::cell::Cell::new(Ty::NONE) };
    static CTFE_EXPECTED_TY: std::cell::Cell<Ty> = const { std::cell::Cell::new(Ty::NONE) };
}

fn ctfe_type_arg(world: &mut World, items: &Items, file: u32, module: u32, node: u32) -> Option<Ty> {
    let (def, args) = CTFE_INSTANCE.with(|cell| cell.get());
    let owner = if def != NONE
        && items.def_file.get(&def) == Some(&file)
        && let body = world.def_node[def as usize]
        && body != NONE
        && (items.files[file as usize].src().ast.first_descendant(body)..=body).contains(&node)
    {
        if world.kind(def) == DefKind::AssocConst {
            world.def_parent[def as usize]
        } else {
            def
        }
    } else {
        NONE
    };
    let cx = TyCx {
        items,
        module,
        self_ty: CTFE_SELF_TY.with(|cell| cell.get()),
        params: items.params.get(&owner).cloned().unwrap_or_default(),
        file,
        body_scope: &[],
        owner,
    };
    let raw = cx.lower_ty(world, node).ok()?;
    let ty = if owner == NONE {
        raw
    } else {
        let subst = world.tys.args_small(args);
        world.subst_ty(raw, &subst)
    };
    let ty = world.normalize_deep(ty);
    (!world.tys.has_infer_or_error(ty) && !world.tys.has_param(ty)).then_some(ty)
}

fn const_val_to_const_ty(world: &mut World, val: &ConstVal) -> Option<Ty> {
    match val {
        ConstVal::Int(v) => Some(world.tys.const_int_u128(*v)),
        ConstVal::Bool(b) => Some(world.tys.const_int(u32::from(*b))),
        ConstVal::Char(c) => Some(world.tys.const_int(*c)),
        _ => None,
    }
}

fn trait_assoc_const_def(world: &World, trait_def: u32, assoc_sym: u32) -> Option<u32> {
    if let Some(&item) = world.trait_items.get(&(trait_def, assoc_sym))
        && world.kind(item) == DefKind::AssocConst
    {
        return Some(item);
    }
    None
}

fn resolve_assoc_const_on_ty(world: &World, owner: u32, ty: Ty, assoc_sym: u32) -> Option<u32> {
    let mut cursor = owner;
    while cursor != NONE {
        if let Some(bounds) = world.bounds.get(&cursor) {
            for &(bty, td, _) in bounds {
                if bty == ty
                    && let Some(item) = trait_assoc_const_def(world, td, assoc_sym)
                {
                    return Some(item);
                }
            }
        }
        let next = world.def_parent[cursor as usize];
        if next == cursor || matches!(world.kind(next), DefKind::Mod | DefKind::Crate) {
            break;
        }
        cursor = next;
    }
    None
}

fn const_expr_is_implicit_self(src: &Src, node: u32) -> bool {
    match src.kind(node) {
        N::ExprPath | N::TyPath => {
            if let Some(path) = src.children(node).first().copied() {
                let segs = segments(src, path);
                segs.len() == 1 && matches!(seg_name(src, segs[0]), "self" | "Self")
            } else {
                matches!(src.ident(src.lo(node)), "self" | "Self")
            }
        }
        N::ExprParen => src
            .children(node)
            .first()
            .copied()
            .is_some_and(|inner| const_expr_is_implicit_self(src, inner)),
        N::ExprStruct => {
            let Some(path) = src.children(node).first().copied() else {
                return false;
            };
            let segs = segments(src, path);
            segs.len() == 1 && matches!(seg_name(src, segs[0]), "self" | "Self")
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn ctfe_expr(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    node: u32,
    env: &mut Vec<CtfeBinding>,
    depth: u32,
    budget: &mut u32,
) -> Option<CtfeCtrl> {
    let mut output = Ty::NONE;
    ctfe_expr_with_output(world, items, file, module, node, env, depth, budget, &mut output)
}

#[allow(clippy::too_many_arguments)]
fn ctfe_expr_with_output(
    world: &mut World,
    items: &Items,
    file: u32,
    module: u32,
    node: u32,
    env: &mut Vec<CtfeBinding>,
    depth: u32,
    budget: &mut u32,
    output: &mut Ty,
) -> Option<CtfeCtrl> {
    if depth > CTFE_DEPTH_MAX || *budget == 0 {
        return None;
    }
    *budget -= 1;
    let src = items.files[file as usize].src();
    match src.kind(node) {
        N::ExprParen => {
            let inner = src.children(node).first().copied()?;
            ctfe_expr_with_output(world, items, file, module, inner, env, depth + 1, budget, output)
        }
        N::ExprLit => {
            let v = eval_const_with_self(world, items, file, module, Ty::NONE, node, depth + 1)?;
            let text = src.text(src.lo(node));
            *output = match src.tok(src.lo(node)) {
                T::Int => crate::check::int_suffix(text).map(Tys::prim).unwrap_or(Ty::NONE),
                T::Float if text.ends_with("f32") => Tys::prim(K::F32),
                T::Float => Tys::F64,
                T::Byte => Tys::U8,
                _ => Ty::NONE,
            };
            Some(CtfeCtrl::Val(v))
        }
        N::ExprBlock | N::ExprConstBlock => {
            let child = *src.children(node).first()?;
            ctfe_expr(world, items, file, module, child, env, depth + 1, budget)
        }
        N::Block => {
            let saved = env.len();
            let mut last = ConstVal::Tuple(Vec::new());
            let children = src.children(node);
            for &child in &children {
                if src.kind(child) == N::StmtItem
                    && let Some(&item) = src.children(child).first()
                {
                    if src.kind(item) == N::ItemFn
                        && let Some(&def) = items.const_fn_items.get(&(file, item))
                    {
                        let name = world.name(def).to_string();
                        env.push(CtfeBinding {
                            name,
                            value: ConstVal::Struct(def, Vec::new()),
                            ty: world.def_ty[def as usize],
                        });
                    } else if src.kind(item) == N::ItemStatic
                        && let Some(&def) = items.body_item_defs.get(&(file, item))
                    {
                        let name = world.name(def).to_string();
                        env.push(CtfeBinding {
                            name,
                            value: ConstVal::StaticRef(def),
                            ty: world.def_ty[def as usize],
                        });
                    }
                }
            }
            for child in children {
                match src.kind(child) {
                    N::StmtLet => {
                        let kids = src.children(child);
                        let pat = *kids.first()?;
                        let explicit_ty = kids
                            .iter()
                            .copied()
                            .find(|c| src.kind(*c).category() == nanorust_syntax::Category::Ty)
                            .and_then(|tn| {
                                let ty = ctfe_numeric_ty(&src, tn);
                                if !ty.is_none() {
                                    return Some(ty);
                                }
                                ctfe_type_arg(world, items, file, module, tn).filter(|&ty| world.tys.kind(ty).is_int())
                            });
                        let mut inferred_ty = Ty::NONE;
                        let init = kids
                            .iter()
                            .copied()
                            .find(|c| src.kind(*c).category() == nanorust_syntax::Category::Expr);
                        let else_block = kids
                            .iter()
                            .copied()
                            .find(|&c| src.kind(c) == N::LetElse)
                            .and_then(|le| src.children(le).into_iter().find(|&inner| src.kind(inner) == N::Block));
                        let val = if let Some(init) = init {
                            match ctfe_expr_with_output(world, items, file, module, init, env, depth + 1, budget, &mut inferred_ty)? {
                                CtfeCtrl::Val(v) => v,
                                other => {
                                    env.truncate(saved);
                                    return Some(other);
                                }
                            }
                        } else {
                            ConstVal::Uninit
                        };
                        if let Some(else_block) = else_block {
                            if !ctfe_pat_match_bind(world, items, file, module, pat, &val, env, depth + 1)? {
                                match ctfe_expr(world, items, file, module, else_block, env, depth + 1, budget)? {
                                    CtfeCtrl::Val(_) => return None,
                                    other => {
                                        env.truncate(saved);
                                        return Some(other);
                                    }
                                }
                            }
                        } else {
                            ctfe_bind_pat(&src, pat, val, explicit_ty.unwrap_or(inferred_ty), env)?;
                        }
                        last = ConstVal::Tuple(Vec::new());
                    }
                    N::StmtExpr | N::StmtSemi => {
                        let inner = src
                            .children(child)
                            .into_iter()
                            .find(|&item| src.kind(item).category() == nanorust_syntax::Category::Expr)?;
                        let has_semi = src.kind(child) == N::StmtSemi || src.tok(src.hi(child) - 1) == T::Semi;
                        match ctfe_expr(world, items, file, module, inner, env, depth + 1, budget)? {
                            CtfeCtrl::Val(v) => last = if has_semi { ConstVal::Tuple(Vec::new()) } else { v },
                            other => {
                                env.truncate(saved);
                                return Some(other);
                            }
                        }
                    }
                    N::StmtEmpty => {}
                    N::StmtItem => {
                        if let Some(&item) = src.children(child).first()
                            && src.kind(item) == N::ItemConst
                        {
                            let ikids = src.children(item);
                            let mut ty_n = NONE;
                            let mut expr_n = NONE;
                            for c in ikids {
                                if ty_n == NONE && src.kind(c).category() == nanorust_syntax::Category::Ty {
                                    ty_n = c;
                                } else if src.kind(c).category() == nanorust_syntax::Category::Expr {
                                    expr_n = c;
                                }
                            }
                            if ty_n != NONE
                                && expr_n != NONE
                                && let Some(name_tok) = (src.lo(item)..src.lo(ty_n))
                                    .find(|&t| src.tok(t).is_ident_like() && src.tok(t) != T::KwConst && src.tok(t) != T::KwPub)
                            {
                                let cname = src.ident(name_tok).to_string();
                                if let Some(CtfeCtrl::Val(v)) = ctfe_expr(world, items, file, module, expr_n, env, depth + 1, budget) {
                                    env.push(CtfeBinding {
                                        name: cname,
                                        value: v,
                                        ty: ctfe_numeric_ty(&src, ty_n),
                                    });
                                } else {
                                    env.truncate(saved);
                                    return None;
                                }
                            }
                        }
                    }
                    N::StmtMac => {
                        let name = src.text(src.lo(child));
                        if !matches!(
                            name,
                            "assert" | "debug_assert" | "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne"
                        ) {
                            return None;
                        }
                    }
                    k if k.category() == nanorust_syntax::Category::Expr => {
                        match ctfe_expr(world, items, file, module, child, env, depth + 1, budget)? {
                            CtfeCtrl::Val(v) => last = v,
                            other => {
                                env.truncate(saved);
                                return Some(other);
                            }
                        }
                    }
                    _ => return None,
                }
            }
            env.truncate(saved);
            Some(CtfeCtrl::Val(last))
        }
        N::ExprReturn | N::ExprBreak => {
            let mut ty = Ty::NONE;
            let val = if let Some(inner) = src.children(node).first().copied() {
                match ctfe_expr_with_output(world, items, file, module, inner, env, depth + 1, budget, &mut ty)? {
                    CtfeCtrl::Val(v) => v,
                    other => return Some(other),
                }
            } else {
                ConstVal::Tuple(Vec::new())
            };
            if src.kind(node) == N::ExprBreak {
                Some(CtfeCtrl::Break(val, ty))
            } else {
                Some(CtfeCtrl::Ret(val))
            }
        }
        N::ExprContinue if !src.has_children(node) => Some(CtfeCtrl::Continue),
        N::ExprWhile | N::ExprLoop => {
            let kids = src.children(node);
            let (cond, body) = match (src.kind(node), &kids[..]) {
                (N::ExprLoop, &[body]) => (None, body),
                (N::ExprWhile, &[cond, body]) => (Some(cond), body),
                _ => return None,
            };
            loop {
                let saved = env.len();
                if let Some(cond) = cond {
                    match ctfe_expr(world, items, file, module, cond, env, depth + 1, budget)? {
                        CtfeCtrl::Val(ConstVal::Bool(true)) => {}
                        CtfeCtrl::Val(ConstVal::Bool(false)) => {
                            env.truncate(saved);
                            return Some(CtfeCtrl::Val(ConstVal::Tuple(Vec::new())));
                        }
                        CtfeCtrl::Ret(v) => return Some(CtfeCtrl::Ret(v)),
                        _ => return None,
                    }
                }
                let result = ctfe_expr(world, items, file, module, body, env, depth + 1, budget)?;
                env.truncate(saved);
                match result {
                    CtfeCtrl::Val(_) | CtfeCtrl::Continue => {}
                    CtfeCtrl::Break(value, ty) => {
                        *output = ty;
                        return Some(CtfeCtrl::Val(value));
                    }
                    CtfeCtrl::Ret(v) => return Some(CtfeCtrl::Ret(v)),
                }
            }
        }
        N::ExprLet => {
            let lkids = src.children(node);
            if lkids.len() < 2 {
                return None;
            }
            let scrut = match ctfe_expr(world, items, file, module, lkids[1], env, depth + 1, budget)? {
                CtfeCtrl::Val(v) => v,
                CtfeCtrl::Ret(v) => return Some(CtfeCtrl::Ret(v)),
                _ => return None,
            };
            let matched = ctfe_pat_match_bind(world, items, file, module, lkids[0], &scrut, env, depth + 1)?;
            Some(CtfeCtrl::Val(ConstVal::Bool(matched)))
        }
        N::ExprIf => {
            let kids = src.children(node);
            if kids.len() < 2 {
                return None;
            }
            let saved = env.len();
            let cv = if src.kind(kids[0]) == N::ExprLet {
                let lkids = src.children(kids[0]);
                if lkids.len() < 2 {
                    return None;
                }
                let scrut = match ctfe_expr(world, items, file, module, lkids[1], env, depth + 1, budget)? {
                    CtfeCtrl::Val(v) => v,
                    CtfeCtrl::Ret(v) => return Some(CtfeCtrl::Ret(v)),
                    _ => return None,
                };
                ctfe_pat_match_bind(world, items, file, module, lkids[0], &scrut, env, depth + 1)?
            } else {
                match ctfe_expr(world, items, file, module, kids[0], env, depth + 1, budget)? {
                    CtfeCtrl::Val(ConstVal::Bool(b)) => b,
                    CtfeCtrl::Ret(v) => return Some(CtfeCtrl::Ret(v)),
                    _ => return None,
                }
            };
            let res = if cv {
                ctfe_expr_with_output(world, items, file, module, kids[1], env, depth + 1, budget, output)
            } else {
                env.truncate(saved);
                if let Some(&els) = kids.get(2) {
                    ctfe_expr_with_output(world, items, file, module, els, env, depth + 1, budget, output)
                } else {
                    Some(CtfeCtrl::Val(ConstVal::Tuple(Vec::new())))
                }
            };
            env.truncate(saved);
            res
        }
        N::ExprMatch => {
            let kids = src.children(node);
            let scrut = match ctfe_expr(world, items, file, module, *kids.first()?, env, depth + 1, budget)? {
                CtfeCtrl::Val(v) => v,
                other => return Some(other),
            };
            for &arm in &kids[1..] {
                let parts = src.children(arm);
                if parts.len() < 2 {
                    continue;
                }
                let saved = env.len();
                if ctfe_pat_match_bind(world, items, file, module, parts[0], &scrut, env, depth + 1)? {
                    if parts.len() >= 3 && src.kind(parts[1]) == N::Guard {
                        let gexpr = *src.children(parts[1]).first()?;
                        let gv = match ctfe_expr(world, items, file, module, gexpr, env, depth + 1, budget)? {
                            CtfeCtrl::Val(ConstVal::Bool(b)) => b,
                            other => {
                                env.truncate(saved);
                                return Some(other);
                            }
                        };
                        if !gv {
                            env.truncate(saved);
                            continue;
                        }
                    }
                    let body = *parts.last()?;
                    let res = ctfe_expr(world, items, file, module, body, env, depth + 1, budget);
                    env.truncate(saved);
                    return res;
                }
                env.truncate(saved);
            }
            None
        }
        N::ExprUnary => {
            let inner = src.children(node).first().copied()?;
            let val = ctfe_val(ctfe_expr_with_output(
                world,
                items,
                file,
                module,
                inner,
                env,
                depth + 1,
                budget,
                output,
            )?)?;
            match (src.tok(src.lo(node)), val) {
                (T::Minus, ConstVal::Int(v)) => Some(CtfeCtrl::Val(ConstVal::Int(v.wrapping_neg()))),
                (T::Minus, ConstVal::Float(bits)) => Some(CtfeCtrl::Val(ConstVal::Float((-f64::from_bits(bits)).to_bits()))),
                (T::Bang, ConstVal::Bool(b)) => Some(CtfeCtrl::Val(ConstVal::Bool(!b))),
                (T::Bang, ConstVal::Int(v)) => Some(CtfeCtrl::Val(ConstVal::Int(!v))),
                (T::And, v) => Some(CtfeCtrl::Val(ConstVal::Ref(Box::new(v)))),
                (T::Star, ConstVal::Ref(v)) => Some(CtfeCtrl::Val(*v)),
                (T::Star, ConstVal::FieldAddr(base, field)) => ctfe_pointed_field(*base, field).map(CtfeCtrl::Val),
                (T::Star, v) => Some(CtfeCtrl::Val(v)),
                _ => None,
            }
        }
        N::ExprRef if src.children(node).first().is_none_or(|&inner| src.kind(inner) != N::ExprField) => {
            let inner = src.children(node).first().copied()?;
            let val = ctfe_val(ctfe_expr(world, items, file, module, inner, env, depth + 1, budget)?)?;
            Some(CtfeCtrl::Val(ConstVal::Ref(Box::new(val))))
        }
        N::ExprCast => {
            let kids = src.children(node);
            if kids.len() < 2 {
                return None;
            }
            let mut source = Ty::NONE;
            let val = ctfe_val(ctfe_expr_with_output(
                world,
                items,
                file,
                module,
                kids[0],
                env,
                depth + 1,
                budget,
                &mut source,
            )?)?;
            let ty_node = kids[1];
            if src.kind(ty_node) == N::TyPtr
                && matches!(val, ConstVal::Ref(_))
                && !source.is_none()
                && (world.tys.kind(source).is_ptr() || world.tys.kind(source).is_ref())
            {
                let cx = TyCx {
                    items,
                    module,
                    self_ty: CTFE_SELF_TY.with(|c| c.get()),
                    params: Vec::new(),
                    file,
                    body_scope: &[],
                    owner: NONE,
                };
                let target = cx.lower_ty(world, ty_node).ok()?;
                let from = world.tys.inner(source);
                let to = world.tys.inner(target);
                if let Some(elem) = crate::layout::transparent_slice_element(world, from)
                    && crate::layout::transparent_slice_element(world, to) == Some(elem)
                {
                    output.clone_from(&target);
                    return Some(CtfeCtrl::Val(val));
                }
            }
            if let Some(ty) = const_fn_pointer_cast(world, items, file, module, ty_node, &val) {
                output.clone_from(&ty);
                return Some(CtfeCtrl::Val(val));
            }
            let prim = if src.kind(ty_node) == N::TyPath {
                let path = src.children(ty_node)[0];
                let segs = segments(&src, path);
                if segs.len() == 1 {
                    K::from_prim_name(seg_name(&src, segs[0])).or_else(|| {
                        let tycx = TyCx {
                            items,
                            module,
                            self_ty: CTFE_SELF_TY.with(|c| c.get()),
                            params: Vec::new(),
                            file,
                            body_scope: &[],
                            owner: NONE,
                        };
                        let ty = tycx.lower_ty(world, ty_node).ok()?;
                        let k = world.tys.kind(ty);
                        if k.is_int() { Some(k) } else { None }
                    })
                } else {
                    None
                }
            } else if src.kind(ty_node) == N::TyPtr {
                Some(K::Usize)
            } else if src.kind(ty_node) == N::TyInfer {
                let expected = CTFE_EXPECTED_TY.with(|cell| cell.get());
                (!expected.is_none()).then(|| world.tys.kind(expected)).filter(|kind| kind.is_int())
            } else {
                None
            }?;
            let raw = ctfe_as_int(world, &val)?;
            *output = Tys::prim(prim);
            if prim == K::F64 {
                let f = if (raw >> 127) != 0 { (raw as i128) as f64 } else { raw as f64 };
                return Some(CtfeCtrl::Val(ConstVal::Float(f.to_bits())));
            }
            if prim == K::F32 {
                let f = if (raw >> 127) != 0 { (raw as i128) as f32 } else { raw as f32 };
                return Some(CtfeCtrl::Val(ConstVal::Float((f as f64).to_bits())));
            }
            let bits = prim.int_bytes() * 8;
            if bits == 0 {
                return None;
            }
            let masked = if prim.is_signed() {
                match bits {
                    8 => (raw as i8) as i128 as u128,
                    16 => (raw as i16) as i128 as u128,
                    32 => (raw as i32) as i128 as u128,
                    64 => (raw as i64) as i128 as u128,
                    _ => raw,
                }
            } else if bits == 128 {
                raw
            } else {
                raw & ((1u128 << bits) - 1)
            };
            Some(CtfeCtrl::Val(ConstVal::Int(masked)))
        }
        N::ExprAssign | N::ExprAssignOp | N::ExprBinary => {
            let kids = src.children(node);
            if kids.len() < 2 {
                return None;
            }
            let op_start = src.hi(kids[0]);
            let op_end = src.lo(kids[1]);
            let mut op = String::new();
            for t in op_start..op_end {
                op.push_str(src.text(t));
            }
            if op == "&&" {
                let lv = ctfe_val(ctfe_expr(world, items, file, module, kids[0], env, depth + 1, budget)?)?;
                let ConstVal::Bool(lb) = lv else { return None };
                if !lb {
                    return Some(CtfeCtrl::Val(ConstVal::Bool(false)));
                }
                return ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget);
            }
            if op == "||" {
                let lv = ctfe_val(ctfe_expr(world, items, file, module, kids[0], env, depth + 1, budget)?)?;
                let ConstVal::Bool(lb) = lv else { return None };
                if lb {
                    return Some(CtfeCtrl::Val(ConstVal::Bool(true)));
                }
                return ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget);
            }
            if let Some(base_op) = op.strip_suffix('=')
                && !matches!(base_op, "=" | "!" | "<" | ">")
            {
                let rv = match ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)? {
                    CtfeCtrl::Val(value) => value,
                    other => return Some(other),
                };
                let (root, projections) = ctfe_place(world, items, file, module, kids[0], env, depth + 1, budget)?;
                let slot = ctfe_project_mut(world, ctfe_lookup_mut(env, root)?, &projections, budget)?;
                *slot = if base_op.is_empty() {
                    rv
                } else {
                    ctfe_eval_binop(world, base_op, slot.clone(), rv)?
                };
                return Some(CtfeCtrl::Val(ConstVal::Tuple(Vec::new())));
            }
            let mut lhs_ty = Ty::NONE;
            let mut rhs_ty = Ty::NONE;
            let lv = ctfe_val(ctfe_expr_with_output(
                world,
                items,
                file,
                module,
                kids[0],
                env,
                depth + 1,
                budget,
                &mut lhs_ty,
            )?)?;
            let rv = ctfe_val(ctfe_expr_with_output(
                world,
                items,
                file,
                module,
                kids[1],
                env,
                depth + 1,
                budget,
                &mut rhs_ty,
            )?)?;
            let result = ctfe_eval_binop(world, &op, lv, rv)?;
            if matches!(result, ConstVal::Int(_)) {
                *output = if lhs_ty.is_none() && !matches!(op.as_str(), "<<" | ">>") {
                    rhs_ty
                } else {
                    lhs_ty
                };
            }
            Some(CtfeCtrl::Val(result))
        }
        N::ExprRepeat => {
            let kids = src.children(node);
            if kids.len() < 2 {
                return None;
            }
            let mut elem_ty = Ty::NONE;
            let elem = ctfe_val(ctfe_expr_with_output(
                world,
                items,
                file,
                module,
                kids[0],
                env,
                depth + 1,
                budget,
                &mut elem_ty,
            )?)?;
            let cv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
            let count = usize::try_from(ctfe_as_int(world, &cv)?).ok()?;
            if !elem_ty.is_none() {
                *output = world.tys.array(elem_ty, u32::try_from(count).ok()?);
            }
            if count > CTFE_AGGREGATE_REPEAT_MAX {
                if count > *budget as usize
                    || !matches!(elem, ConstVal::Int(_) | ConstVal::Float(_) | ConstVal::Bool(_) | ConstVal::Char(_))
                {
                    return None;
                }
                return Some(CtfeCtrl::Val(ConstVal::Repeat(Box::new(elem), count)));
            }
            Some(CtfeCtrl::Val(ConstVal::Array(vec![elem; count])))
        }
        N::ExprArray => {
            let kids = src.children(node);
            if kids.len() == 2 && src.tok(src.hi(kids[0])) == T::Semi {
                let elem = ctfe_val(ctfe_expr(world, items, file, module, kids[0], env, depth + 1, budget)?)?;
                let cv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                let count = usize::try_from(ctfe_as_int(world, &cv)?).ok()?;
                if count > 64 {
                    return Some(CtfeCtrl::Val(ConstVal::Repeat(Box::new(elem), count)));
                }
                return Some(CtfeCtrl::Val(ConstVal::Array(vec![elem; count])));
            }
            let mut out = Vec::with_capacity(kids.len());
            for k in kids {
                out.push(ctfe_val(ctfe_expr(world, items, file, module, k, env, depth + 1, budget)?)?);
            }
            Some(CtfeCtrl::Val(ConstVal::Array(out)))
        }
        N::ExprTuple => {
            let kids = src.children(node);
            let mut out = Vec::with_capacity(kids.len());
            for k in kids {
                out.push(ctfe_val(ctfe_expr(world, items, file, module, k, env, depth + 1, budget)?)?);
            }
            Some(CtfeCtrl::Val(ConstVal::Tuple(out)))
        }
        N::ExprStruct => {
            let children = src.children(node);
            let path = *children.first()?;
            let cur_self = CTFE_SELF_TY.with(|c| c.get());
            let def = resolve_const_path_def(world, items, module, cur_self, &src, path, true)
                .or_else(|| block_struct(world, items, file, &src, path))?;
            if !matches!(world.kind(def), DefKind::Struct | DefKind::Variant) {
                return None;
            }
            if world.kind(def) == DefKind::Variant {
                let parent = world.def_parent[def as usize];
                if parent != NONE {
                    world.load_adt(parent);
                }
            } else {
                world.load_adt(def);
            }
            let fields = world.def_fields[def as usize].clone();
            if fields.is_empty() && children.len() == 1 {
                return Some(CtfeCtrl::Val(ConstVal::Struct(def, Vec::new())));
            }
            let mut values: Vec<Option<ConstVal>> = vec![None; fields.len()];
            let mut base_vals: Option<Vec<ConstVal>> = None;
            for &child in &children[1..] {
                if cfg_off(&src, items.cfg_for(file), child) {
                    continue;
                }
                if src.kind(child) == N::StructBase {
                    let base_expr = *src.children(child).last()?;
                    let base = ctfe_val(ctfe_expr(world, items, file, module, base_expr, env, depth + 1, budget)?)?;
                    if let ConstVal::Struct(bdef, bvals) = base
                        && bdef == def
                        && bvals.len() == fields.len()
                    {
                        base_vals = Some(bvals);
                        continue;
                    }
                    return None;
                }
                if src.kind(child) != N::FieldInit {
                    return None;
                }
                let fname_str = src.ident(src.after_attrs(child));
                let fname = world.syms.intern(fname_str);
                let fidx = fields.iter().position(|f| f.name == fname)?;
                let fexpr = *src.children(child).last()?;
                values[fidx] = Some(
                    if src.kind(fexpr) == N::ExprPath && !src.has_children(fexpr) && ctfe_lookup(env, fname_str).is_none() {
                        const_shorthand_callback(world, items, module, fields[fidx])?
                    } else {
                        ctfe_val(ctfe_expr(world, items, file, module, fexpr, env, depth + 1, budget)?)?
                    },
                );
            }
            let mut out = Vec::with_capacity(fields.len());
            for (idx, v) in values.into_iter().enumerate() {
                if let Some(val) = v {
                    out.push(val);
                } else if let Some(ref bvals) = base_vals {
                    out.push(bvals[idx].clone());
                } else {
                    return None;
                }
            }
            Some(CtfeCtrl::Val(ConstVal::Struct(def, out)))
        }
        N::ExprIndex => {
            let kids = src.children(node);
            if kids.len() < 2 {
                return None;
            }
            if let Some((_, ty)) = ctfe_local_sequence(&src, kids[0], env) {
                let iv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                let index = usize::try_from(ctfe_as_int(world, &iv)?).ok()?;
                let (value, _) = ctfe_local_sequence(&src, kids[0], env)?;
                if !ty.is_none() && matches!(world.tys.kind(ty), K::Array | K::Slice) {
                    output.clone_from(&world.tys.inner(ty));
                }
                return ctfe_sequence_at(value, index).map(CtfeCtrl::Val);
            }
            if src.kind(kids[0]) == N::ExprField
                && let Some(root) = src.first_child(kids[0])
                && src.kind(root) == N::ExprPath
                && let Some(binding) = ctfe_lookup(env, src.ident(src.lo(root)))
                && let Some((def, field)) = ctfe_static_field(world, items, &binding.value, src.ident(src.hi(kids[0]) - 1))
            {
                let index = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                let index = usize::try_from(ctfe_as_int(world, &index)?).ok()?;
                let ConstVal::Struct(adt, fields) = world.const_values.get(&def)? else {
                    return None;
                };
                let mut array = fields.get(field)?;
                let mut ty = world.def_fields[*adt as usize][field].ty;
                while let ConstVal::Ref(inner) = array {
                    array = inner;
                    if !ty.is_none() && world.tys.kind(ty).is_ref() {
                        ty = world.tys.inner(ty);
                    }
                }
                if !ty.is_none() && matches!(world.tys.kind(ty), K::Array | K::Slice) {
                    output.clone_from(&world.tys.inner(ty));
                }
                return ctfe_sequence_at(array, index).map(CtfeCtrl::Val);
            }
            let mut base_ty = Ty::NONE;
            let mut base = ctfe_val(ctfe_expr_with_output(
                world,
                items,
                file,
                module,
                kids[0],
                env,
                depth + 1,
                budget,
                &mut base_ty,
            )?)?;
            if !base_ty.is_none() && matches!(world.tys.kind(base_ty), K::Array | K::Slice) {
                *output = world.tys.inner(base_ty);
            }
            loop {
                match base {
                    ConstVal::Ref(inner) => base = *inner,
                    ConstVal::FieldAddr(value, field) => base = ctfe_pointed_field(*value, field)?,
                    ConstVal::StaticRef(sdef) => {
                        if let Some(sv) = world.const_values.get(&sdef).cloned() {
                            base = sv;
                        } else if let Some(&sfile) = items.def_file.get(&sdef)
                            && try_eval_const_def(world, items, sdef, sfile)
                            && let Some(sv) = world.const_values.get(&sdef).cloned()
                        {
                            base = sv;
                        } else {
                            break;
                        }
                    }
                    _ => break,
                }
            }
            let iv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
            let idx = usize::try_from(ctfe_as_int(world, &iv)?).ok()?;
            ctfe_sequence_at(&base, idx).map(CtfeCtrl::Val)
        }
        N::ExprMethod => {
            let kids = src.children(node);
            let recv_node = *kids.first()?;
            if kids.len() == 1
                && src.tok(src.hi(recv_node)) == T::Dot
                && let name @ ("len" | "is_empty") = src.ident(src.hi(recv_node) + 1)
                && let Some((value, _)) = ctfe_local_sequence(&src, recv_node, env)
            {
                let len = ctfe_sequence_len(value)?;
                if name == "len" {
                    output.clone_from(&Tys::USIZE);
                    return Some(CtfeCtrl::Val(ConstVal::Int(len as u128)));
                }
                return Some(CtfeCtrl::Val(ConstVal::Bool(len == 0)));
            }
            let mut recv_ty = Ty::NONE;
            let mut recv = ctfe_val(ctfe_expr_with_output(
                world,
                items,
                file,
                module,
                recv_node,
                env,
                depth + 1,
                budget,
                &mut recv_ty,
            )?)?;
            while let ConstVal::Ref(inner) = recv {
                recv = *inner;
            }
            let name = if src.tok(src.hi(recv_node)) == T::Dot {
                src.ident(src.hi(recv_node) + 1)
            } else {
                return None;
            };
            if kids.len() == 1
                && matches!(name, "size" | "align")
                && let ConstVal::Struct(def, fields) = &recv
                && world.path_eq(*def, "core::alloc::layout::Layout")
            {
                return Some(CtfeCtrl::Val(fields.get(usize::from(name == "align"))?.clone()));
            }
            if let ConstVal::FieldAddr(base, field) = recv {
                if kids.len() == 1 && matches!(name, "as_ptr" | "cast" | "cast_mut" | "cast_const") {
                    return Some(CtfeCtrl::Val(ConstVal::FieldAddr(base, field)));
                }
                recv = ctfe_pointed_field(*base, field)?;
            }
            if name == "to_bits"
                && kids.len() == 1
                && let ConstVal::Float(bits) = recv
            {
                if recv_ty == Tys::prim(K::F32) {
                    *output = Tys::U32;
                    let raw = (f64::from_bits(bits) as f32).to_bits();
                    return Some(CtfeCtrl::Val(ConstVal::Int(u128::from(raw))));
                }
                if recv_ty != Tys::F64 {
                    return None;
                }
                *output = Tys::prim(K::U64);
                return Some(CtfeCtrl::Val(ConstVal::Int(u128::from(bits))));
            }
            if name == "as_ptr" && kids.len() == 1 && !recv_ty.is_none() {
                let seq = if world.tys.kind(recv_ty).is_ref() {
                    world.tys.inner(recv_ty)
                } else {
                    recv_ty
                };
                if matches!(world.tys.kind(seq), K::Array | K::Slice)
                    && let elem = world.tys.inner(seq)
                    && matches!(world.tys.kind(elem), K::U8 | K::I8)
                    && matches!(recv, ConstVal::Array(_) | ConstVal::Repeat(..) | ConstVal::Bytes(_))
                {
                    output.clone_from(&world.tys.ptr(elem, false));
                    return Some(CtfeCtrl::Val(ConstVal::Ref(Box::new(recv))));
                }
            }
            if name == "cast"
                && !recv_ty.is_none()
                && world.tys.kind(recv_ty) == K::Ptr
                && matches!(world.tys.kind(world.tys.inner(recv_ty)), K::U8 | K::I8)
                && let [_, generics] = *kids
                && src.kind(generics) == N::GenericArgs
                && let [target] = *src.children(generics)
            {
                let cx = TyCx {
                    items,
                    module,
                    self_ty: CTFE_SELF_TY.with(|c| c.get()),
                    params: Vec::new(),
                    file,
                    body_scope: &[],
                    owner: NONE,
                };
                let elem = cx.lower_ty(world, target).ok()?;
                if matches!(world.tys.kind(elem), K::U8 | K::I8) {
                    output.clone_from(&world.tys.ptr(elem, false));
                    return Some(CtfeCtrl::Val(ConstVal::Ref(Box::new(recv))));
                }
            }
            let int_kind = (!recv_ty.is_none()).then(|| world.tys.kind(recv_ty)).filter(|k| k.is_int());
            if name == "as_bytes"
                && kids.len() == 1
                && let ConstVal::Str(s) = recv
            {
                return Some(CtfeCtrl::Val(ConstVal::Bytes(s.into_bytes())));
            }
            if name == "expect" && kids.len() == 2 {
                ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                return unwrap_const_option(world, recv).map(CtfeCtrl::Val);
            }
            if name == "unwrap" && kids.len() == 1 {
                return unwrap_const_option(world, recv).map(CtfeCtrl::Val);
            }
            if kids.len() == 1
                && matches!(name, "is_some" | "is_none")
                && let Some(some) = ctfe_option_is_some(world, &recv)
            {
                return Some(CtfeCtrl::Val(ConstVal::Bool(some == (name == "is_some"))));
            }
            match name {
                "len" if kids.len() == 1 => {
                    let n = ctfe_sequence_len(&recv)?;
                    *output = Tys::USIZE;
                    Some(CtfeCtrl::Val(ConstVal::Int(n as u128)))
                }
                "is_empty" if kids.len() == 1 => {
                    let empty = ctfe_sequence_len(&recv)? == 0;
                    Some(CtfeCtrl::Val(ConstVal::Bool(empty)))
                }
                "split_at" if kids.len() == 2 && matches!(recv, ConstVal::Bytes(_)) => {
                    let ConstVal::Bytes(mut bytes) = recv else { return None };
                    let mid = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let mid = usize::try_from(ctfe_as_int(world, &mid)?).ok()?;
                    let copied = bytes.len().checked_sub(mid)?;
                    *budget = budget.checked_sub(u32::try_from(copied).ok()?)?;
                    let right = bytes.split_off(mid);
                    Some(CtfeCtrl::Val(ConstVal::Tuple(vec![ConstVal::Bytes(bytes), ConstVal::Bytes(right)])))
                }
                "to_le_bytes" | "to_be_bytes" | "to_ne_bytes" if kids.len() == 1 => {
                    let v = ctfe_as_int(world, &recv)?;
                    let n = int_kind?.int_bytes() as usize;
                    let le = name == "to_le_bytes" || (name == "to_ne_bytes" && cfg!(target_endian = "little"));
                    let mut out = Vec::with_capacity(n);
                    if le {
                        for i in 0..n {
                            out.push(ConstVal::Int((v >> (8 * i)) & 0xff));
                        }
                    } else {
                        for i in (0..n).rev() {
                            out.push(ConstVal::Int((v >> (8 * i)) & 0xff));
                        }
                    }
                    Some(CtfeCtrl::Val(ConstVal::Array(out)))
                }
                "is_ascii_alphabetic" if kids.len() == 1 => {
                    let b = ctfe_as_int(world, &recv)? as u8;
                    Some(CtfeCtrl::Val(ConstVal::Bool(b.is_ascii_alphabetic())))
                }
                "is_ascii_digit" if kids.len() == 1 => {
                    let b = ctfe_as_int(world, &recv)? as u8;
                    Some(CtfeCtrl::Val(ConstVal::Bool(b.is_ascii_digit())))
                }
                "is_ascii_alphanumeric" if kids.len() == 1 => {
                    let b = ctfe_as_int(world, &recv)? as u8;
                    Some(CtfeCtrl::Val(ConstVal::Bool(b.is_ascii_alphanumeric())))
                }
                "is_ascii_hexdigit" if kids.len() == 1 => {
                    let b = ctfe_as_int(world, &recv)? as u8;
                    Some(CtfeCtrl::Val(ConstVal::Bool(b.is_ascii_hexdigit())))
                }
                "is_ascii_whitespace" if kids.len() == 1 => {
                    let b = ctfe_as_int(world, &recv)? as u8;
                    Some(CtfeCtrl::Val(ConstVal::Bool(b.is_ascii_whitespace())))
                }
                "wrapping_mul" | "wrapping_add" | "wrapping_sub" if kids.len() == 2 && int_kind.is_some() => {
                    let a = ctfe_as_int(world, &recv)?;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)?;
                    let kind = int_kind?;
                    let raw = match name {
                        "wrapping_mul" => a.wrapping_mul(b),
                        "wrapping_add" => a.wrapping_add(b),
                        _ => a.wrapping_sub(b),
                    };
                    let shift = u128::BITS - kind.int_bytes() * 8;
                    let wrapped = if kind.is_signed() {
                        (((raw << shift) as i128) >> shift) as u128
                    } else {
                        (raw << shift) >> shift
                    };
                    *output = recv_ty;
                    Some(CtfeCtrl::Val(ConstVal::Int(wrapped)))
                }
                "saturating_add" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)? as u64;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)? as u64;
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(a.saturating_add(b)))))
                }
                "saturating_sub" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)? as u64;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)? as u64;
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(a.saturating_sub(b)))))
                }
                "saturating_mul" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)? as u64;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)? as u64;
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(a.saturating_mul(b)))))
                }
                "div_ceil" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)?;
                    if b == 0 {
                        return None;
                    }
                    *output = recv_ty;
                    Some(CtfeCtrl::Val(ConstVal::Int(a.div_ceil(b))))
                }
                "next_multiple_of" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)?;
                    if b == 0 {
                        return None;
                    }
                    Some(CtfeCtrl::Val(ConstVal::Int(a.next_multiple_of(b))))
                }
                "reverse_bits" if kids.len() == 1 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let rbits = int_kind.unwrap_or(K::U64).int_bytes() * 8;
                    let rev = match rbits {
                        8 => u128::from((a as u8).reverse_bits()),
                        16 => u128::from((a as u16).reverse_bits()),
                        32 => u128::from((a as u32).reverse_bits()),
                        128 => a.reverse_bits(),
                        _ => u128::from((a as u64).reverse_bits()),
                    };
                    Some(CtfeCtrl::Val(ConstVal::Int(rev)))
                }
                "leading_zeros" if kids.len() == 1 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let rbits = int_kind.unwrap_or(K::U64).int_bytes() * 8;
                    let lz = match rbits {
                        8 => (a as u8).leading_zeros(),
                        16 => (a as u16).leading_zeros(),
                        32 => (a as u32).leading_zeros(),
                        128 => a.leading_zeros(),
                        _ => (a as u64).leading_zeros(),
                    };
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(lz))))
                }
                "trailing_zeros" if kids.len() == 1 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let rbits = int_kind.unwrap_or(K::U64).int_bytes() * 8;
                    let tz = match rbits {
                        8 => (a as u8).trailing_zeros(),
                        16 => (a as u16).trailing_zeros(),
                        32 => (a as u32).trailing_zeros(),
                        128 => a.trailing_zeros(),
                        _ => (a as u64).trailing_zeros(),
                    };
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(tz))))
                }
                "count_ones" if kids.len() == 1 => {
                    let a = ctfe_as_int(world, &recv)?;
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(a.count_ones()))))
                }
                "checked_add" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)?;
                    let some_def = world.prelude_def("Some", false)?;
                    let none_def = world.prelude_def("None", false)?;
                    match a.checked_add(b) {
                        Some(v) => Some(CtfeCtrl::Val(ConstVal::Struct(some_def, vec![ConstVal::Int(v)]))),
                        None => Some(CtfeCtrl::Val(ConstVal::Struct(none_def, Vec::new()))),
                    }
                }
                "checked_sub" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)?;
                    let some_def = world.prelude_def("Some", false)?;
                    let none_def = world.prelude_def("None", false)?;
                    match a.checked_sub(b) {
                        Some(v) => Some(CtfeCtrl::Val(ConstVal::Struct(some_def, vec![ConstVal::Int(v)]))),
                        None => Some(CtfeCtrl::Val(ConstVal::Struct(none_def, Vec::new()))),
                    }
                }
                "checked_mul" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)?;
                    ctfe_checked_mul(world, int_kind, a, b)
                }
                "div_euclid" | "rem_euclid" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)?;
                    let signed = int_kind.is_some_and(K::is_signed) || (int_kind.is_none() && (a as i128) < 0);
                    let rbits = int_kind.unwrap_or(K::I64).int_bytes() * 8;
                    let res = if signed {
                        let sext = |v: u128| match rbits {
                            8 => (v as i8) as i128,
                            16 => (v as i16) as i128,
                            32 => (v as i32) as i128,
                            128 => v as i128,
                            _ => (v as i64) as i128,
                        };
                        let (sa, sb) = (sext(a), sext(b));
                        let r = if name == "div_euclid" {
                            sa.checked_div_euclid(sb)?
                        } else {
                            sa.checked_rem_euclid(sb)?
                        };
                        r as u128
                    } else if name == "div_euclid" {
                        a.checked_div_euclid(b)?
                    } else {
                        a.checked_rem_euclid(b)?
                    };
                    Some(CtfeCtrl::Val(ConstVal::Int(res)))
                }
                "ilog" if kids.len() == 2 => {
                    let value = ctfe_as_int(world, &recv)?;
                    let arg = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let base = ctfe_as_int(world, &arg)?;
                    let log = if int_kind.is_some_and(|kind| kind.is_signed()) {
                        (value as i128).checked_ilog(base as i128)?
                    } else {
                        value.checked_ilog(base)?
                    };
                    output.clone_from(&Tys::U32);
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(log))))
                }
                "ilog2" if kids.len() == 1 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let log = if int_kind.is_some_and(|kind| kind.is_signed()) {
                        (a as i128).checked_ilog2()?
                    } else {
                        a.checked_ilog2()?
                    };
                    *output = Tys::U32;
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(log))))
                }
                "ilog10" if kids.len() == 1 => {
                    let a = ctfe_as_int(world, &recv)?;
                    if a == 0 {
                        return None;
                    }
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(a.ilog10()))))
                }
                "is_power_of_two" if kids.len() == 1 => {
                    let value = ctfe_as_int(world, &recv)?;
                    output.clone_from(&Tys::BOOL);
                    Some(CtfeCtrl::Val(ConstVal::Bool(value.is_power_of_two())))
                }
                "next_power_of_two" if kids.len() == 1 => {
                    let a = ctfe_as_int(world, &recv)? as u64;
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(a.checked_next_power_of_two()?))))
                }
                "pow" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)? as u64;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)? as u32;
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(a.wrapping_pow(b)))))
                }
                "min" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)?;
                    Some(CtfeCtrl::Val(ConstVal::Int(a.min(b))))
                }
                "max" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)?;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)?;
                    Some(CtfeCtrl::Val(ConstVal::Int(a.max(b))))
                }
                "rotate_left" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)? as u64;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)? as u32;
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(a.rotate_left(b)))))
                }
                "rotate_right" if kids.len() == 2 => {
                    let a = ctfe_as_int(world, &recv)? as u64;
                    let bv = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    let b = ctfe_as_int(world, &bv)? as u32;
                    Some(CtfeCtrl::Val(ConstVal::Int(u128::from(a.rotate_right(b)))))
                }
                "unsigned_abs" if kids.len() == 1 => {
                    let a = ctfe_as_int(world, &recv)? as i128;
                    Some(CtfeCtrl::Val(ConstVal::Int(a.unsigned_abs())))
                }
                _ => {
                    let adt_def = match &recv {
                        ConstVal::StaticRef(def) => {
                            let ty = world.def_ty[*def as usize];
                            (!ty.is_none() && world.tys.kind(ty) == K::Adt).then(|| world.tys.a(ty))
                        }
                        ConstVal::Struct(d, _) => {
                            if world.kind(*d) == DefKind::Variant {
                                Some(world.def_parent[*d as usize])
                            } else {
                                Some(*d)
                            }
                        }
                        _ => None,
                    }?;
                    let mut method_self = recv_ty;
                    while !method_self.is_none() && world.tys.kind(method_self).is_ref() {
                        method_self = world.tys.inner(method_self);
                    }
                    if method_self.is_none() {
                        let current_self = CTFE_SELF_TY.with(|cell| cell.get());
                        if !current_self.is_none() && const_expr_is_implicit_self(&src, recv_node) {
                            method_self = current_self;
                        } else if world.def_params.get(adt_def as usize).copied().unwrap_or(0) == 0 {
                            method_self = world.tys.adt(adt_def, &[]);
                        } else {
                            return None;
                        }
                    }
                    let msym = world.syms.intern(name);
                    let imps = world.inherent.get(&adt_def).cloned().unwrap_or_default();
                    let mut mdef = None;
                    for imp in imps {
                        let Some(impl_self) = world.impl_self.get(&imp).copied() else {
                            continue;
                        };
                        let mut binds = Vec::new();
                        let matches = impl_self == method_self || world.match_ty(impl_self, method_self, &mut binds);
                        if matches
                            && let Some(&item) = world.impl_items.get(&(imp, msym))
                            && world.kind(item) == DefKind::AssocFn
                        {
                            mdef = Some(item);
                            break;
                        }
                    }
                    let mdef = match mdef {
                        Some(def) => def,
                        None => {
                            let mut found = None;
                            for want_self in [true, false] {
                                let cands = world.ext_methods_sym(method_self, msym, want_self);
                                if let Some(&(def, _)) = cands.iter().find(|&&(def, _)| world.kind(def) == DefKind::AssocFn) {
                                    found = Some(def);
                                    break;
                                }
                            }
                            found?
                        }
                    };
                    let sig = world.def_ty[mdef as usize];
                    if !sig.is_none() && world.tys.kind(sig) == K::FnPtr {
                        *output = *world.tys.args_of(sig).last()?;
                    }
                    let mut margs = Vec::with_capacity(kids.len());
                    margs.push(recv);
                    for &arg in &kids[1..] {
                        margs.push(ctfe_val(ctfe_expr(world, items, file, module, arg, env, depth + 1, budget)?)?);
                    }
                    Some(CtfeCtrl::Val(ctfe_call_fn(
                        world,
                        items,
                        mdef,
                        &mut margs,
                        method_self,
                        depth + 1,
                        budget,
                    )?))
                }
            }
        }
        N::ExprField | N::ExprRef => {
            let borrow = src.kind(node) == N::ExprRef;
            let node = if borrow { *src.children(node).first()? } else { node };
            let kids = src.children(node);
            let recv_node = *kids.first()?;
            let mut recv = ctfe_val(ctfe_expr(world, items, file, module, recv_node, env, depth + 1, budget)?)?;
            while let ConstVal::Ref(inner) = recv {
                recv = *inner;
            }
            let tok = src.hi(recv_node) + 1;
            if src.tok(tok - 1) != T::Dot || tok >= src.hi(node) {
                return None;
            }
            let name = src.ident(tok);
            if borrow
                && let ConstVal::Struct(def, values) = &recv
                && world.kind(*def) == DefKind::Struct
                && let Some(field) = ctfe_field_index(world, *def, name)
                && matches!(values.get(field), Some(ConstVal::Array(_) | ConstVal::Repeat(_, _)))
                && promotable_adt_ty(world, *def).is_some()
            {
                return Some(CtfeCtrl::Val(ConstVal::FieldAddr(Box::new(recv), field as u32)));
            }
            if let ConstVal::StaticRef(def) = recv {
                let file = *items.def_file.get(&def)?;
                let src = items.files[file as usize].src();
                let item = world.def_node[def as usize];
                let init = src
                    .children(item)
                    .into_iter()
                    .find(|&n| src.kind(n).category() == nanorust_syntax::Category::Expr)?;
                if (src.after_attrs(item)..src.lo(init))
                    .take_while(|&t| src.tok(t) != T::Colon)
                    .any(|t| src.tok(t) == T::KwMut)
                {
                    return None;
                }
                if !borrow
                    && src.kind(init) == N::ExprStruct
                    && let Some(field) = src.children(init).into_iter().find(|&child| {
                        src.kind(child) == N::FieldInit
                            && src.ident(src.after_attrs(child)) == name
                            && !cfg_off(&src, items.cfg_for(file), child)
                    })
                    && let Some(&value) = src.children(field).last()
                    && src.kind(value) == N::ExprLit
                {
                    return eval_const_with_self(world, items, file, module_of(world, def), Ty::NONE, value, depth + 1).map(CtfeCtrl::Val);
                }
                recv = if let Some(value) = world.const_values.get(&def) {
                    value.clone()
                } else {
                    eval_const_with_self(world, items, file, module_of(world, def), Ty::NONE, init, depth + 1)?
                };
            }
            if let ConstVal::Struct(def, _) = &recv
                && let Some(index) = ctfe_field_index(world, *def, name)
                && let Some(field) = world.def_fields[*def as usize].get(index)
                && !field.ty.is_none()
                && !world.tys.has_param(field.ty)
            {
                let field_ty = if borrow { world.tys.reference(field.ty, false) } else { field.ty };
                output.clone_from(&field_ty);
            }
            let value = ctfe_field_slot(world, &mut recv, name)?.clone();
            Some(CtfeCtrl::Val(if borrow { ConstVal::Ref(Box::new(value)) } else { value }))
        }
        N::ExprCall => {
            let kids = src.children(node);
            let callee = *kids.first()?;
            if src.kind(callee) != N::ExprPath {
                return None;
            }
            let path = *src.children(callee).first()?;
            let segs = segments(&src, path);
            if kids.len() == 1 && !segs.is_empty() {
                if let Some(limit) = primitive_limit_call(&src, &segs) {
                    return Some(CtfeCtrl::Val(limit));
                }
                let last = seg_name(&src, *segs.last()?);
                if matches!(last, "null" | "null_mut") {
                    return Some(CtfeCtrl::Val(ConstVal::Int(0)));
                }
                if matches!(last, "size_of" | "align_of" | "needs_drop" | "new")
                    && let Some(ga) = seg_generic_args(&src, *segs.last()?)
                    && let [targ] = *src.children(ga).as_slice()
                    && let Some(ty) = ctfe_type_arg(world, items, file, module, targ)
                {
                    if last == "needs_drop" {
                        let element = if world.tys.kind(ty) == K::Slice { world.tys.inner(ty) } else { ty };
                        return Some(CtfeCtrl::Val(ConstVal::Bool(world.needs_drop_depth(element, 0).ok()?)));
                    }
                    if last != "new" {
                        let lid = crate::layout::layout(world, ty).ok()?;
                        let lay = &world.layouts[lid as usize];
                        let v = if last == "size_of" { lay.size as u128 } else { lay.align as u128 };
                        return Some(CtfeCtrl::Val(ConstVal::Int(v)));
                    }
                    if segs.len() > 1
                        && let Some(PathRes::Def(layout)) = resolve_module_path(world, items, module, &src, &segs[..segs.len() - 1], 0)
                        && world.path_eq(layout, "core::alloc::layout::Layout")
                    {
                        let lid = crate::layout::layout(world, ty).ok()?;
                        let lay = &world.layouts[lid as usize];
                        let fields = vec![ConstVal::Int(lay.size.into()), ConstVal::Int(lay.align.into())];
                        return Some(CtfeCtrl::Val(ConstVal::Struct(layout, fields)));
                    }
                }
                if segs.len() >= 2 && last == "uninit" && seg_name(&src, segs[segs.len() - 2]) == "MaybeUninit" {
                    return Some(CtfeCtrl::Val(ConstVal::Uninit));
                }
                if segs.len() >= 2 && last == "new" {
                    let owner = seg_name(&src, segs[segs.len() - 2]);
                    match owner {
                        "Once" => return Some(CtfeCtrl::Val(ConstVal::StdInit(StdInitKind::Once))),
                        "OnceLock" => return Some(CtfeCtrl::Val(ConstVal::StdInit(StdInitKind::OnceLock))),
                        "Condvar" => return Some(CtfeCtrl::Val(ConstVal::Int(0))),
                        "Vec" | "String" => return Some(CtfeCtrl::Val(ConstVal::StdInit(StdInitKind::VecEmpty))),
                        "BTreeMap" | "BTreeSet" => return Some(CtfeCtrl::Val(ConstVal::StdInit(StdInitKind::BTreeMapEmpty))),
                        _ => {}
                    }
                }
            }
            if kids.len() == 2
                && segs.last().is_some_and(|&seg| seg_name(&src, seg) == "from_ref")
                && let Some(def) = resolve_const_path_def(world, items, module, CTFE_SELF_TY.with(|c| c.get()), &src, path, false)
                && world.path_eq(def, "core::ptr::from_ref")
            {
                let mut ty = Ty::NONE;
                let value = ctfe_val(ctfe_expr_with_output(
                    world,
                    items,
                    file,
                    module,
                    kids[1],
                    env,
                    depth + 1,
                    budget,
                    &mut ty,
                )?)?;
                if !ty.is_none() && world.tys.kind(ty).is_ref() && matches!(value, ConstVal::Ref(_)) {
                    output.clone_from(&world.tys.ptr(world.tys.inner(ty), false));
                    return Some(CtfeCtrl::Val(value));
                }
                return None;
            }
            if kids.len() == 2 && !segs.is_empty() && seg_name(&src, *segs.last()?) == "transmute" {
                let inner = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                if let Some(ga) = seg_generic_args(&src, *segs.last()?) {
                    let targs: Vec<u32> = src
                        .children(ga)
                        .into_iter()
                        .filter(|&c| src.kind(c).category() == nanorust_syntax::Category::Ty)
                        .collect();
                    if let Some(&dst_ty) = targs.last()
                        && src.kind(dst_ty) == N::TyPath
                        && let Some(&dp) = src.children(dst_ty).first()
                    {
                        let dsegs = segments(&src, dp);
                        if dsegs.len() == 1 {
                            match (seg_name(&src, dsegs[0]), &inner) {
                                ("f64", ConstVal::Int(v)) => return Some(CtfeCtrl::Val(ConstVal::Float(*v as u64))),
                                ("f32", ConstVal::Int(v)) => {
                                    return Some(CtfeCtrl::Val(ConstVal::Float((f32::from_bits(*v as u32) as f64).to_bits())));
                                }
                                ("u64" | "i64" | "usize" | "isize", ConstVal::Float(bits)) => {
                                    return Some(CtfeCtrl::Val(ConstVal::Int(u128::from(*bits))));
                                }
                                ("u32" | "i32", ConstVal::Float(bits)) => {
                                    return Some(CtfeCtrl::Val(ConstVal::Int(u128::from((f64::from_bits(*bits) as f32).to_bits()))));
                                }
                                _ => {}
                            }
                        }
                    }
                }
                return Some(CtfeCtrl::Val(inner));
            }
            if kids.len() == 2
                && !segs.is_empty()
                && seg_name(&src, segs[segs.len() - 1]) == "new"
                && nonzero_new_owner(world, items, module, &src, path)
            {
                let ConstVal::Int(value) = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)? else {
                    return None;
                };
                return const_nonzero_new(world, value).map(CtfeCtrl::Val);
            }
            let cur_self = CTFE_SELF_TY.with(|c| c.get());
            if let [owner, method] = segs.as_slice()
                && seg_name(&src, *method) == "checked_mul"
                && let Some(kind) = K::from_prim_name(seg_name(&src, *owner))
                && kind.is_int()
                && let [_, left, right] = *kids.as_slice()
            {
                let av = ctfe_val(ctfe_expr(world, items, file, module, left, env, depth + 1, budget)?)?;
                let bv = ctfe_val(ctfe_expr(world, items, file, module, right, env, depth + 1, budget)?)?;
                return ctfe_checked_mul(world, Some(kind), ctfe_as_int(world, &av)?, ctfe_as_int(world, &bv)?);
            }
            if segs.len() >= 2 && kids.len() == 2 {
                let method = seg_name(&src, segs[segs.len() - 1]);
                let owner = seg_name(&src, segs[segs.len() - 2]);
                if matches!(method, "from_le_bytes" | "from_be_bytes" | "from_ne_bytes")
                    && let Some(kind) = K::from_prim_name(owner).or_else(|| {
                        let target = const_receiver_ty(world, items, file, module, cur_self, &src, path, env, depth + 1)?;
                        Some(world.tys.kind(target))
                    })
                    && kind.is_int()
                {
                    let bytes = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    output.clone_from(&Tys::prim(kind));
                    return Some(CtfeCtrl::Val(integer_from_bytes(kind, method, bytes)?));
                }
                if method == "from_bits" && matches!(owner, "f32" | "f64") {
                    let kind = K::from_prim_name(owner)?;
                    let value = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    output.clone_from(&Tys::prim(kind));
                    return Some(CtfeCtrl::Val(float_from_bits(kind, value)?));
                }
                if method == "new_unchecked" && is_nonzero_wrapper(world, items, module, &src, &segs[..segs.len() - 1]) {
                    let value = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                    return const_nonzero(value).map(CtfeCtrl::Val);
                }
                if method == "new" {
                    if owner.starts_with("Atomic") || matches!(owner, "Cell" | "UnsafeCell" | "ManuallyDrop") {
                        let inner = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                        return Some(CtfeCtrl::Val(inner));
                    }
                    if owner == "Mutex" {
                        let inner = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                        return Some(CtfeCtrl::Val(ConstVal::StdInit(StdInitKind::Mutex(Box::new(inner)))));
                    }
                    if owner == "RwLock" {
                        let inner = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                        return Some(CtfeCtrl::Val(ConstVal::StdInit(StdInitKind::RwLock(Box::new(inner)))));
                    }
                }
            }
            if kids.len() == 3
                && let [root, module_seg, function] = segs.as_slice()
                && matches!(seg_name(&src, *root), "core" | "std")
                && seg_name(&src, *module_seg) == "slice"
                && seg_name(&src, *function) == "from_raw_parts"
                && let root_sym = world.syms.intern(seg_name(&src, *root))
                && lookup_in(world, items, module, root_sym, true, 0).is_none_or(|def| world.ext.def_src.contains_key(&def))
            {
                let mut ptr_ty = Ty::NONE;
                let ptr = ctfe_val(ctfe_expr_with_output(
                    world,
                    items,
                    file,
                    module,
                    kids[1],
                    env,
                    depth + 1,
                    budget,
                    &mut ptr_ty,
                )?)?;
                let ConstVal::Ref(data) = ptr else { return None };
                if ptr_ty.is_none() || world.tys.kind(ptr_ty) != K::Ptr {
                    return None;
                }
                let elem = world.tys.inner(ptr_ty);
                if !matches!(world.tys.kind(elem), K::U8 | K::I8) {
                    return None;
                }
                let len = ctfe_val(ctfe_expr(world, items, file, module, kids[2], env, depth + 1, budget)?)?;
                let len = usize::try_from(ctfe_as_int(world, &len)?).ok()?;
                budget.clone_from(&budget.checked_sub(u32::try_from(len).ok()?)?);
                let signed = world.tys.kind(elem) == K::I8;
                let byte = |bits: u8| ConstVal::Int(if signed { bits as i8 as i128 as u128 } else { u128::from(bits) });
                let convert = |v: &ConstVal| ctfe_as_int(world, v).map(|bits| byte(bits as u8));
                let bytes = match *data {
                    ConstVal::Array(elements) if len <= elements.len() => {
                        ConstVal::Array(elements[..len].iter().map(convert).collect::<Option<Vec<_>>>()?)
                    }
                    ConstVal::Repeat(value, count) if len <= count => ConstVal::Repeat(Box::new(convert(&value)?), len),
                    ConstVal::Bytes(bytes) if len <= bytes.len() => ConstVal::Array(bytes[..len].iter().copied().map(byte).collect()),
                    _ => return None,
                };
                let slice = world.tys.slice(elem);
                output.clone_from(&world.tys.reference(slice, false));
                return Some(CtfeCtrl::Val(ConstVal::Ref(Box::new(bytes))));
            }
            if kids.len() == 2 && is_str_from_utf8(world, items, module, &src, &segs) {
                let bytes = ctfe_val(ctfe_expr(world, items, file, module, kids[1], env, depth + 1, budget)?)?;
                return Some(CtfeCtrl::Val(ctfe_from_utf8(world, bytes, budget)?));
            }
            let receiver = const_receiver_for_path(world, items, file, module, cur_self, &src, path, env, depth + 1)?;
            let def = if segs.len() == 1
                && let Some(local) = ctfe_lookup(env, seg_name(&src, segs[0]))
            {
                let ConstVal::Struct(def, _) = local.value else { return None };
                let fn_node = world.def_node[def as usize];
                if items.const_fn_items.get(&(file, fn_node)) != Some(&def)
                    || src.kind(fn_node) != N::ItemFn
                    || src.tok(src.after_attrs(fn_node)) != T::KwConst
                    || world.name(def) != local.name
                {
                    return None;
                }
                def
            } else {
                block_struct(world, items, file, &src, path)
                    .or_else(|| resolve_const_path_def_in_file(world, items, file, module, receiver, &src, path, false))?
            };
            if world.kind(def) == DefKind::Variant {
                let parent = world.def_parent[def as usize];
                if parent != NONE {
                    world.load_adt(parent);
                }
            } else if world.kind(def) == DefKind::Struct {
                world.load_adt(def);
            }
            let mut args = Vec::with_capacity(kids.len() - 1);
            let mut writebacks = Vec::new();
            let sig = world.def_ty[def as usize];
            let is_fn = matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn);
            for (index, &arg) in kids[1..].iter().enumerate() {
                let borrow = src.kind(arg) == N::ExprRef && src.tok(src.lo(arg) + 1) == T::KwMut;
                let reborrow = is_fn && src.kind(arg) == N::ExprPath && ctfe_mut_parameter(world, items, def, index);
                if is_fn
                    && (borrow || reborrow)
                    && let Some((root, projections)) = ctfe_place(
                        world,
                        items,
                        file,
                        module,
                        if borrow { src.first_child(arg)? } else { arg },
                        env,
                        depth + 1,
                        budget,
                    )
                    && let Some(slot) = ctfe_lookup_mut(env, root)
                {
                    let value = std::mem::replace(ctfe_project_mut(world, slot, &projections, budget)?, ConstVal::Uninit);
                    args.push(if borrow { ConstVal::Ref(Box::new(value)) } else { value });
                    writebacks.push((index, root, projections, borrow));
                } else {
                    let expected = CTFE_EXPECTED_TY.with(|cell| cell.get());
                    let field_ty = if !is_fn
                        && !expected.is_none()
                        && world.tys.kind(expected) == K::Adt
                        && world.tys.a(expected) == def
                        && let Some(field) = world.def_fields[def as usize].get(index)
                    {
                        let args = world.tys.args_small(expected);
                        world.subst_ty(field.ty, &args)
                    } else {
                        Ty::NONE
                    };
                    let old_expected = CTFE_EXPECTED_TY.with(|cell| cell.replace(field_ty));
                    let value = ctfe_expr(world, items, file, module, arg, env, depth + 1, budget);
                    CTFE_EXPECTED_TY.with(|cell| cell.set(old_expected));
                    args.push(ctfe_val(value?)?);
                }
            }
            if is_fn {
                if !sig.is_none() && world.tys.kind(sig) == K::FnPtr {
                    output.clone_from(world.tys.args_of(sig).last()?);
                }
                let instance = segs.last().and_then(|&seg| seg_generic_args(&src, seg)).and_then(|ga| {
                    let types = src
                        .children(ga)
                        .into_iter()
                        .map(|node| ctfe_type_arg(world, items, file, module, node))
                        .collect::<Option<Vec<_>>>()?;
                    (types.len() == world.def_params[def as usize] as usize).then(|| world.tys.tuple(&types))
                });
                let saved = instance.map(|types| CTFE_INSTANCE.with(|cell| cell.replace((def, types))));
                let result = ctfe_call_fn(world, items, def, &mut args, receiver, depth + 1, budget);
                if let Some(previous) = saved {
                    CTFE_INSTANCE.with(|cell| cell.set(previous));
                }
                let result = result?;
                for (index, root, projections, borrow) in writebacks {
                    let slot = ctfe_project_mut(world, ctfe_lookup_mut(env, root)?, &projections, budget)?;
                    let value = args.get_mut(index)?;
                    let ConstVal::Ref(data) = value else { return None };
                    if borrow {
                        std::mem::swap(slot, data);
                    } else {
                        std::mem::swap(slot, value);
                    }
                }
                return Some(CtfeCtrl::Val(result));
            }
            if world.kind(def) == DefKind::Variant || (world.kind(def) == DefKind::Struct && world.def_ctor_fn.contains(def)) {
                return Some(CtfeCtrl::Val(ConstVal::Struct(def, args)));
            }
            None
        }
        N::ExprMac => {
            let name = src.text(src.lo(node));
            if matches!(
                name,
                "assert" | "debug_assert" | "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne"
            ) {
                Some(CtfeCtrl::Val(ConstVal::Tuple(Vec::new())))
            } else {
                None
            }
        }
        N::ExprPath | N::TyPath => {
            let Some(path) = src.children(node).first().copied() else {
                let name = src.ident(src.lo(node));
                if let Some(binding) = ctfe_lookup(env, name) {
                    *output = binding.ty;
                    return Some(CtfeCtrl::Val(binding.value.clone()));
                }
                let v = eval_const_with_self(world, items, file, module, Ty::NONE, node, depth + 1)?;
                return Some(CtfeCtrl::Val(v));
            };
            let segs = segments(&src, path);
            if segs.len() == 1
                && let Some(binding) = ctfe_lookup(env, seg_name(&src, segs[0]))
            {
                *output = binding.ty;
                return Some(CtfeCtrl::Val(binding.value.clone()));
            }
            if segs.len() == 2
                && let Some(kind) = K::from_prim_name(seg_name(&src, segs[0]))
                && let Some((ty, value)) = prim_assoc_const(kind, seg_name(&src, segs[1]))
            {
                *output = ty;
                return Some(CtfeCtrl::Val(value));
            }
            if let &[receiver, item] = segs.as_slice()
                && let (instance, subst) = CTFE_INSTANCE.with(|cell| cell.get())
                && instance != NONE
                && world.kind(instance) == DefKind::AssocConst
                && items.def_file.get(&instance) == Some(&file)
                && let body = world.def_node[instance as usize]
                && (src.ast.first_descendant(body)..=body).contains(&node)
                && let owner = world.def_parent[instance as usize]
                && let Some(index) = items
                    .params
                    .get(&owner)
                    .and_then(|params| params.iter().position(|&sym| world.syms.str(sym) == seg_name(&src, receiver)))
                && let args = world.tys.args_small(subst)
                && let Some((target, impl_args)) = projected_const(world, owner, index, &args, seg_name(&src, item))
            {
                let ty = world.ext_def_ty(target);
                if ty.is_none() {
                    return None;
                }
                let value = world
                    .const_values
                    .get(&target)
                    .cloned()
                    .or_else(|| world.ext_const_val(target))
                    .or_else(|| ctfe_const_instance(world, items, target, &impl_args, depth + 1, budget))?;
                output.clone_from(&world.subst_ty(ty, &impl_args));
                return Some(CtfeCtrl::Val(value));
            }
            let cur_self = CTFE_SELF_TY.with(|c| c.get());
            let receiver = const_receiver_for_path(world, items, file, module, cur_self, &src, path, env, depth + 1)?;
            if !receiver.is_none() {
                let path_kids = src.children(path);
                let last_name = path_kids
                    .last()
                    .copied()
                    .filter(|&k| src.kind(k) == N::PathSeg)
                    .map(|s| seg_name(&src, s))
                    .or_else(|| segs.last().map(|&s| seg_name(&src, s)));
                if let Some(lname) = last_name
                    && let Some((ty, value)) = scalar_assoc_const(world, receiver, lname)
                {
                    *output = ty;
                    return Some(CtfeCtrl::Val(value));
                }
            }
            if let Some(def) = resolve_const_path_def_in_file(world, items, file, module, receiver, &src, path, false)
                && world.kind(def) == DefKind::AssocConst
            {
                if !const_def_is_generic(world, items, def)
                    && let Some(v) = world.const_values.get(&def).cloned()
                {
                    if matches!(v, ConstVal::Int(_) | ConstVal::Float(_)) {
                        *output = world.def_ty[def as usize];
                    }
                    return Some(CtfeCtrl::Val(v));
                }
                if let Some(v) = ctfe_eval_assoc_const(world, items, def, receiver, depth + 1, budget) {
                    if matches!(v, ConstVal::Int(_) | ConstVal::Float(_)) {
                        *output = world.def_ty[def as usize];
                    }
                    return Some(CtfeCtrl::Val(v));
                }
            }
            let v = eval_const_with_self(world, items, file, module, receiver, node, depth + 1)?;
            if let Some(def) = resolve_const_path_def_in_file(world, items, file, module, receiver, &src, path, false)
                && matches!(world.kind(def), DefKind::Const | DefKind::AssocConst | DefKind::Static)
            {
                output.clone_from(&world.ext_def_ty(def));
            } else if output.is_none()
                && let Some(ty) = const_value_path_ty(world, items, file, module, receiver, &src, path, env, depth + 1)
            {
                *output = ty;
            }
            Some(CtfeCtrl::Val(v))
        }
        _ => None,
    }
}

fn lower_fields(world: &mut World, cx: &TyCx, src: &Src, node: u32) -> R<Vec<Field>> {
    let mut fields = Vec::new();
    for child in src.children(node) {
        if matches!(src.kind(child), N::NamedField | N::TupleField) && cfg_off(src, cx.items.cfg_for(cx.file), child) {
            continue;
        }
        match src.kind(child) {
            N::NamedField => {
                let token = src.first_ident(child).ok_or(Error::Unsupported("field name", child))?;
                let name = world.syms.intern(src.ident(token));
                let ty_node = *src.children(child).last().expect("field type");
                let ty = cx.lower_ty(world, ty_node)?;
                fields.push(Field { name, ty, def: NONE });
            }
            N::TupleField => {
                let name = world.syms.intern(&fields.len().to_string());
                let ty_node = *src.children(child).last().expect("field type");
                let ty = cx.lower_ty(world, ty_node)?;
                fields.push(Field { name, ty, def: NONE });
            }
            _ => {}
        }
    }
    Ok(fields)
}

fn implicit_type_param(world: &mut World, owner: u32) -> Ty {
    let index = world.def_params[owner as usize];
    world.def_params[owner as usize] = index + 1;
    if let Some(kinds) = std::sync::Arc::make_mut(&mut world.def_param_kinds).get_mut(&owner) {
        kinds.push(nanorust_export::schema::PARAM_TYPE);
        let start = world.ext.param_kinds_pool.len() as u32;
        world.ext.param_kinds_pool.extend_from_slice(kinds);
        world.ext.param_kinds_ranges.insert(owner, (start, kinds.len() as u16));
    }
    world.tys.param(index)
}

fn fill_trait_defaults(world: &mut World, items: &Items, trait_def: u32, receiver: Ty, args: &mut Vec<Ty>) {
    let count = world.def_params[trait_def as usize] as usize;
    if receiver.is_none() || args.len() + 1 >= count {
        return;
    }
    let mut prefix = vec![receiver];
    prefix.extend_from_slice(args);
    while prefix.len() < count {
        let Some(default) =
            local_param_default(world, items, trait_def, prefix.len()).or_else(|| world.param_default(trait_def, prefix.len()))
        else {
            break;
        };
        let value = world.subst_ty(default, &prefix);
        prefix.push(value);
        args.push(value);
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_trait_bound_args(
    world: &mut World,
    cx: &TyCx,
    src: &Src,
    last_seg: u32,
    self_ty: Ty,
    trait_def: u32,
    extra_bounds: &mut Vec<(Ty, u32, Vec<Ty>)>,
    proj: &mut Vec<(Ty, u32, u32, Ty)>,
    allow_apit: bool,
) -> R<Vec<Ty>> {
    let mut args = Vec::new();
    if let Some(generic) = seg_generic_args(src, last_seg) {
        for arg in src.children(generic) {
            if src.kind(arg) == N::ConstArg {
                if let Some(cty) = cx.lower_const_arg(world, arg) {
                    args.push(cty);
                } else {
                    return unsupported("trait generic argument kind", arg);
                }
            } else if src.kind(arg).category() == nanorust_syntax::Category::Ty {
                let lowered_res = if allow_apit {
                    let mut pos = TyPosition::Parameter {
                        bounds: extra_bounds,
                        projections: proj,
                    };
                    cx.lower_ty_inner(world, arg, &mut pos)
                } else {
                    cx.lower_ty(world, arg)
                };
                let lowered = match lowered_res {
                    Ok(t) => t,
                    Err(err) => match cx.lower_const_arg(world, arg) {
                        Some(cty) => cty,
                        None => return Err(err),
                    },
                };
                args.push(lowered);
            } else if src.kind(arg) == N::Lifetime {
                args.push(Tys::REGION);
            } else if src.kind(arg) == N::Constraint
                && src.has_token(arg, T::Eq, 8)
                && let Some(tok) = src.first_ident(arg)
                && let Some(ty_node) = src
                    .children(arg)
                    .into_iter()
                    .rev()
                    .find(|c| src.kind(*c).category() == nanorust_syntax::Category::Ty)
            {
                let sym = world.syms.intern(src.ident(tok));
                let eq_ty = if allow_apit {
                    let mut pos = TyPosition::Parameter {
                        bounds: extra_bounds,
                        projections: proj,
                    };
                    cx.lower_ty_inner(world, ty_node, &mut pos)?
                } else {
                    cx.lower_ty(world, ty_node)?
                };
                let name = src.ident(tok);
                let mut owner = None;
                if world.trait_assoc_ty(trait_def, name).is_none() {
                    for (parent, _) in world.supertraits(trait_def, &[]) {
                        if world.trait_assoc_ty(parent, name).is_some() {
                            if owner.is_some_and(|other| other != parent) {
                                return unsupported("ambiguous associated type binding", arg);
                            }
                            owner = Some(parent);
                        }
                    }
                }
                proj.push((self_ty, owner.unwrap_or(trait_def), sym, eq_ty));
            } else if src.kind(arg) == N::Constraint
                && !self_ty.is_none()
                && let Some(tok) = src.first_ident(arg)
            {
                let assoc_name = src.ident(tok);
                if let Some(assoc_def) = world.trait_assoc_ty(trait_def, assoc_name) {
                    let alias_ty = intern_assoc_alias_with_args(world, assoc_def, self_ty, &args);
                    for bchild in src.children(arg) {
                        if src.kind(bchild) == N::TraitBound
                            && src.tok(src.lo(bchild)) != T::Question
                            && let Some(bpath) = src.children(bchild).into_iter().find(|c| src.kind(*c) == N::Path)
                            && let Some((b_trait, b_last)) = resolve_bound_trait(world, cx, src, bpath)
                        {
                            let b_args = lower_trait_bound_args(world, cx, src, b_last, alias_ty, b_trait, extra_bounds, proj, allow_apit)?;
                            extra_bounds.push((alias_ty, b_trait, b_args));
                        }
                    }
                }
            }
        }
    } else if let Some(paren) = src.children(last_seg).into_iter().find(|c| src.kind(*c) == N::ParenArgs) {
        let mut inputs = Vec::new();
        let mut output = Tys::UNIT;
        for child in src.children(paren) {
            if src.kind(child).category() == nanorust_syntax::Category::Ty {
                inputs.push(cx.lower_ty(world, child)?);
            } else if src.kind(child) == N::RetTy
                && let Some(ret_node) = src.children(child).first().copied()
            {
                output = if allow_apit {
                    let mut pos = TyPosition::Parameter {
                        bounds: extra_bounds,
                        projections: proj,
                    };
                    cx.lower_ty_inner(world, ret_node, &mut pos)?
                } else {
                    cx.lower_ty(world, ret_node)?
                };
            }
        }
        args.push(world.tys.tuple(&inputs));
        if allow_apit && matches!(world.name(trait_def), "AsyncFn" | "AsyncFnMut" | "AsyncFnOnce") {
            let future_trait = world
                .prelude_def("Future", true)
                .ok_or(Error::Unsupported("async callable without Future", paren))?;
            let future = implicit_type_param(world, cx.owner);
            let output_sym = world.syms.intern("Output");
            extra_bounds.push((future, future_trait, Vec::new()));
            proj.push((future, future_trait, output_sym, output));
            output = future;
        }
        args.push(output);
    }
    fill_trait_defaults(world, cx.items, trait_def, self_ty, &mut args);
    Ok(args)
}

fn resolve_bound_trait(world: &mut World, cx: &TyCx, src: &Src, path: u32) -> Option<(u32, u32)> {
    if let Some((PathRes::Def(trait_def), segs)) = cx.resolve_path(world, path)
        && world.kind(trait_def) == DefKind::Trait
    {
        return Some((trait_def, *segs.last().expect("segment")));
    }
    let segs = segments(src, path);
    let last = *segs.last()?;
    let name = seg_name(src, last);
    if matches!(name, "Fn" | "FnMut" | "FnOnce") {
        if let Some(def) = world
            .path_def(&format!("core::ops::function::{name}"))
            .or_else(|| world.path_def(name))
        {
            return Some((def, last));
        }
        let sym = world.syms.intern(name);
        let def = world.add_def(DefKind::Trait, sym, 0, NONE);
        return Some((def, last));
    }
    None
}

fn collect_bounds(world: &mut World, items: &Items, def: u32, file: u32) -> R<()> {
    let node = world.def_node[def as usize];
    let src = items.files[file as usize].src();
    if !matches!(world.kind(def), DefKind::Trait | DefKind::AssocTy)
        && !src
            .children(node)
            .iter()
            .any(|&child| matches!(src.kind(child), N::Generics | N::WhereClause))
    {
        return Ok(());
    }
    let params = items.params.get(&def).cloned().unwrap_or_default();
    let parent_is_trait = world.def_parent[def as usize] != NONE && world.kind(world.def_parent[def as usize]) == DefKind::Trait;
    let self_ty = if world.kind(def) == DefKind::Trait || parent_is_trait {
        world.tys.param(0)
    } else {
        world
            .impl_self
            .get(&def)
            .copied()
            .or_else(|| {
                let parent = world.def_parent[def as usize];
                if parent != NONE {
                    world.impl_self.get(&parent).copied()
                } else {
                    None
                }
            })
            .unwrap_or(Ty::NONE)
    };
    let body_scope = items.body_scopes.get(&def).map(Vec::as_slice).unwrap_or(&[]);
    let cx = TyCx {
        items,
        module: module_of(world, def),
        self_ty,
        params: params.clone(),
        file,
        body_scope,
        owner: def,
    };
    let bound_subject = if parent_is_trait && world.kind(def) == DefKind::AssocTy {
        assoc_projection(world, def, self_ty, def)
    } else {
        self_ty
    };
    let mut relaxed_sized: Vec<u32> = Vec::new();
    let mut add = |world: &mut World, ty: Ty, bound: u32| -> R<()> {
        let Some(path) = src.children(bound).into_iter().find(|child| src.kind(*child) == N::Path) else {
            return Ok(());
        };
        if (src.lo(bound)..src.lo(path)).any(|tok| src.tok(tok) == T::Question) {
            if world.tys.kind(ty) == K::Param {
                relaxed_sized.push(world.tys.a(ty));
            }
            return Ok(());
        }
        let Some((trait_def, last_seg)) = resolve_bound_trait(world, &cx, &src, path) else {
            return Ok(());
        };
        if world.tys.kind(ty) == K::Param && matches!(world.name(trait_def), "MetaSized" | "PointeeSized") {
            relaxed_sized.push(world.tys.a(ty));
        }
        let mut local_proj = Vec::new();
        let mut local_extra_bounds = Vec::new();
        let args = lower_trait_bound_args(
            world,
            &cx,
            &src,
            last_seg,
            ty,
            trait_def,
            &mut local_extra_bounds,
            &mut local_proj,
            false,
        )?;
        let entry = std::sync::Arc::make_mut(&mut world.bounds).entry(def).or_default();
        let bound_item = (ty, trait_def, args.clone());
        if !entry.contains(&bound_item) {
            entry.push(bound_item);
        }
        for extra in local_extra_bounds {
            if !entry.contains(&extra) {
                entry.push(extra);
            }
        }
        if !local_proj.is_empty() {
            let pentry = std::sync::Arc::make_mut(&mut world.proj_bounds).entry(def).or_default();
            for p in &local_proj {
                if !pentry.contains(p) {
                    pentry.push(*p);
                }
            }
        }
        if !matches!(world.kind(def), DefKind::Trait | DefKind::AssocTy) {
            propagate_trait_assoc_bounds(world, def, ty, trait_def, &args);
        }
        Ok(())
    };
    for child in src.children(node) {
        match src.kind(child) {
            N::Generics => {
                for param in src.children(child) {
                    if src.kind(param) != N::TypeParam {
                        continue;
                    }
                    let name = world.syms.intern(src.ident(src.lo(param)));
                    let Some(index) = params.iter().position(|p| *p == name) else {
                        continue;
                    };
                    let ty = world.tys.param(index as u32);
                    for bound in src.children(param) {
                        if src.kind(bound) == N::TraitBound {
                            add(world, ty, bound)?;
                        }
                    }
                }
            }
            N::WhereClause => {
                let mut predicates = Vec::new();
                for pred in src.children(child) {
                    let parts = src.children(pred);
                    let Some(index) = parts.iter().position(|&p| src.kind(p).category() == nanorust_syntax::Category::Ty) else {
                        continue;
                    };
                    let subject = parts[index];
                    let direct = src.hi(subject) == src.lo(subject) + 1
                        && src.tok(src.lo(subject)) == T::Ident
                        && world
                            .syms
                            .get(src.ident(src.lo(subject)))
                            .is_some_and(|name| params.contains(&name));
                    predicates.push((!direct, subject, parts, index));
                }
                predicates.sort_by_key(|p| p.0);
                for (_, subject, parts, index) in predicates {
                    let Ok(ty) = cx.lower_ty(world, subject) else { continue };
                    for &bound in &parts[index + 1..] {
                        if src.kind(bound) == N::TraitBound {
                            let _ = add(world, ty, bound);
                        }
                    }
                }
            }
            N::TraitBound if matches!(world.kind(def), DefKind::Trait | DefKind::AssocTy) => {
                add(world, bound_subject, child)?;
            }
            _ => {}
        }
    }
    if !relaxed_sized.is_empty() {
        std::sync::Arc::make_mut(&mut world.relaxed_sized).extend(relaxed_sized.iter().map(|&index| (def, index)));
    }
    if world.kind(def) == DefKind::Impl
        && !self_ty.is_none()
        && world.tys.kind(self_ty) == K::Param
        && !relaxed_sized.contains(&world.tys.a(self_ty))
        && let Some(sized_def) = world.lang_def("sized")
    {
        let entry = std::sync::Arc::make_mut(&mut world.bounds).entry(def).or_default();
        if !entry.iter().any(|(bt, td, _)| *bt == self_ty && *td == sized_def) {
            entry.push((self_ty, sized_def, Vec::new()));
        }
    }
    if world.kind(def) == DefKind::Trait {
        let self_param = world.tys.param(0);
        std::sync::Arc::make_mut(&mut world.bounds)
            .entry(def)
            .or_default()
            .push((self_param, def, Vec::new()));
    }
    Ok(())
}

fn assoc_projection(world: &mut World, assoc_def: u32, self_ty: Ty, owner: u32) -> Ty {
    let count = world.def_params[owner as usize];
    let kinds = world.def_param_kinds.get(&owner);
    let mut args = Vec::with_capacity(count as usize);
    args.push(self_ty);
    for i in 1..count {
        args.push(
            if kinds.is_some_and(|ks| ks[i as usize] == nanorust_export::schema::PARAM_LIFETIME) {
                Tys::REGION
            } else {
                world.tys.param(i)
            },
        );
    }
    world.tys.intern(K::Alias, assoc_def, 0, &args)
}

fn apply_assoc_args(world: &mut World, alias: Ty, args: &[Ty]) -> Ty {
    if args.is_empty() || world.tys.kind(alias) != K::Alias {
        return alias;
    }
    let mut prefix = world.tys.args_of(alias).to_vec();
    prefix.extend_from_slice(args);
    world.tys.intern(K::Alias, world.tys.a(alias), 0, &prefix)
}

fn intern_assoc_alias_with_args(world: &mut World, assoc_def: u32, self_ty: Ty, trait_args: &[Ty]) -> Ty {
    if trait_args.is_empty() {
        return intern_assoc_alias(world, assoc_def, self_ty);
    }
    let parent = world.def_parent[assoc_def as usize];
    if parent != NONE && world.kind(parent) == DefKind::Trait {
        let total = world.def_params[parent as usize] as usize;
        if let Some(kinds) = world.param_kinds(parent)
            && kinds.len() == total
            && total > 1
        {
            let mut args = Vec::with_capacity(total);
            args.push(self_ty);
            let mut ti = 0usize;
            for &k in &kinds[1..] {
                if k == nanorust_export::schema::PARAM_LIFETIME {
                    if trait_args.get(ti).copied() == Some(Tys::REGION) {
                        ti += 1;
                    }
                    args.push(Tys::REGION);
                } else {
                    while trait_args.get(ti).copied() == Some(Tys::REGION) {
                        ti += 1;
                    }
                    if let Some(&ty) = trait_args.get(ti) {
                        args.push(ty);
                        ti += 1;
                    }
                }
            }
            if args.len() == total {
                return world.tys.intern(K::Alias, assoc_def, 0, &args);
            }
        }
    }
    let mut args = Vec::with_capacity(1 + trait_args.len());
    args.push(self_ty);
    args.extend_from_slice(trait_args);
    world.tys.intern(K::Alias, assoc_def, 0, &args)
}

fn intern_assoc_alias(world: &mut World, assoc_def: u32, self_ty: Ty) -> Ty {
    let parent = world.def_parent[assoc_def as usize];
    if parent != NONE && world.kind(parent) == DefKind::Trait {
        let total = world.def_params[parent as usize] as usize;
        if total > 1 {
            let kinds = world.param_kinds(parent);
            let all_extra_lt = kinds
                .as_ref()
                .is_some_and(|ks| ks.len() == total && ks[1..].iter().all(|&k| k == nanorust_export::schema::PARAM_LIFETIME));
            if all_extra_lt {
                let mut args = Vec::with_capacity(total);
                args.push(self_ty);
                args.resize(total, Tys::REGION);
                return world.tys.intern(K::Alias, assoc_def, 0, &args);
            }
        }
    }
    world.tys.intern(K::Alias, assoc_def, 0, &[self_ty])
}

fn propagate_trait_assoc_bounds(world: &mut World, def: u32, self_ty: Ty, trait_def: u32, trait_args: &[Ty]) {
    let assoc_defs: Vec<u32> = world
        .trait_items
        .iter()
        .filter_map(|(&(td, _), &mdef)| (td == trait_def && world.kind(mdef) == DefKind::AssocTy).then_some(mdef))
        .collect();
    let mut subst = Vec::with_capacity(1 + trait_args.len());
    subst.push(self_ty);
    subst.extend_from_slice(trait_args);
    let mut add_bounds: Vec<(Ty, u32, Vec<Ty>)> = Vec::new();
    let mut add_projs: Vec<(Ty, u32, u32, Ty)> = Vec::new();
    if let Some(bounds) = world.bounds.get(&trait_def).cloned() {
        for (subject, bound, args) in bounds {
            if world.tys.kind(subject) == K::Alias && world.tys.args_of(subject).first().copied() == Some(world.tys.param(0)) {
                let alias = world.tys.subst(subject, &subst);
                let args = args.into_iter().map(|arg| world.tys.subst(arg, &subst)).collect();
                add_bounds.push((alias, bound, args));
            }
        }
    }
    for assoc_def in assoc_defs {
        if world.def_params[assoc_def as usize] > world.def_params[trait_def as usize] {
            continue;
        }
        let alias_ty = intern_assoc_alias_with_args(world, assoc_def, self_ty, trait_args);
        if let Some(blist) = world.bounds.get(&assoc_def).cloned() {
            for (_, b_trait, b_args) in blist {
                let sub_args: Vec<Ty> = b_args.iter().map(|&a| world.subst_ty(a, &subst)).collect();
                add_bounds.push((alias_ty, b_trait, sub_args));
            }
        }
        if let Some(plist) = world.proj_bounds.get(&assoc_def).cloned() {
            for (_, b_trait, b_sym, eq_ty) in plist {
                let sub_eq = world.subst_ty(eq_ty, &subst);
                add_projs.push((alias_ty, b_trait, b_sym, sub_eq));
            }
        }
    }
    if !add_bounds.is_empty() {
        std::sync::Arc::make_mut(&mut world.bounds)
            .entry(def)
            .or_default()
            .extend(add_bounds);
    }
    if !add_projs.is_empty() {
        std::sync::Arc::make_mut(&mut world.proj_bounds)
            .entry(def)
            .or_default()
            .extend(add_projs);
    }
}

pub fn eval_ext_std_const(world: &World, def: u32) -> Option<ConstVal> {
    let p = world.path_small(def);
    match p.as_str() {
        "std::env::consts::OS" => Some(ConstVal::Str(std::env::consts::OS.to_string())),
        "std::env::consts::ARCH" => Some(ConstVal::Str(std::env::consts::ARCH.to_string())),
        "std::env::consts::FAMILY" => Some(ConstVal::Str(std::env::consts::FAMILY.to_string())),
        "std::env::consts::DLL_PREFIX" => Some(ConstVal::Str(std::env::consts::DLL_PREFIX.to_string())),
        "std::env::consts::DLL_SUFFIX" => Some(ConstVal::Str(std::env::consts::DLL_SUFFIX.to_string())),
        "std::env::consts::DLL_EXTENSION" => Some(ConstVal::Str(std::env::consts::DLL_EXTENSION.to_string())),
        "std::env::consts::EXE_SUFFIX" => Some(ConstVal::Str(std::env::consts::EXE_SUFFIX.to_string())),
        "std::env::consts::EXE_EXTENSION" => Some(ConstVal::Str(std::env::consts::EXE_EXTENSION.to_string())),
        "std::sync::once::ONCE_INIT" | "std::sync::ONCE_INIT" => Some(ConstVal::StdInit(StdInitKind::Once)),
        "core::f64::consts::PI" => Some(ConstVal::Float(std::f64::consts::PI.to_bits())),
        "core::f64::consts::TAU" => Some(ConstVal::Float(std::f64::consts::TAU.to_bits())),
        "core::f64::consts::FRAC_PI_2" => Some(ConstVal::Float(std::f64::consts::FRAC_PI_2.to_bits())),
        "core::f64::consts::FRAC_PI_3" => Some(ConstVal::Float(std::f64::consts::FRAC_PI_3.to_bits())),
        "core::f64::consts::FRAC_PI_4" => Some(ConstVal::Float(std::f64::consts::FRAC_PI_4.to_bits())),
        "core::f64::consts::FRAC_PI_6" => Some(ConstVal::Float(std::f64::consts::FRAC_PI_6.to_bits())),
        "core::f64::consts::FRAC_PI_8" => Some(ConstVal::Float(std::f64::consts::FRAC_PI_8.to_bits())),
        "core::f64::consts::FRAC_1_PI" => Some(ConstVal::Float(std::f64::consts::FRAC_1_PI.to_bits())),
        "core::f64::consts::FRAC_2_PI" => Some(ConstVal::Float(std::f64::consts::FRAC_2_PI.to_bits())),
        "core::f64::consts::FRAC_2_SQRT_PI" => Some(ConstVal::Float(std::f64::consts::FRAC_2_SQRT_PI.to_bits())),
        "core::f64::consts::SQRT_2" => Some(ConstVal::Float(std::f64::consts::SQRT_2.to_bits())),
        "core::f64::consts::FRAC_1_SQRT_2" => Some(ConstVal::Float(std::f64::consts::FRAC_1_SQRT_2.to_bits())),
        "core::f64::consts::E" => Some(ConstVal::Float(std::f64::consts::E.to_bits())),
        "core::f64::consts::LOG2_E" => Some(ConstVal::Float(std::f64::consts::LOG2_E.to_bits())),
        "core::f64::consts::LOG2_10" => Some(ConstVal::Float(std::f64::consts::LOG2_10.to_bits())),
        "core::f64::consts::LOG10_E" => Some(ConstVal::Float(std::f64::consts::LOG10_E.to_bits())),
        "core::f64::consts::LOG10_2" => Some(ConstVal::Float(std::f64::consts::LOG10_2.to_bits())),
        "core::f64::consts::LN_2" => Some(ConstVal::Float(std::f64::consts::LN_2.to_bits())),
        "core::f64::consts::LN_10" => Some(ConstVal::Float(std::f64::consts::LN_10.to_bits())),
        "core::f32::consts::PI" => Some(ConstVal::Float((std::f32::consts::PI as f64).to_bits())),
        "core::f32::consts::TAU" => Some(ConstVal::Float((std::f32::consts::TAU as f64).to_bits())),
        "core::f32::consts::FRAC_PI_2" => Some(ConstVal::Float((std::f32::consts::FRAC_PI_2 as f64).to_bits())),
        "core::f32::consts::FRAC_PI_3" => Some(ConstVal::Float((std::f32::consts::FRAC_PI_3 as f64).to_bits())),
        "core::f32::consts::FRAC_PI_4" => Some(ConstVal::Float((std::f32::consts::FRAC_PI_4 as f64).to_bits())),
        "core::f32::consts::FRAC_PI_6" => Some(ConstVal::Float((std::f32::consts::FRAC_PI_6 as f64).to_bits())),
        "core::f32::consts::FRAC_PI_8" => Some(ConstVal::Float((std::f32::consts::FRAC_PI_8 as f64).to_bits())),
        "core::f32::consts::FRAC_1_PI" => Some(ConstVal::Float((std::f32::consts::FRAC_1_PI as f64).to_bits())),
        "core::f32::consts::FRAC_2_PI" => Some(ConstVal::Float((std::f32::consts::FRAC_2_PI as f64).to_bits())),
        "core::f32::consts::FRAC_2_SQRT_PI" => Some(ConstVal::Float((std::f32::consts::FRAC_2_SQRT_PI as f64).to_bits())),
        "core::f32::consts::SQRT_2" => Some(ConstVal::Float((std::f32::consts::SQRT_2 as f64).to_bits())),
        "core::f32::consts::FRAC_1_SQRT_2" => Some(ConstVal::Float((std::f32::consts::FRAC_1_SQRT_2 as f64).to_bits())),
        "core::f32::consts::E" => Some(ConstVal::Float((std::f32::consts::E as f64).to_bits())),
        "core::f32::consts::LOG2_E" => Some(ConstVal::Float((std::f32::consts::LOG2_E as f64).to_bits())),
        "core::f32::consts::LOG2_10" => Some(ConstVal::Float((std::f32::consts::LOG2_10 as f64).to_bits())),
        "core::f32::consts::LOG10_E" => Some(ConstVal::Float((std::f32::consts::LOG10_E as f64).to_bits())),
        "core::f32::consts::LOG10_2" => Some(ConstVal::Float((std::f32::consts::LOG10_2 as f64).to_bits())),
        "core::f32::consts::LN_2" => Some(ConstVal::Float((std::f32::consts::LN_2 as f64).to_bits())),
        "core::f32::consts::LN_10" => Some(ConstVal::Float((std::f32::consts::LN_10 as f64).to_bits())),
        _ if p.starts_with("libc::") => {
            let leaf = p.rsplit("::").next().unwrap_or("");
            let v: Option<i64> = match leaf {
                "MADV_NORMAL" | "PROT_NONE" => Some(0),
                "MADV_RANDOM" | "PROT_READ" | "MAP_SHARED" => Some(1),
                "MADV_SEQUENTIAL" | "PROT_WRITE" | "MAP_PRIVATE" => Some(2),
                "MADV_WILLNEED" => Some(3),
                "MADV_DONTNEED" | "PROT_EXEC" => Some(4),
                "MADV_FREE" => Some(8),
                "MADV_REMOVE" => Some(9),
                "MADV_DONTFORK" => Some(10),
                "MADV_DOFORK" => Some(11),
                "MADV_MERGEABLE" => Some(12),
                "MADV_UNMERGEABLE" => Some(13),
                "MADV_HUGEPAGE" => Some(14),
                "MADV_NOHUGEPAGE" => Some(15),
                "MADV_DONTDUMP" => Some(16),
                "MADV_DODUMP" => Some(17),
                "MADV_WIPEONFORK" => Some(18),
                "MADV_KEEPONFORK" => Some(19),
                "MADV_COLD" => Some(20),
                "MADV_PAGEOUT" => Some(21),
                "MADV_POPULATE_READ" => Some(22),
                "MADV_POPULATE_WRITE" => Some(23),
                "MADV_DONTNEED_LOCKED" => Some(24),
                "MADV_COLLAPSE" => Some(25),
                "MADV_HWPOISON" => Some(100),
                "MADV_SOFT_OFFLINE" => Some(101),
                "MAP_ANONYMOUS" | "MAP_ANON" => Some(0x20),
                "MAP_NORESERVE" => Some(0x04000),
                "MAP_POPULATE" => Some(0x08000),
                "MAP_STACK" => Some(0x020000),
                "MAP_HUGETLB" => Some(0x040000),
                "MAP_HUGE_SHIFT" | "HUGETLB_FLAG_ENCODE_SHIFT" => Some(26),
                "MAP_HUGE_MASK" | "HUGETLB_FLAG_ENCODE_MASK" => Some(0x3f),
                _ => None,
            };
            v.map(|n| ConstVal::Int(n as u128))
        }
        _ => None,
    }
}

fn enum_repr_attr(src: &Src, node: u32) -> Option<(crate::world::Prim, bool)> {
    use crate::world::Prim;
    for child in src.children(node) {
        if src.kind(child) != N::Attr {
            continue;
        }
        let lo = src.lo(child);
        let hi = src.hi(child);
        let Some(at) = (lo..hi).find(|&t| src.tok(t) == T::Ident) else {
            continue;
        };
        if src.text(at) != "repr" || at + 1 >= hi || src.tok(at + 1) != T::OpenParen {
            continue;
        }
        let Some(close) = matching(src, at + 1, hi) else { continue };
        for t in (at + 2)..close {
            if src.tok(t) == T::Ident {
                let res = match src.text(t) {
                    "u8" => Some((Prim::I8, false)),
                    "i8" => Some((Prim::I8, true)),
                    "u16" => Some((Prim::I16, false)),
                    "i16" => Some((Prim::I16, true)),
                    "u32" => Some((Prim::I32, false)),
                    "i32" => Some((Prim::I32, true)),
                    "u64" | "usize" => Some((Prim::I64, false)),
                    "i64" | "isize" => Some((Prim::I64, true)),
                    "u128" => Some((Prim::I128, false)),
                    "i128" => Some((Prim::I128, true)),
                    _ => None,
                };
                if res.is_some() {
                    return res;
                }
            }
        }
    }
    None
}

fn ext_ty_matches(world: &World, ast_ty: Ty, ext_ty: Ty) -> bool {
    let ak = world.tys.kind(ast_ty);
    let ek = world.tys.kind(ext_ty);
    if (ak == K::Param || ak == K::Region) && (ek == K::Param || ek == K::Region) {
        return true;
    }
    if ak != ek {
        return false;
    }
    match ak {
        K::Adt => {
            if world.tys.a(ast_ty) != world.tys.a(ext_ty) {
                return false;
            }
            let aa = world.tys.args_of(ast_ty);
            let ea = world.tys.args_of(ext_ty);
            let mut ai = 0usize;
            for &et in ea {
                let ek_i = world.tys.kind(et);
                if ai < aa.len() && ext_ty_matches(world, aa[ai], et) {
                    ai += 1;
                } else if ek_i == K::Param {
                    continue;
                } else {
                    return false;
                }
            }
            ai == aa.len()
        }
        K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice => ext_ty_matches(world, world.tys.inner(ast_ty), world.tys.inner(ext_ty)),
        K::Tuple => {
            let aa = world.tys.args_of(ast_ty);
            let ea = world.tys.args_of(ext_ty);
            aa.len() == ea.len() && aa.iter().zip(ea.iter()).all(|(&a, &e)| ext_ty_matches(world, a, e))
        }
        K::Array => world.tys.b(ast_ty) == world.tys.b(ext_ty) && ext_ty_matches(world, world.tys.inner(ast_ty), world.tys.inner(ext_ty)),
        _ => true,
    }
}

#[allow(clippy::too_many_arguments)]
fn bridge_ext_mod(
    world: &mut World,
    items: &mut Items,
    file: u32,
    root: u32,
    module: u32,
    inline_mods: &[String],
    dep_files: &mut std::collections::BTreeMap<std::path::PathBuf, SourceFile>,
    pending_impls: &mut Vec<(u32, u32, u32)>,
    pending_consts: &mut Vec<(u32, u32, u32, u32)>,
    pending_traits: &mut Vec<(u32, u32, u32)>,
) {
    let item_nodes = {
        let src = items.files[file as usize].src();
        src.children(root)
    };
    let mut deferred_mods: Vec<(u32, u32, String, String)> = Vec::new();
    for node in item_nodes {
        let (kind, name_token, src_path) = {
            let src = items.files[file as usize].src();
            let kind = src.kind(node);
            let keyword = match kind {
                N::ItemFn => Some(T::KwFn),
                N::ItemStruct => Some(T::KwStruct),
                N::ItemEnum => Some(T::KwEnum),
                N::ItemConst => Some(T::KwConst),
                N::ItemStatic => Some(T::KwStatic),
                N::ItemTrait => Some(T::KwTrait),
                N::ItemType => Some(T::KwType),
                N::ItemMod => Some(T::KwMod),
                _ => None,
            };
            let name = if kind == N::ItemUnion {
                union_name(&src, node)
            } else {
                keyword
                    .and_then(|keyword| src.keyword_ident(node, keyword))
                    .map(|token| src.ident(token).to_string())
            };
            (kind, name, items.files[file as usize].path.clone())
        };
        if cfg_off(&items.files[file as usize].src(), items.cfg_for(file), node) {
            continue;
        }
        match kind {
            N::ItemExternCrate => collect_extern_alias(world, items, file, node, module),
            N::ItemUse => {
                collect_use(world, items, file, node, module);
            }
            N::ItemStruct | N::ItemEnum | N::ItemUnion | N::ItemTrait | N::ItemType => {
                if let Some(ref name_str) = name_token {
                    let sym = world.syms.intern(name_str);
                    if let Some(ext_def) = world.ext_child(module, name_str, true) {
                        let _ = world.ext_param_syms(ext_def);
                        std::sync::Arc::make_mut(&mut world.types_ns).insert((module, sym), ext_def);
                        if matches!(kind, N::ItemStruct)
                            && let Some(val_def) = world.ext_child(module, name_str, false)
                        {
                            std::sync::Arc::make_mut(&mut world.values_ns).insert((module, sym), val_def);
                        }
                        if matches!(kind, N::ItemTrait) {
                            let src = items.files[file as usize].src();
                            for ch in src.children(node) {
                                if src.kind(ch) == N::ItemConst
                                    && let Some(tok) = src.keyword_ident(ch, T::KwConst)
                                    && let Some(item) = world.trait_assoc_const(ext_def, src.ident(tok))
                                    && world.def_node[item as usize] == NONE
                                {
                                    world.def_node[item as usize] = ch;
                                    items.def_file.insert(item, file);
                                    items.params.insert(item, world.ext_param_syms(item));
                                    let _ = world.ext_def_ty(item);
                                }
                            }
                            pending_traits.push((ext_def, file, node));
                            let trait_methods: Vec<(String, u32)> = {
                                let src = items.files[file as usize].src();
                                let mut out = Vec::new();
                                for ch in src.children(node) {
                                    if src.kind(ch) == N::ItemFn
                                        && src.children(ch).iter().any(|&c| src.kind(c) == N::Block)
                                        && let Some(tok) = src.keyword_ident(ch, T::KwFn)
                                    {
                                        out.push((src.ident(tok).to_string(), ch));
                                    }
                                }
                                out
                            };
                            for (mname, mnode) in trait_methods {
                                let msym = world.syms.intern(&mname);
                                if let Some(mdef) = world.trait_method_sym(ext_def, msym)
                                    && world.def_node[mdef as usize] == NONE
                                {
                                    world.def_node[mdef as usize] = mnode;
                                    items.def_file.insert(mdef, file);
                                    let params = world.ext_param_syms(mdef);
                                    items.params.insert(mdef, params);
                                    let _ = world.ext_def_ty(mdef);
                                    let _ = collect_bounds(world, items, mdef, file);
                                    collect_body_items(world, items, file, mnode, module, mdef);
                                }
                            }
                        }
                    }
                }
            }
            N::ItemConst | N::ItemStatic => {
                if let Some(ref name_str) = name_token {
                    let sym = world.syms.intern(name_str);
                    if let Some(ext_def) = world.ext_child(module, name_str, false) {
                        std::sync::Arc::make_mut(&mut world.values_ns).insert((module, sym), ext_def);
                        if world.def_node[ext_def as usize] == NONE {
                            world.def_node[ext_def as usize] = node;
                            items.def_file.insert(ext_def, file);
                            let _ = world.ext_def_ty(ext_def);
                            pending_consts.push((ext_def, file, module, node));
                        }
                    }
                }
            }
            N::ItemFn => {
                if let Some(ref name_str) = name_token {
                    let sym = world.syms.intern(name_str);
                    if let Some(ext_def) = world.ext_child(module, name_str, false) {
                        std::sync::Arc::make_mut(&mut world.values_ns).insert((module, sym), ext_def);
                        if world.def_node[ext_def as usize] == NONE {
                            world.def_node[ext_def as usize] = node;
                            items.def_file.insert(ext_def, file);
                            let params = world.ext_param_syms(ext_def);
                            items.params.insert(ext_def, params);
                            let _ = world.ext_def_ty(ext_def);
                            let _ = collect_bounds(world, items, ext_def, file);
                            collect_body_items(world, items, file, node, module, ext_def);
                            bridge_ext_detect_async(world, items, file, node, ext_def);
                        }
                    }
                }
            }
            N::ItemImpl => {
                pending_impls.push((file, module, node));
            }
            N::ItemMod => {
                if let Some(name_str) = name_token {
                    let sym = world.syms.intern(&name_str);
                    if let Some(sub_mod) = world.ext_child(module, &name_str, true) {
                        std::sync::Arc::make_mut(&mut world.types_ns).insert((module, sym), sub_mod);
                        deferred_mods.push((node, sub_mod, name_str, src_path));
                    }
                }
            }
            _ => {}
        }
    }
    for (node, sub_mod, name_str, src_path) in deferred_mods {
        let has_inline = {
            let src = items.files[file as usize].src();
            src.children(node).iter().any(|&c| {
                matches!(
                    src.kind(c),
                    N::ItemFn
                        | N::ItemStruct
                        | N::ItemEnum
                        | N::ItemUnion
                        | N::ItemConst
                        | N::ItemStatic
                        | N::ItemTrait
                        | N::ItemType
                        | N::ItemImpl
                        | N::ItemMod
                        | N::ItemUse
                )
            })
        };
        if has_inline {
            let mut nested = inline_mods.to_vec();
            nested.push(name_str.clone());
            bridge_ext_mod(
                world,
                items,
                file,
                node,
                sub_mod,
                &nested,
                dep_files,
                pending_impls,
                pending_consts,
                pending_traits,
            );
        } else {
            let parent_path = std::path::Path::new(&src_path);
            let loaded = parent_path.parent().and_then(|dir| {
                let stem = parent_path.file_stem()?.to_str()?;
                let mut base = if matches!(stem, "lib" | "main" | "mod") {
                    dir.to_path_buf()
                } else {
                    dir.join(stem)
                };
                for seg in inline_mods {
                    base = base.join(seg);
                }
                let candidates = [base.join(format!("{name_str}.rs")), base.join(&name_str).join("mod.rs")];
                for cand in candidates {
                    if let Some(sf) = dep_files.remove(&cand) {
                        return Some(sf);
                    }
                }
                None
            });
            if let Some(sf) = loaded {
                let child_root = sf.file.ast.root();
                let child_file = items.push_file(sf, String::new());
                if let Some(cfg) = items.file_cfg.get(&file).cloned() {
                    items.file_cfg.insert(child_file, cfg);
                }
                bridge_ext_mod(
                    world,
                    items,
                    child_file,
                    child_root,
                    sub_mod,
                    &[],
                    dep_files,
                    pending_impls,
                    pending_consts,
                    pending_traits,
                );
            }
        }
    }
}

pub fn bridge_ext_crate(
    world: &mut World,
    items: &mut Items,
    rec_id: u16,
    root_sf: SourceFile,
    mut dep_files: std::collections::BTreeMap<std::path::PathBuf, SourceFile>,
    cfg: Option<Vec<CfgEntry>>,
) {
    let Some(crate_def) = world.def_for_rec_def(rec_id, 0) else {
        return;
    };
    world.def_kind[crate_def as usize] = DefKind::Crate;
    let root_node = root_sf.file.ast.root();
    let root_file = items.push_file(root_sf, String::new());
    if let Some(cfg) = cfg {
        items.file_cfg.insert(root_file, cfg.into());
    }
    let mut pending_impls: Vec<(u32, u32, u32)> = Vec::new();
    let mut pending_consts: Vec<(u32, u32, u32, u32)> = Vec::new();
    let mut pending_traits: Vec<(u32, u32, u32)> = Vec::new();
    bridge_ext_mod(
        world,
        items,
        root_file,
        root_node,
        crate_def,
        &[],
        &mut dep_files,
        &mut pending_impls,
        &mut pending_consts,
        &mut pending_traits,
    );
    for (tdef, tfile, tnode) in pending_traits {
        if world.def_node[tdef as usize] == NONE {
            world.def_node[tdef as usize] = tnode;
            items.def_file.insert(tdef, tfile);
            let tparams = world.ext_param_syms(tdef);
            items.params.insert(tdef, tparams);
            let _ = collect_bounds(world, items, tdef, tfile);
            world.def_node[tdef as usize] = NONE;
            items.def_file.remove(&tdef);
        }
    }
    for &(def, file, module, node) in &pending_consts {
        if world.kind(def) == DefKind::Static {
            let init_name = {
                let src = items.files[file as usize].src();
                src.children(node)
                    .into_iter()
                    .find(|c| src.kind(*c).category() == nanorust_syntax::Category::Expr)
                    .and_then(|init| {
                        if src.kind(init) == N::ExprCall {
                            let call_ch = src.children(init);
                            if call_ch.len() == 2
                                && src.kind(call_ch[0]) == N::ExprPath
                                && src.ident(src.lo(call_ch[0])) == "__nr_tls"
                                && src.kind(call_ch[1]) == N::ExprPath
                            {
                                return Some(src.ident(src.lo(call_ch[1])).to_string());
                            }
                        }
                        None
                    })
            };
            if let Some(init_name) = init_name
                && let Some(sym) = world.syms.get(&init_name)
                && let Some(&init_fn) = world.values_ns.get(&(module, sym))
            {
                std::sync::Arc::make_mut(&mut world.tls_statics).insert(def, init_fn);
            }
        }
    }
    for _ in 0..4 {
        let mut progress = false;
        for &(def, file, _, _) in &pending_consts {
            if !world.const_values.contains_key(&def) && try_eval_const_def(world, items, def, file) {
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
    if pending_impls.is_empty() {
        return;
    }
    let ext_impls = world.ext_rec_impls(rec_id);
    if ext_impls.is_empty() {
        return;
    }
    let mut used_impls = vec![false; ext_impls.len()];
    for (file, module, impl_node) in pending_impls {
        let (impl_param_names, trait_ref, ty_node, ast_methods, ast_consts, file_path) = {
            let src = items.files[file as usize].src();
            let children = src.children(impl_node);
            let mut param_names: Vec<String> = Vec::new();
            for &ch in &children {
                if src.kind(ch) == N::Generics {
                    for gp in src.children(ch) {
                        if matches!(src.kind(gp), N::TypeParam | N::ConstParam)
                            && let Some(tok) = (src.lo(gp)..src.hi(gp)).find(|&t| src.tok(t) == T::Ident)
                        {
                            param_names.push(src.ident(tok).to_string());
                        }
                    }
                }
            }
            let trait_ref = children.iter().copied().find(|&c| src.kind(c) == N::TraitRef);
            let ty_node = children
                .iter()
                .copied()
                .find(|&c| src.kind(c).category() == nanorust_syntax::Category::Ty);
            let mut methods: Vec<(String, u32, bool)> = Vec::new();
            let mut consts: Vec<(String, u32)> = Vec::new();
            for &ch in &children {
                if src.kind(ch) == N::ItemFn
                    && !cfg_off(&src, items.cfg_for(file), ch)
                    && let Some(tok) = src.keyword_ident(ch, T::KwFn)
                {
                    let mname = src.ident(tok).to_string();
                    let has_self = src.children(ch).iter().any(|&p| src.kind(p) == N::SelfParam);
                    methods.push((mname, ch, has_self));
                } else if src.kind(ch) == N::ItemConst
                    && !cfg_off(&src, items.cfg_for(file), ch)
                    && let Some(tok) = src.keyword_ident(ch, T::KwConst)
                {
                    consts.push((src.ident(tok).to_string(), ch));
                }
            }
            (
                param_names,
                trait_ref,
                ty_node,
                methods,
                consts,
                items.files[file as usize].path.clone(),
            )
        };
        if ast_methods.is_empty() && ast_consts.is_empty() {
            continue;
        }
        let Some(ty_node) = ty_node else {
            continue;
        };
        let temp_params: Vec<u32> = impl_param_names.iter().map(|n| world.syms.intern(n)).collect();
        let (ast_self_ty, ast_trait_def, ast_trait_args, ast_has_trait_args) = {
            let src = items.files[file as usize].src();
            let cx = TyCx {
                items,
                module,
                self_ty: Ty::NONE,
                params: temp_params,
                file,
                body_scope: &[],
                owner: NONE,
            };
            let st = cx.lower_ty(world, ty_node).ok();
            let trait_info = trait_ref.and_then(|tr| {
                let path = src.children(tr).first().copied()?;
                let (PathRes::Def(td), segs) = cx.resolve_path(world, path)? else {
                    return None;
                };
                if world.kind(td) != DefKind::Trait {
                    return None;
                }
                let mut args = Vec::new();
                let mut has_args = false;
                let mut args_ok = true;
                if let Some(generic) = seg_generic_args(&src, *segs.last()?) {
                    has_args = true;
                    for arg in src.children(generic) {
                        if src.kind(arg) == N::Lifetime {
                            args.push(Tys::REGION);
                            continue;
                        }
                        if src.kind(arg) == N::ConstArg {
                            match cx.lower_const_arg(world, arg) {
                                Some(cty) => {
                                    args.push(cty);
                                    continue;
                                }
                                None => {
                                    args_ok = false;
                                    break;
                                }
                            }
                        }
                        if src.kind(arg).category() != nanorust_syntax::Category::Ty {
                            args_ok = false;
                            break;
                        }
                        match cx.lower_ty(world, arg).ok().or_else(|| cx.lower_const_arg(world, arg)) {
                            Some(ty) => args.push(ty),
                            None => {
                                args_ok = false;
                                break;
                            }
                        }
                    }
                }
                Some((td, if args_ok { args } else { Vec::new() }, has_args))
            });
            let (td, targs, has_args) = match trait_info {
                Some((td, args, has_args)) => (Some(td), args, has_args),
                None => (None, Vec::new(), false),
            };
            (st, td, targs, has_args)
        };
        let Some(ast_self_ty) = ast_self_ty else {
            continue;
        };
        let mut best_match: Option<(usize, i32)> = None;
        for (idx, ei) in ext_impls.iter().enumerate() {
            if used_impls[idx] {
                continue;
            }
            if ei.trait_def != ast_trait_def {
                continue;
            }
            if !ext_ty_matches(world, ast_self_ty, ei.self_ty) {
                continue;
            }
            if !ast_trait_args.is_empty() {
                if ei.trait_args.len() != ast_trait_args.len()
                    || !ast_trait_args.iter().zip(ei.trait_args.iter()).all(|(&a, &e)| {
                        ext_ty_matches(world, a, e)
                            || matches!(world.tys.kind(a), K::Alias | K::Error)
                            || matches!(world.tys.kind(e), K::Alias | K::Error)
                    })
                {
                    continue;
                }
            } else if !ast_has_trait_args
                && ast_trait_def.is_some()
                && !ei.trait_args.is_empty()
                && !(ei.trait_args.len() == 1 && ext_ty_matches(world, ast_self_ty, ei.trait_args[0]))
            {
                continue;
            }
            let all_present = ast_methods
                .iter()
                .all(|(mname, _, _)| ei.methods.iter().any(|(em, _, _, _)| em == mname))
                && ast_consts.iter().all(|(cname, _)| ei.consts.iter().any(|(ec, _)| ec == cname));
            if !all_present {
                continue;
            }
            let mut score = 0i32;
            if ei.methods.len() == ast_methods.len() && ei.consts.len() == ast_consts.len() {
                score += 4;
            }
            let span_matches = ei.methods.iter().any(|(_, _, _, sp)| {
                sp.as_ref()
                    .is_some_and(|(sf, _, _)| sf == &file_path || file_path.ends_with(sf) || sf.ends_with(&file_path))
            });
            if span_matches {
                score += 8;
            }
            if best_match.is_none_or(|(_, bs)| score > bs) {
                best_match = Some((idx, score));
            }
        }
        let Some((matched_idx, _)) = best_match else {
            continue;
        };
        used_impls[matched_idx] = true;
        let ei = &ext_impls[matched_idx];
        let ext_impl_def = ei.impl_def;
        world.def_node[ext_impl_def as usize] = impl_node;
        items.def_file.insert(ext_impl_def, file);
        std::sync::Arc::make_mut(&mut world.impl_self).insert(ext_impl_def, ei.self_ty);
        if let Some(tr) = ei.trait_def {
            std::sync::Arc::make_mut(&mut world.impl_trait).insert(ext_impl_def, (tr, ei.trait_args.clone()));
        }
        let impl_params = world.ext_param_syms(ext_impl_def);
        items.params.insert(ext_impl_def, impl_params);
        world.load_ext_bounds_meta(ext_impl_def);
        if !world.bounds.contains_key(&ext_impl_def) {
            let _ = collect_bounds(world, items, ext_impl_def, file);
        }
        for (cname, cnode) in ast_consts {
            if let Some(&(_, ext_cdef)) = ei.consts.iter().find(|(ec, _)| ec == &cname)
                && world.def_node[ext_cdef as usize] == NONE
            {
                world.def_node[ext_cdef as usize] = cnode;
                items.def_file.insert(ext_cdef, file);
                if ei.trait_def.is_some() {
                    items.params.insert(ext_cdef, world.ext_param_syms(ext_cdef));
                    let _ = world.ext_def_ty(ext_cdef);
                    let name = world.def_name[ext_cdef as usize];
                    std::sync::Arc::make_mut(&mut world.impl_items).insert((ext_impl_def, name), ext_cdef);
                }
            }
        }
        for (mname, fn_node, has_self) in ast_methods {
            if let Some(&(_, ext_fn_def, ext_has_self, _)) = ei.methods.iter().find(|(em, _, _, _)| em == &mname)
                && world.def_node[ext_fn_def as usize] == NONE
            {
                world.def_node[ext_fn_def as usize] = fn_node;
                world.def_has_self.set(ext_fn_def, has_self || ext_has_self);
                items.def_file.insert(ext_fn_def, file);
                let mut fn_params = world.ext_param_syms(ext_fn_def);
                let _ = world.ext_def_ty(ext_fn_def);
                let is_bridged_generic_iter = world.def_params[ext_fn_def as usize] > 0
                    && ((mname == "next" && ei.trait_def.is_some() && ei.trait_def == world.lang_def("iterator"))
                        || (mname == "next_back"
                            && ei.trait_def.is_some()
                            && ei.trait_def == world.path_def("core::iter::DoubleEndedIterator")));
                if is_bridged_generic_iter {
                    let lt_sym = world.syms.intern("'_");
                    for p in &mut fn_params {
                        if *p == NONE {
                            *p = lt_sym;
                        }
                    }
                    if let Some(ks) = world.param_kinds(ext_fn_def) {
                        std::sync::Arc::make_mut(&mut world.def_param_kinds).insert(ext_fn_def, ks);
                    }
                    world.ext.def_src.remove(&ext_fn_def);
                    std::sync::Arc::make_mut(&mut world.bridged_ext_defs).insert(ext_fn_def);
                }
                items.params.insert(ext_fn_def, fn_params);
                let _ = collect_bounds(world, items, ext_fn_def, file);
                collect_body_items(world, items, file, fn_node, module, ext_fn_def);
                bridge_ext_detect_async(world, items, file, fn_node, ext_fn_def);
            }
        }
    }
    for _ in 0..12 {
        let mut progress = false;
        for &(def, file, _, _) in &pending_consts {
            if !world.const_values.contains_key(&def) && try_eval_const_def(world, items, def, file) {
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
}

fn bridge_ext_detect_async(world: &mut World, items: &Items, file: u32, fn_node: u32, fn_def: u32) {
    if world.async_fns.contains(&fn_def) {
        return;
    }
    let is_async = {
        let src = items.files[file as usize].src();
        (src.after_attrs(fn_node)..src.hi(fn_node))
            .take_while(|&token| src.tok(token) != T::KwFn)
            .any(|token| src.tok(token) == T::KwAsync)
    };
    if !is_async {
        return;
    }
    let sig = world.def_ty[fn_def as usize];
    if sig.is_none() || world.tys.kind(sig) != K::FnPtr {
        return;
    }
    let args_vec: Vec<Ty> = world.tys.args_of(sig).to_vec();
    let Some(&ret) = args_vec.last() else {
        return;
    };
    if world.tys.kind(ret) == K::Adt && world.kind(world.tys.a(ret)) == DefKind::Opaque {
        let opaque_def = world.tys.a(ret);
        let output_ty = world
            .opaque_proj
            .get(&opaque_def)
            .and_then(|projs| projs.first().map(|p| p.2))
            .unwrap_or(Tys::UNIT);
        std::sync::Arc::make_mut(&mut world.async_fns).insert(fn_def);
        std::sync::Arc::make_mut(&mut world.async_opaque).insert(fn_def, opaque_def);
        std::sync::Arc::make_mut(&mut world.async_output).insert(fn_def, output_ty);
        if !world.opaque_owner.contains_key(&opaque_def) {
            std::sync::Arc::make_mut(&mut world.opaque_owner).insert(opaque_def, fn_def);
        }
        return;
    }
    let pcount = world.def_params[fn_def as usize];
    let name = world.syms.intern(&format!("__async_{fn_def}"));
    let opaque_def = world.add_def(DefKind::Opaque, name, fn_def, fn_node);
    world.tys.opaque_defs.insert(opaque_def);
    world.def_params[opaque_def as usize] = pcount;
    let p_args: Vec<Ty> = (0..pcount).map(|i| world.tys.param(i)).collect();
    let opaque_ty = world.tys.adt(opaque_def, &p_args);
    if let Some(future_def) = world
        .lang_def("future_trait")
        .or_else(|| world.path_def("core::future::future::Future"))
        .or_else(|| world.path_def("core::future::Future"))
    {
        let out_sym = world.syms.intern("Output");
        std::sync::Arc::make_mut(&mut world.opaque_bounds).insert(opaque_def, vec![(future_def, Vec::new())]);
        std::sync::Arc::make_mut(&mut world.opaque_proj).insert(opaque_def, vec![(future_def, out_sym, ret)]);
    }
    std::sync::Arc::make_mut(&mut world.async_fns).insert(fn_def);
    std::sync::Arc::make_mut(&mut world.opaque_owner).insert(opaque_def, fn_def);
    std::sync::Arc::make_mut(&mut world.async_opaque).insert(fn_def, opaque_def);
    std::sync::Arc::make_mut(&mut world.async_output).insert(fn_def, ret);
    let mut new_inputs: Vec<Ty> = args_vec[..args_vec.len() - 1].to_vec();
    new_inputs.push(opaque_ty);
    let flags = world.tys.b(sig);
    world.def_ty[fn_def as usize] = world.tys.fn_ptr(&new_inputs, flags);
}
