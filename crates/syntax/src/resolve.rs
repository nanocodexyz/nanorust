use crate::ast::{Ast, N};
use crate::lex::Tokens;
use crate::parse::{Fragment, fragment_end};
use crate::token::{Edition, T};
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeMap;

pub const RIBS_MAX: usize = 1 << 20;
pub const IMPORT_DEPTH_MAX: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Res {
    Def(&'static str, String),
    Local(u32),
    Prim(String),
    SelfTy,
    Extern(u64, &'static str, String),
    Err,
}

pub trait Externs {
    fn krate(&self, name: &str) -> Option<Res>;
    fn global(&self, name: &str) -> Option<Res> {
        self.krate(name)
    }
    fn child(&self, parent: u64, name: &str, ns: Ns) -> Option<Res>;
    fn prelude(&self, name: &str, ns: Ns) -> Option<Res>;
}

pub struct NoExterns;

impl Externs for NoExterns {
    fn krate(&self, _: &str) -> Option<Res> {
        None
    }

    fn child(&self, _: u64, _: &str, _: Ns) -> Option<Res> {
        None
    }

    fn prelude(&self, _: &str, _: Ns) -> Option<Res> {
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Scope {
    Local(usize),
    Extern(u64),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Ns {
    Type,
    Value,
}

#[derive(Clone, Debug)]
struct Import<'a> {
    name: &'a str,
    segments: Vec<&'a str>,
    glob: bool,
}

#[derive(Clone, Debug, Default)]
struct Module<'a> {
    parent: Option<usize>,
    named: usize,
    path: String,
    types: BTreeMap<&'a str, Res>,
    values: BTreeMap<&'a str, Res>,
    imports: Vec<Import<'a>>,
}

pub struct Input<'a> {
    pub source: &'a str,
    pub tokens: &'a Tokens,
    pub ast: &'a Ast,
    pub edition: Edition,
    pub contexts: &'a [u32],
}

pub const FORMAT_MACROS: [&str; 3] = ["format_args", "format_args_nl", "const_format_args"];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Resolution {
    pub token_lo: u32,
    pub token_hi: u32,
    pub res: Res,
}

const PRIMITIVES: [&str; 17] = [
    "bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32", "f64",
];

struct Resolver<'a> {
    source: &'a str,
    tokens: &'a Tokens,
    ast: &'a Ast,
    contexts: &'a [u32],
    subs: &'a [Ast],
    format_args: &'a BTreeMap<u32, Vec<usize>>,
    externs: &'a dyn Externs,
    modules: Vec<Module<'a>>,
    module_of_def: BTreeMap<String, usize>,
    ribs: Vec<(Ns, &'a str, Res)>,
    self_allowed: usize,
    out: Vec<Resolution>,
    children: Vec<u32>,
    child_stack: Vec<u32>,
    seg_stack: Vec<u32>,
    bind_stack: Vec<(&'a str, u32)>,
    visited: Vec<(usize, &'a str, Ns)>,
}

fn join_path(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_string()
    } else {
        let mut s = String::with_capacity(prefix.len() + 2 + name.len());
        s.push_str(prefix);
        s.push_str("::");
        s.push_str(name);
        s
    }
}

fn visited_insert<'a>(visited: &mut Vec<(usize, &'a str, Ns)>, entry: (usize, &'a str, Ns)) -> bool {
    if visited.len() > IMPORT_DEPTH_MAX * 64 {
        return false;
    }
    if visited.contains(&entry) {
        return false;
    }
    visited.push(entry);
    true
}

impl<'a> Resolver<'a> {
    #[inline(always)]
    fn text(&self, token: u32) -> &'a str {
        let text = &self.source[self.tokens.start[token as usize] as usize..self.tokens.end[token as usize] as usize];
        text.strip_prefix("r#").unwrap_or(text)
    }

    #[inline(always)]
    fn push_kids(&mut self, node: u32) -> (usize, usize) {
        let lo = self.child_stack.len();
        self.ast.children(node, &mut self.children);
        self.child_stack.extend_from_slice(&self.children);
        (lo, self.child_stack.len())
    }

    #[inline(always)]
    fn kind(&self, node: u32) -> N {
        self.ast.kind[node as usize]
    }

    fn item_name(&self, node: u32) -> Option<&'a str> {
        let lo = crate::spans::skip_outer_attrs(self.tokens, self.ast.lo[node as usize], self.ast.hi[node as usize]);
        let hi = self.ast.hi[node as usize];
        let mut at = lo;
        while at < hi {
            let kind = self.tokens.kind[at as usize];
            let keyword = matches!(
                kind,
                T::KwFn | T::KwStruct | T::KwEnum | T::KwTrait | T::KwType | T::KwConst | T::KwStatic | T::KwMod
            ) || (kind == T::Ident && self.text(at) == "union" && self.tokens.kind[at as usize + 1].is_ident_like());
            if keyword {
                let mut name = at + 1;
                while name < hi
                    && matches!(
                        self.tokens.kind[name as usize],
                        T::KwMut | T::KwFn | T::KwUnsafe | T::KwConst | T::KwAsync | T::KwExtern | T::Str
                    )
                {
                    name += 1;
                }
                if matches!(self.tokens.kind[name as usize], T::Ident | T::RawIdent | T::KwUnderscore) {
                    return Some(self.text(name));
                }
            }
            at += 1;
        }
        None
    }

    fn new_module(&mut self, parent: Option<usize>, named: Option<usize>, path: String) -> usize {
        let index = self.modules.len();
        self.modules.push(Module {
            parent,
            named: named.unwrap_or(index),
            path,
            ..Module::default()
        });
        index
    }

    fn use_tree(&mut self, node: u32, prefix: &[&'a str], module: usize) {
        let (klo, khi) = self.push_kids(node);
        let mut segments = Vec::with_capacity(prefix.len() + 4);
        segments.extend_from_slice(prefix);
        let mut has_nested = false;
        for i in klo..khi {
            let kid = self.child_stack[i];
            match self.kind(kid) {
                N::Path => {
                    self.ast.children(kid, &mut self.children);
                    for j in 0..self.children.len() {
                        let seg = self.children[j];
                        if self.kind(seg) == N::PathSeg {
                            segments.push(self.text(self.ast.lo[seg as usize]));
                        }
                    }
                }
                N::UseTree => {
                    has_nested = true;
                }
                _ => {}
            }
        }
        if has_nested {
            for i in klo..khi {
                let kid = self.child_stack[i];
                if self.kind(kid) == N::UseTree {
                    self.use_tree(kid, &segments, module);
                }
            }
            self.child_stack.truncate(klo);
            return;
        }
        self.child_stack.truncate(klo);
        let lo = self.ast.lo[node as usize];
        let hi = self.ast.hi[node as usize];
        let last = hi - 1;
        if self.tokens.kind[last as usize] == T::Star {
            self.modules[module].imports.push(Import {
                name: "",
                segments,
                glob: true,
            });
            return;
        }
        let renamed = last > lo && self.tokens.kind[last as usize - 1] == T::KwAs;
        let mut name = if renamed {
            self.text(last)
        } else {
            segments.last().copied().unwrap_or("")
        };
        if name == "self" && segments.len() >= 2 {
            segments.pop();
            if !renamed {
                name = segments.last().copied().unwrap_or("");
            }
        }
        if name != "_" {
            self.modules[module].imports.push(Import {
                name,
                segments,
                glob: false,
            });
        }
    }

    fn collect_items(&mut self, items: &[u32], module: usize, def_prefix: &str) {
        for &item in items {
            let kind = self.kind(item);
            if kind == N::ItemUse {
                let (klo, khi) = self.push_kids(item);
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::UseTree {
                        self.use_tree(kid, &[], module);
                    }
                }
                self.child_stack.truncate(klo);
                continue;
            }
            if kind == N::ItemExternCrate {
                let lo = self.ast.lo[item as usize];
                let hi = self.ast.hi[item as usize];
                let Some(at) = (lo..hi).find(|&at| self.tokens.kind[at as usize] == T::KwCrate) else {
                    continue;
                };
                let krate = self.text(at + 1);
                let alias = if self.tokens.kind[at as usize + 2] == T::KwAs {
                    self.text(at + 3)
                } else {
                    krate
                };
                if let Some(res) = self.externs.krate(krate) {
                    self.modules[module].types.insert(alias, res);
                }
                continue;
            }
            let Some(name) = self.item_name(item) else { continue };
            let path = join_path(def_prefix, name);
            match kind {
                N::ItemFn => {
                    self.modules[module].values.insert(name, Res::Def("Fn", path));
                }
                N::ItemConst => {
                    if name != "_" {
                        self.modules[module].values.insert(name, Res::Def("Const", path));
                    }
                }
                N::ItemStatic => {
                    self.modules[module].values.insert(name, Res::Def("Static", path));
                }
                N::ItemType => {
                    self.modules[module].types.insert(name, Res::Def("TyAlias", path));
                }
                N::ItemUnion => {
                    self.modules[module].types.insert(name, Res::Def("Union", path));
                }
                N::ItemStruct => {
                    let hi = self.ast.hi[item as usize];
                    self.ast.children(item, &mut self.children);
                    let tuple = self.children.iter().any(|&kid| self.kind(kid) == N::TupleField)
                        || self.tokens.kind[hi as usize - 2] == T::CloseParen;
                    let named = self.children.iter().any(|&kid| self.kind(kid) == N::NamedField)
                        || self.tokens.kind[hi as usize - 1] == T::CloseBrace;
                    self.modules[module].types.insert(name, Res::Def("Struct", path.clone()));
                    if tuple {
                        self.modules[module].values.insert(name, Res::Def("Ctor(Struct,Fn)", path));
                    } else if !named {
                        self.modules[module].values.insert(name, Res::Def("Ctor(Struct,Const)", path));
                    }
                }
                N::ItemEnum => {
                    self.modules[module].types.insert(name, Res::Def("Enum", path.clone()));
                    let child = self.new_module(Some(module), None, path.clone());
                    self.module_of_def.insert(path.clone(), child);
                    let (klo, khi) = self.push_kids(item);
                    for i in klo..khi {
                        let kid = self.child_stack[i];
                        if self.kind(kid) != N::Variant {
                            continue;
                        }
                        let lo = crate::spans::skip_outer_attrs(self.tokens, self.ast.lo[kid as usize], self.ast.hi[kid as usize]);
                        let mut at = lo;
                        while !matches!(self.tokens.kind[at as usize], T::Ident | T::RawIdent) {
                            at += 1;
                        }
                        let variant = self.text(at);
                        let variant_path = join_path(&path, variant);
                        self.ast.children(kid, &mut self.children);
                        let tuple = self.children.iter().any(|&field| self.kind(field) == N::TupleField)
                            || self.tokens.kind[at as usize + 1] == T::OpenParen;
                        let named = self.tokens.kind[at as usize + 1] == T::OpenBrace;
                        self.modules[child].types.insert(variant, Res::Def("Variant", variant_path.clone()));
                        if tuple {
                            self.modules[child]
                                .values
                                .insert(variant, Res::Def("Ctor(Variant,Fn)", variant_path));
                        } else if !named {
                            self.modules[child]
                                .values
                                .insert(variant, Res::Def("Ctor(Variant,Const)", variant_path));
                        }
                    }
                    self.child_stack.truncate(klo);
                }
                N::ItemTrait => {
                    self.modules[module].types.insert(name, Res::Def("Trait", path.clone()));
                    let child = self.new_module(Some(module), None, path.clone());
                    self.module_of_def.insert(path.clone(), child);
                    let (klo, khi) = self.push_kids(item);
                    for i in klo..khi {
                        let kid = self.child_stack[i];
                        let Some(member) = self.item_name(kid) else { continue };
                        let member_path = join_path(&path, member);
                        match self.kind(kid) {
                            N::ItemFn => {
                                self.modules[child].values.insert(member, Res::Def("AssocFn", member_path));
                            }
                            N::ItemConst => {
                                self.modules[child].values.insert(member, Res::Def("AssocConst", member_path));
                            }
                            N::ItemType => {
                                self.modules[child].types.insert(member, Res::Def("AssocTy", member_path));
                            }
                            _ => {}
                        }
                    }
                    self.child_stack.truncate(klo);
                }
                N::ItemMod => {
                    self.modules[module].types.insert(name, Res::Def("Mod", path.clone()));
                    let child = self.new_module(Some(module), None, path.clone());
                    self.module_of_def.insert(path.clone(), child);
                    let (klo, khi) = self.push_kids(item);
                    let mut inner = Vec::new();
                    for i in klo..khi {
                        let kid = self.child_stack[i];
                        if self.kind(kid).is_item() {
                            inner.push(kid);
                        }
                    }
                    self.child_stack.truncate(klo);
                    self.collect_items(&inner, child, &path);
                }
                _ => {}
            }
        }
    }

    fn lookup_in_module(&self, module: usize, name: &'a str, ns: Ns, visited: &mut Vec<(usize, &'a str, Ns)>) -> Option<Res> {
        let table = if ns == Ns::Type {
            &self.modules[module].types
        } else {
            &self.modules[module].values
        };
        if let Some(res) = table.get(name) {
            return Some(res.clone());
        }
        if self.modules[module].imports.is_empty() {
            return None;
        }
        if !visited_insert(visited, (module, name, ns)) {
            return None;
        }
        for import in &self.modules[module].imports {
            if !import.glob
                && import.name == name
                && let Some(res) = self.resolve_import(module, &import.segments, ns, visited)
            {
                return Some(res);
            }
        }
        for import in &self.modules[module].imports {
            if import.glob
                && let Some(target) = self
                    .resolve_import(module, &import.segments, Ns::Type, visited)
                    .and_then(|res| self.scope_for(&res))
                && let Some(res) = self.lookup_scope(target, name, ns, visited)
            {
                return Some(res);
            }
        }
        None
    }

    fn named_parent(&self, module: usize) -> Option<usize> {
        let named = self.modules[module].named;
        self.modules[named].parent.map(|parent| self.modules[parent].named)
    }

    fn first_segment(&self, module: usize, name: &'a str, ns: Ns, single: bool, visited: &mut Vec<(usize, &'a str, Ns)>) -> Option<Res> {
        match name {
            "crate" => return Some(Res::Def("Mod", String::new())),
            "self" if !single || ns == Ns::Type => return Some(Res::Def("Mod", self.modules[self.modules[module].named].path.clone())),
            "super" => {
                return self
                    .named_parent(module)
                    .map(|parent| Res::Def("Mod", self.modules[parent].path.clone()));
            }
            _ => {}
        }
        let mut scope = Some(module);
        while let Some(current) = scope {
            if let Some(res) = self.lookup_in_module(current, name, ns, visited) {
                return Some(res);
            }
            if self.modules[current].named == current {
                break;
            }
            scope = self.modules[current].parent;
        }
        if ns == Ns::Type
            && let Some(res) = self.externs.krate(name)
        {
            return Some(res);
        }
        if let Some(res) = self.externs.prelude(name, ns) {
            return Some(res);
        }
        if ns == Ns::Type && PRIMITIVES.contains(&name) {
            return Some(Res::Prim(name.to_string()));
        }
        None
    }

    fn scope_for(&self, res: &Res) -> Option<Scope> {
        match res {
            Res::Def("Mod", path) if path.is_empty() => Some(Scope::Local(0)),
            Res::Def(kind, path) if matches!(*kind, "Mod" | "Enum" | "Trait") => self.module_of_def.get(path).copied().map(Scope::Local),
            Res::Extern(handle, kind, _) if matches!(*kind, "Mod" | "Enum" | "Trait") => Some(Scope::Extern(*handle)),
            _ => None,
        }
    }

    fn lookup_scope(&self, scope: Scope, name: &'a str, ns: Ns, visited: &mut Vec<(usize, &'a str, Ns)>) -> Option<Res> {
        match scope {
            Scope::Local(module) => self.lookup_in_module(module, name, ns, visited),
            Scope::Extern(handle) => self.externs.child(handle, name, ns),
        }
    }

    fn resolve_import(&self, module: usize, segments: &[&'a str], ns: Ns, visited: &mut Vec<(usize, &'a str, Ns)>) -> Option<Res> {
        if segments.is_empty() {
            return None;
        }
        let single = segments.len() == 1;
        let mut res = self.first_segment(module, segments[0], if single { ns } else { Ns::Type }, false, visited)?;
        for (index, &segment) in segments.iter().enumerate().skip(1) {
            let target = self.scope_for(&res)?;
            let last = index + 1 == segments.len();
            res = self.lookup_scope(target, segment, if last { ns } else { Ns::Type }, visited)?;
        }
        Some(res)
    }

    #[inline(always)]
    fn context(&self, token: u32) -> u32 {
        self.contexts.get(token as usize).copied().unwrap_or(0)
    }

    fn lexical(&self, name: &str, ns: Ns, token: u32) -> Option<Res> {
        if name == "Self" && ns == Ns::Type && self.self_allowed > 0 {
            return Some(Res::SelfTy);
        }
        let context = self.context(token);
        let hygienic = !armed(Canary::SyntaxResolveIgnoresHygiene);
        let matches = |(rib_ns, rib_name, res): &&(Ns, &'a str, Res)| {
            *rib_ns == ns
                && *rib_name == name
                && match res {
                    Res::Local(binding) => !hygienic || self.context(*binding) == context,
                    _ => true,
                }
        };
        if armed(Canary::SyntaxResolveOldestLocal) {
            return self.ribs.iter().find(matches).map(|(_, _, res)| res.clone());
        }
        self.ribs.iter().rev().find(matches).map(|(_, _, res)| res.clone())
    }

    fn resolve_path_node(&mut self, path: u32, ns: Ns, module: usize) {
        let (klo, khi) = self.push_kids(path);
        let slo = self.seg_stack.len();
        let mut has_ty = false;
        for i in klo..khi {
            let kid = self.child_stack[i];
            let k = self.kind(kid);
            if k == N::PathSeg {
                self.seg_stack.push(kid);
            } else if k.category() == crate::ast::Category::Ty {
                has_ty = true;
            }
        }
        let shi = self.seg_stack.len();
        if slo == shi || has_ty {
            self.seg_stack.truncate(slo);
            for i in klo..khi {
                let kid = self.child_stack[i];
                self.walk(kid, module);
            }
            self.child_stack.truncate(klo);
            return;
        }
        self.child_stack.truncate(klo);
        let seg_count = shi - slo;
        let global = self.tokens.kind[self.ast.lo[path as usize] as usize] == T::Colon;
        let single = seg_count == 1;
        let first_seg = self.seg_stack[slo];
        let first_tok = self.ast.lo[first_seg as usize];
        let first_name = self.text(first_tok);
        let mut visited = std::mem::take(&mut self.visited);
        visited.clear();
        let first_ns = if single { ns } else { Ns::Type };
        let mut res = if global {
            self.externs.global(first_name)
        } else {
            self.lexical(first_name, first_ns, first_tok)
                .or_else(|| self.first_segment(module, first_name, first_ns, single, &mut visited))
        }
        .unwrap_or(Res::Err);
        let mut resolved = 1usize;
        while resolved < seg_count {
            let Some(target) = self.scope_for(&res) else { break };
            let last = resolved + 1 == seg_count;
            let seg = self.seg_stack[slo + resolved];
            let seg_name = self.text(self.ast.lo[seg as usize]);
            visited.clear();
            match self.lookup_scope(target, seg_name, if last { ns } else { Ns::Type }, &mut visited) {
                Some(next) => res = next,
                None => {
                    if matches!(&res, Res::Def(kind, _) | Res::Extern(_, kind, _) if *kind == "Enum" || *kind == "Trait") {
                        break;
                    }
                    res = Res::Err;
                    resolved = seg_count;
                    break;
                }
            }
            resolved += 1;
        }
        self.visited = visited;
        let lo = self.ast.lo[path as usize];
        let last_seg = self.seg_stack[slo + resolved.min(seg_count) - 1];
        let hi = self.ast.hi[last_seg as usize];
        self.out.push(Resolution {
            token_lo: lo,
            token_hi: hi,
            res,
        });
        for i in slo..shi {
            let seg = self.seg_stack[i];
            let (sklo, skhi) = self.push_kids(seg);
            for j in sklo..skhi {
                let kid = self.child_stack[j];
                self.walk(kid, module);
            }
            self.child_stack.truncate(sklo);
        }
        self.seg_stack.truncate(slo);
    }

    fn bind_pattern(&mut self, pat: u32, module: usize) {
        match self.kind(pat) {
            N::PatIdent => {
                let lo = self.ast.lo[pat as usize];
                let (klo, khi) = self.push_kids(pat);
                let plain = klo == khi && !matches!(self.tokens.kind[lo as usize], T::KwRef | T::KwMut);
                let name_token = (lo..self.ast.hi[pat as usize])
                    .find(|&at| matches!(self.tokens.kind[at as usize], T::Ident | T::RawIdent | T::KwSelfValue))
                    .unwrap_or(lo);
                let name = self.text(name_token);
                if plain {
                    let mut visited = std::mem::take(&mut self.visited);
                    visited.clear();
                    let found = self
                        .lexical(name, Ns::Value, name_token)
                        .or_else(|| self.first_segment(module, name, Ns::Value, true, &mut visited));
                    self.visited = visited;
                    if let Some(res @ (Res::Def(kind, _) | Res::Extern(_, kind, _))) = found
                        && matches!(kind, "Ctor(Struct,Const)" | "Ctor(Variant,Const)" | "Const" | "AssocConst")
                    {
                        self.out.push(Resolution {
                            token_lo: lo,
                            token_hi: self.ast.hi[pat as usize],
                            res,
                        });
                        self.child_stack.truncate(klo);
                        return;
                    }
                }
                self.bind_stack.push((name, lo));
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    self.bind_pattern(kid, module);
                }
                self.child_stack.truncate(klo);
            }
            N::PatPath | N::PatTupleStruct | N::PatStruct => {
                let is_struct = self.kind(pat) == N::PatStruct;
                let (klo, khi) = self.push_kids(pat);
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    match self.kind(kid) {
                        N::Path => self.resolve_path_node(kid, if is_struct { Ns::Type } else { Ns::Value }, module),
                        _ => self.bind_pattern(kid, module),
                    }
                }
                self.child_stack.truncate(klo);
            }
            N::PatRange | N::PatLit => {
                let (klo, khi) = self.push_kids(pat);
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    self.walk(kid, module);
                }
                self.child_stack.truncate(klo);
            }
            _ => {
                let (klo, khi) = self.push_kids(pat);
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::Path {
                        self.resolve_path_node(kid, Ns::Value, module);
                    } else if self.kind(kid).category() == crate::ast::Category::Expr {
                        self.walk(kid, module);
                    } else {
                        self.bind_pattern(kid, module);
                    }
                }
                self.child_stack.truncate(klo);
            }
        }
    }

    fn commit_bindings(&mut self, blo: usize) {
        for &(name, token) in &self.bind_stack[blo..] {
            self.ribs.push((Ns::Value, name, Res::Local(token)));
        }
        self.bind_stack.truncate(blo);
        assert!(self.ribs.len() < RIBS_MAX);
    }

    fn generics(&mut self, node: u32, owner: &str, module: usize) {
        let (klo, khi) = self.push_kids(node);
        for i in klo..khi {
            let kid = self.child_stack[i];
            match self.kind(kid) {
                N::TypeParam => {
                    let lo = crate::spans::skip_outer_attrs(self.tokens, self.ast.lo[kid as usize], self.ast.hi[kid as usize]);
                    let name = self.text(lo);
                    self.ribs.push((Ns::Type, name, Res::Def("TyParam", join_path(owner, name))));
                }
                N::ConstParam => {
                    let lo = crate::spans::skip_outer_attrs(self.tokens, self.ast.lo[kid as usize], self.ast.hi[kid as usize]);
                    let name = self.text(lo + 1);
                    self.ribs.push((Ns::Value, name, Res::Def("ConstParam", join_path(owner, name))));
                }
                _ => {}
            }
        }
        for i in klo..khi {
            let kid = self.child_stack[i];
            let (ilo, ihi) = self.push_kids(kid);
            for j in ilo..ihi {
                let part = self.child_stack[j];
                self.walk(part, module);
            }
            self.child_stack.truncate(ilo);
        }
        self.child_stack.truncate(klo);
    }

    fn block_module(&mut self, block: u32, module: usize, owner: &str) -> usize {
        let (klo, khi) = self.push_kids(block);
        let has_stmt_item = (klo..khi).any(|i| self.kind(self.child_stack[i]) == N::StmtItem);
        if !has_stmt_item {
            self.child_stack.truncate(klo);
            return module;
        }
        let mut items = Vec::new();
        for i in klo..khi {
            let kid = self.child_stack[i];
            if self.kind(kid) == N::StmtItem {
                self.ast.children(kid, &mut self.children);
                for &inner in &self.children {
                    if self.kind(inner).is_item() {
                        items.push(inner);
                    }
                }
            }
        }
        self.child_stack.truncate(klo);
        if items.is_empty() {
            return module;
        }
        let named = self.modules[module].named;
        let child = self.new_module(Some(module), Some(named), owner.to_string());
        self.modules[child].named = named;
        self.collect_items(&items, child, owner);
        child
    }

    fn item(&mut self, item: u32, module: usize, owner_prefix: &str) {
        let kind = self.kind(item);
        let name = self.item_name(item).unwrap_or("");
        let owner = join_path(owner_prefix, name);
        let mark = self.ribs.len();
        let saved_self = self.self_allowed;
        let (klo, khi) = self.push_kids(item);
        match kind {
            N::ItemMod => {
                let child = self.module_of_def.get(&owner).copied().unwrap_or(module);
                let saved = std::mem::take(&mut self.ribs);
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid).is_item() {
                        self.item(kid, child, &owner);
                    }
                }
                self.ribs = saved;
            }
            N::ItemImpl | N::ItemTrait => {
                self.self_allowed += 1;
                let impl_owner = if kind == N::ItemTrait { owner.as_str() } else { owner_prefix };
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::Generics {
                        self.generics(kid, impl_owner, module);
                    }
                }
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    match self.kind(kid) {
                        N::Generics => {}
                        k if k.is_item() => self.item(kid, module, impl_owner),
                        N::TraitRef => {
                            let (ilo, ihi) = self.push_kids(kid);
                            for j in ilo..ihi {
                                let part = self.child_stack[j];
                                if self.kind(part) == N::Path {
                                    self.resolve_path_node(part, Ns::Type, module);
                                }
                            }
                            self.child_stack.truncate(ilo);
                        }
                        _ => self.walk(kid, module),
                    }
                }
            }
            N::ItemFn => {
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::Generics {
                        self.generics(kid, &owner, module);
                    }
                }
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    match self.kind(kid) {
                        N::Generics => {}
                        N::Param | N::SelfParam => {
                            let (plo, phi) = self.push_kids(kid);
                            let blo = self.bind_stack.len();
                            for j in plo..phi {
                                let part = self.child_stack[j];
                                if self.kind(part).category() == crate::ast::Category::Pat {
                                    self.bind_pattern(part, module);
                                } else {
                                    self.walk(part, module);
                                }
                            }
                            self.child_stack.truncate(plo);
                            if self.kind(kid) == N::SelfParam {
                                let self_token = (self.ast.lo[kid as usize]..self.ast.hi[kid as usize])
                                    .find(|&at| self.tokens.kind[at as usize] == T::KwSelfValue)
                                    .unwrap_or(self.ast.lo[kid as usize]);
                                self.bind_stack.push(("self", self_token));
                            }
                            self.commit_bindings(blo);
                        }
                        N::Block => {
                            let inner = self.block_module(kid, module, &owner);
                            self.block(kid, inner, &owner);
                        }
                        _ => self.walk(kid, module),
                    }
                }
            }
            N::ItemUse | N::ItemMacroRules | N::ItemMacCall | N::ItemExternCrate => {}
            _ => {
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::Generics {
                        self.generics(kid, &owner, module);
                    }
                }
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) != N::Generics {
                        self.walk(kid, module);
                    }
                }
            }
        }
        self.child_stack.truncate(klo);
        self.ribs.truncate(mark);
        self.self_allowed = saved_self;
    }

    fn block(&mut self, block: u32, module: usize, owner: &str) {
        let mark = self.ribs.len();
        let (klo, khi) = self.push_kids(block);
        for i in klo..khi {
            let stmt = self.child_stack[i];
            match self.kind(stmt) {
                N::StmtLet => {
                    let (plo, phi) = self.push_kids(stmt);
                    let mut pattern = None;
                    for j in plo..phi {
                        let part = self.child_stack[j];
                        match self.kind(part) {
                            k if k.category() == crate::ast::Category::Pat && pattern.is_none() => pattern = Some(part),
                            N::LetElse => {
                                let (elo, ehi) = self.push_kids(part);
                                for e in elo..ehi {
                                    let else_block = self.child_stack[e];
                                    let child = self.block_module(else_block, module, owner);
                                    self.block(else_block, child, owner);
                                }
                                self.child_stack.truncate(elo);
                            }
                            _ => self.walk(part, module),
                        }
                    }
                    self.child_stack.truncate(plo);
                    if let Some(pattern) = pattern {
                        let blo = self.bind_stack.len();
                        self.bind_pattern(pattern, module);
                        self.commit_bindings(blo);
                    }
                }
                N::StmtItem => {
                    let (ilo, ihi) = self.push_kids(stmt);
                    let saved = std::mem::take(&mut self.ribs);
                    for j in ilo..ihi {
                        let item = self.child_stack[j];
                        if self.kind(item).is_item() {
                            self.item(item, module, owner);
                        }
                    }
                    self.ribs = saved;
                    self.child_stack.truncate(ilo);
                }
                _ => self.walk(stmt, module),
            }
        }
        self.child_stack.truncate(klo);
        self.ribs.truncate(mark);
    }

    fn walk(&mut self, node: u32, module: usize) {
        let kind = self.kind(node);
        match kind {
            N::PatMac | N::TyMac | N::MacArgs | N::Attr | N::InnerAttr | N::DocAttr => return,
            N::ExprMac | N::StmtMac => {
                let Some(arguments) = self.format_args.get(&self.ast.lo[node as usize]) else {
                    return;
                };
                let saved = self.ast;
                for &sub in arguments {
                    self.ast = &self.subs[sub];
                    self.walk(self.ast.root(), module);
                }
                self.ast = saved;
                return;
            }
            N::Block => {
                let owner = self.modules[module].path.clone();
                let child = self.block_module(node, module, &owner);
                self.block(node, child, &owner);
                return;
            }
            N::ExprLet => {
                self.walk_let(node, module);
                return;
            }
            k if k.is_item() => {
                let owner = self.modules[module].path.clone();
                self.item(node, module, &owner);
                return;
            }
            N::Path => {
                self.resolve_path_node(node, Ns::Type, module);
                return;
            }
            _ => {}
        }
        let (klo, khi) = self.push_kids(node);
        match kind {
            N::ExprPath => {
                if klo == khi {
                    let token = self.ast.lo[node as usize];
                    let name = self.text(token);
                    let mut visited = std::mem::take(&mut self.visited);
                    visited.clear();
                    let res = self
                        .lexical(name, Ns::Value, token)
                        .or_else(|| self.first_segment(module, name, Ns::Value, true, &mut visited))
                        .unwrap_or(Res::Err);
                    self.visited = visited;
                    self.out.push(Resolution {
                        token_lo: token,
                        token_hi: token + 1,
                        res,
                    });
                    self.child_stack.truncate(klo);
                    return;
                }
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::Path {
                        self.resolve_path_node(kid, Ns::Value, module);
                    } else {
                        self.walk(kid, module);
                    }
                }
            }
            N::TyPath | N::ExprStruct | N::TraitBound | N::TraitRef => {
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::Path {
                        self.resolve_path_node(kid, Ns::Type, module);
                    } else {
                        self.walk(kid, module);
                    }
                }
            }
            N::ExprClosure => {
                let mark = self.ribs.len();
                let blo = self.bind_stack.len();
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::ClosureParam {
                        let (plo, phi) = self.push_kids(kid);
                        for j in plo..phi {
                            let part = self.child_stack[j];
                            if self.kind(part).category() == crate::ast::Category::Pat {
                                self.bind_pattern(part, module);
                            } else {
                                self.walk(part, module);
                            }
                        }
                        self.child_stack.truncate(plo);
                    }
                }
                self.commit_bindings(blo);
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) != N::ClosureParam {
                        self.walk(kid, module);
                    }
                }
                self.ribs.truncate(mark);
            }
            N::Arm => {
                let mark = self.ribs.len();
                let mut seen_pattern = false;
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if !seen_pattern && self.kind(kid).category() == crate::ast::Category::Pat {
                        let blo = self.bind_stack.len();
                        self.bind_pattern(kid, module);
                        self.commit_bindings(blo);
                        seen_pattern = true;
                    } else {
                        self.walk(kid, module);
                    }
                }
                self.ribs.truncate(mark);
            }
            N::ExprIf | N::ExprWhile => {
                let mark = self.ribs.len();
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    match self.kind(kid) {
                        N::ExprLet => self.walk_let(kid, module),
                        N::ExprBinary => self.walk_condition(kid, module),
                        N::Block => {
                            self.walk(kid, module);
                            self.ribs.truncate(mark);
                        }
                        _ => self.walk(kid, module),
                    }
                }
                self.ribs.truncate(mark);
            }
            N::ExprFor => {
                let mark = self.ribs.len();
                let pattern = self.child_stack[klo];
                for i in (klo + 1)..(khi - 1) {
                    let kid = self.child_stack[i];
                    self.walk(kid, module);
                }
                let blo = self.bind_stack.len();
                self.bind_pattern(pattern, module);
                self.commit_bindings(blo);
                let body = self.child_stack[khi - 1];
                self.walk(body, module);
                self.ribs.truncate(mark);
            }
            _ => {
                let is_pat = kind.category() == crate::ast::Category::Pat;
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if is_pat {
                        let blo = self.bind_stack.len();
                        self.bind_pattern(kid, module);
                        self.bind_stack.truncate(blo);
                    } else {
                        self.walk(kid, module);
                    }
                }
            }
        }
        self.child_stack.truncate(klo);
    }

    fn walk_condition(&mut self, node: u32, module: usize) {
        let (klo, khi) = self.push_kids(node);
        for i in klo..khi {
            let kid = self.child_stack[i];
            match self.kind(kid) {
                N::ExprLet => self.walk_let(kid, module),
                N::ExprBinary => self.walk_condition(kid, module),
                _ => self.walk(kid, module),
            }
        }
        self.child_stack.truncate(klo);
    }

    fn walk_let(&mut self, node: u32, module: usize) {
        let (klo, khi) = self.push_kids(node);
        let pattern = self.child_stack[klo];
        for i in (klo + 1)..khi {
            let kid = self.child_stack[i];
            self.walk(kid, module);
        }
        let blo = self.bind_stack.len();
        self.bind_pattern(pattern, module);
        self.commit_bindings(blo);
        self.child_stack.truncate(klo);
    }
}

fn format_arguments(input: &Input, subs: &mut Vec<Ast>, starts: &mut BTreeMap<u32, Vec<usize>>) {
    let tokens = input.tokens;
    let count = tokens.kind.len();
    let text = |at: usize| &input.source[tokens.start[at] as usize..tokens.end[at] as usize];
    for at in 0..count.saturating_sub(2) {
        if tokens.kind[at] != T::Ident
            || tokens.kind[at + 1] != T::Bang
            || tokens.kind[at + 2] != T::OpenParen
            || !FORMAT_MACROS.contains(&text(at))
        {
            continue;
        }
        let mut depth = 0usize;
        let mut cursor = at + 2;
        let mut list = Vec::new();
        while cursor < count {
            let kind = tokens.kind[cursor];
            if kind.is_open() {
                depth += 1;
            } else if kind.is_close() {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            } else if kind == T::Comma && depth == 1 {
                let mut start = cursor + 1;
                if tokens.kind[start].is_ident_like() && tokens.kind[start + 1] == T::Eq {
                    start += 2;
                }
                if tokens.kind[start].is_close() {
                    break;
                }
                let mut ast = Ast::default();
                let Some(end) = fragment_end(tokens, input.source, input.edition, start, Fragment::Expr, &mut ast) else {
                    break;
                };
                list.push(subs.len());
                subs.push(ast);
                cursor = end;
                continue;
            }
            cursor += 1;
        }
        starts.insert(at as u32, list);
    }
}

pub fn resolve(input: &Input, externs: &dyn Externs, out: &mut Vec<Resolution>) {
    out.clear();
    let ast = input.ast;
    assert!(ast.error.is_none());
    let mut subs = Vec::new();
    let mut format_args = BTreeMap::new();
    format_arguments(input, &mut subs, &mut format_args);
    let node_count = ast.kind.len();
    let mut reused_out = std::mem::take(out);
    let out_est = (node_count / 6).max(32);
    if reused_out.capacity() < out_est {
        reused_out.reserve(out_est);
    }
    let mut resolver = Resolver {
        source: input.source,
        tokens: input.tokens,
        ast,
        contexts: input.contexts,
        subs: &subs,
        format_args: &format_args,
        externs,
        modules: Vec::with_capacity((node_count / 64).max(8)),
        module_of_def: BTreeMap::new(),
        ribs: Vec::with_capacity(64),
        self_allowed: 0,
        out: reused_out,
        children: Vec::with_capacity(32),
        child_stack: Vec::with_capacity(256),
        seg_stack: Vec::with_capacity(32),
        bind_stack: Vec::with_capacity(32),
        visited: Vec::with_capacity(16),
    };
    let root = resolver.new_module(None, None, String::new());
    resolver.module_of_def.insert(String::new(), root);
    let (klo, khi) = resolver.push_kids(ast.root());
    let mut top = Vec::with_capacity(khi - klo);
    for &kid in &resolver.child_stack[klo..khi] {
        if ast.kind[kid as usize].is_item() {
            top.push(kid);
        }
    }
    resolver.child_stack.truncate(klo);
    resolver.collect_items(&top, root, "");
    for item in top {
        resolver.item(item, root, "");
    }
    resolver.out.sort_by_key(|resolution| (resolution.token_lo, resolution.token_hi));
    *out = resolver.out;
}
