use crate::ast::{Ast, N};
use crate::lex::Tokens;
use crate::parse::{Fragment, fragment_end};
use crate::token::{Edition, T};
use nanorust_sim_core::{Canary, armed};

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

#[derive(Clone, Copy, PartialEq, Eq, Default)]
enum IRes {
    Def(&'static str, u32),
    Local(u32),
    Prim(&'static str),
    SelfTy,
    Extern(u32),
    #[default]
    Err,
}

#[inline(always)]
fn hash_str(s: &str) -> u64 {
    let bytes = s.as_bytes();
    let mut h: u64 = 0xcbf29ce484222325;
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
        h = (h ^ word).wrapping_mul(0x517cc1b727220a95);
        i += 8;
    }
    while i < bytes.len() {
        h = (h ^ bytes[i] as u64).wrapping_mul(0x100000001b3);
        i += 1;
    }
    h ^ (h >> 32)
}

#[derive(Clone, Default)]
struct StrMap<'a, V: Copy> {
    keys: Vec<&'a str>,
    vals: Vec<V>,
    len: usize,
}

impl<'a, V: Copy> StrMap<'a, V> {
    #[inline(always)]
    fn get(&self, key: &str) -> Option<V> {
        let cap = self.keys.len();
        if cap == 0 {
            return None;
        }
        let mask = cap - 1;
        let mut idx = (hash_str(key) as usize) & mask;
        loop {
            let k = self.keys[idx];
            if k.is_empty() {
                return None;
            }
            if k == key {
                return Some(self.vals[idx]);
            }
            idx = (idx + 1) & mask;
        }
    }

    fn insert(&mut self, key: &'a str, val: V) {
        if key.is_empty() {
            return;
        }
        let cap = self.keys.len();
        if cap == 0 {
            self.grow(8, val);
        } else if (self.len + 1) * 4 >= cap * 3 {
            self.grow(cap * 2, val);
        }
        let mask = self.keys.len() - 1;
        let mut idx = (hash_str(key) as usize) & mask;
        loop {
            let k = self.keys[idx];
            if k.is_empty() {
                self.keys[idx] = key;
                self.vals[idx] = val;
                self.len += 1;
                return;
            }
            if k == key {
                self.vals[idx] = val;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self, new_cap: usize, dummy: V) {
        let old_keys = std::mem::replace(&mut self.keys, vec![""; new_cap]);
        let old_vals = std::mem::replace(&mut self.vals, vec![dummy; new_cap]);
        let mask = new_cap - 1;
        for (k, v) in old_keys.into_iter().zip(old_vals) {
            if k.is_empty() {
                continue;
            }
            let mut idx = (hash_str(k) as usize) & mask;
            while !self.keys[idx].is_empty() {
                idx = (idx + 1) & mask;
            }
            self.keys[idx] = k;
            self.vals[idx] = v;
        }
    }
}

#[derive(Clone, Copy)]
struct Import<'a> {
    name: &'a str,
    seg_start: u32,
    seg_len: u32,
    glob: bool,
}

#[derive(Clone, Default)]
struct Module<'a> {
    parent: Option<usize>,
    named: usize,
    path_id: u32,
    types: StrMap<'a, IRes>,
    values: StrMap<'a, IRes>,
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

#[inline(always)]
fn primitive(name: &str) -> Option<&'static str> {
    match name.as_bytes() {
        b"bool" => Some("bool"),
        b"char" => Some("char"),
        b"str" => Some("str"),
        b"u8" => Some("u8"),
        b"u16" => Some("u16"),
        b"u32" => Some("u32"),
        b"u64" => Some("u64"),
        b"u128" => Some("u128"),
        b"usize" => Some("usize"),
        b"i8" => Some("i8"),
        b"i16" => Some("i16"),
        b"i32" => Some("i32"),
        b"i64" => Some("i64"),
        b"i128" => Some("i128"),
        b"isize" => Some("isize"),
        b"f32" => Some("f32"),
        b"f64" => Some("f64"),
        _ => None,
    }
}

struct MacroArgs {
    entries: Vec<(u32, u32, u32)>,
    indices: Vec<usize>,
}

impl MacroArgs {
    #[inline(always)]
    fn get(&self, token: u32) -> Option<&[usize]> {
        if self.entries.is_empty() {
            return None;
        }
        let pos = self.entries.binary_search_by_key(&token, |e| e.0).ok()?;
        let (_, start, len) = self.entries[pos];
        Some(&self.indices[start as usize..(start + len) as usize])
    }
}

struct Resolver<'a> {
    source: &'a str,
    tokens: &'a Tokens,
    ast: &'a Ast,
    contexts: &'a [u32],
    subs: &'a [Ast],
    macro_args: &'a MacroArgs,
    externs: &'a dyn Externs,
    modules: Vec<Module<'a>>,
    def_paths: Vec<String>,
    module_of_def: Vec<u32>,
    extern_res: Vec<Res>,
    import_segs: Vec<&'a str>,
    use_seg_stack: Vec<&'a str>,
    type_ribs: Vec<(&'a str, IRes)>,
    value_ribs: Vec<(&'a str, IRes)>,
    type_rib_base: usize,
    value_rib_base: usize,
    self_allowed: usize,
    out: Vec<Resolution>,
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
        let idx = token as usize;
        let lo = self.tokens.start[idx] as usize;
        let hi = self.tokens.end[idx] as usize;
        let text = &self.source[lo..hi];
        let bytes = text.as_bytes();
        if bytes.len() >= 2 && bytes[0] == b'r' && bytes[1] == b'#' {
            &text[2..]
        } else {
            text
        }
    }

    #[inline(always)]
    fn push_kids(&mut self, node: u32) -> (usize, usize) {
        let lo = self.child_stack.len();
        let size = self.ast.size[node as usize];
        if size <= 1 {
            return (lo, lo);
        }
        let start = node + 1 - size;
        let mut cursor = node;
        while cursor > start {
            cursor -= 1;
            self.child_stack.push(cursor);
            cursor -= self.ast.size[cursor as usize] - 1;
        }
        let hi = self.child_stack.len();
        self.child_stack[lo..hi].reverse();
        (lo, hi)
    }

    #[inline(always)]
    fn kind(&self, node: u32) -> N {
        self.ast.kind[node as usize]
    }

    #[inline(always)]
    fn intern_def(&mut self, path: String) -> u32 {
        let id = self.def_paths.len() as u32;
        self.def_paths.push(path);
        self.module_of_def.push(u32::MAX);
        id
    }

    #[inline(always)]
    fn intern_extern(&mut self, res: Res) -> IRes {
        match res {
            Res::Extern(..) => {
                let id = self.extern_res.len() as u32;
                self.extern_res.push(res);
                IRes::Extern(id)
            }
            Res::Def(k, p) => {
                let id = self.intern_def(p);
                IRes::Def(k, id)
            }
            Res::Local(tok) => IRes::Local(tok),
            Res::Prim(p) => IRes::Prim(primitive(&p).unwrap_or("")),
            Res::SelfTy => IRes::SelfTy,
            Res::Err => IRes::Err,
        }
    }

    #[inline(always)]
    fn materialize(&self, res: IRes) -> Res {
        match res {
            IRes::Def(kind, id) => Res::Def(kind, self.def_paths[id as usize].clone()),
            IRes::Local(tok) => Res::Local(tok),
            IRes::Prim(name) => Res::Prim(name.to_string()),
            IRes::SelfTy => Res::SelfTy,
            IRes::Extern(id) => self.extern_res[id as usize].clone(),
            IRes::Err => Res::Err,
        }
    }

    #[inline(always)]
    fn emit_res(&mut self, token_lo: u32, token_hi: u32, res: IRes) {
        let materialized = self.materialize(res);
        self.out.push(Resolution {
            token_lo,
            token_hi,
            res: materialized,
        });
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

    fn new_module(&mut self, parent: Option<usize>, named: Option<usize>, path_id: u32) -> usize {
        let index = self.modules.len();
        self.modules.push(Module {
            parent,
            named: named.unwrap_or(index),
            path_id,
            types: StrMap::default(),
            values: StrMap::default(),
            imports: Vec::new(),
        });
        index
    }

    fn use_tree(&mut self, node: u32, prefix_lo: usize, prefix_hi: usize, module: usize) {
        let (klo, khi) = self.push_kids(node);
        let seg_lo = self.use_seg_stack.len();
        for p in prefix_lo..prefix_hi {
            let s = self.use_seg_stack[p];
            self.use_seg_stack.push(s);
        }
        let mut has_nested = false;
        for i in klo..khi {
            let kid = self.child_stack[i];
            match self.kind(kid) {
                N::Path => {
                    let (pklo, pkhi) = self.push_kids(kid);
                    for j in pklo..pkhi {
                        let seg = self.child_stack[j];
                        if self.kind(seg) == N::PathSeg {
                            let s = self.text(self.ast.lo[seg as usize]);
                            self.use_seg_stack.push(s);
                        }
                    }
                    self.child_stack.truncate(pklo);
                }
                N::UseTree => {
                    has_nested = true;
                }
                _ => {}
            }
        }
        let seg_hi = self.use_seg_stack.len();
        if has_nested {
            for i in klo..khi {
                let kid = self.child_stack[i];
                if self.kind(kid) == N::UseTree {
                    self.use_tree(kid, seg_lo, seg_hi, module);
                }
            }
            self.use_seg_stack.truncate(seg_lo);
            self.child_stack.truncate(klo);
            return;
        }
        self.child_stack.truncate(klo);
        let lo = self.ast.lo[node as usize];
        let hi = self.ast.hi[node as usize];
        let last = hi - 1;
        if self.tokens.kind[last as usize] == T::Star {
            let start = self.import_segs.len() as u32;
            let len = (seg_hi - seg_lo) as u32;
            self.import_segs.extend_from_slice(&self.use_seg_stack[seg_lo..seg_hi]);
            self.use_seg_stack.truncate(seg_lo);
            self.modules[module].imports.push(Import {
                name: "",
                seg_start: start,
                seg_len: len,
                glob: true,
            });
            return;
        }
        let renamed = last > lo && self.tokens.kind[last as usize - 1] == T::KwAs;
        let mut seg_end = seg_hi;
        let mut name = if renamed {
            self.text(last)
        } else if seg_end > seg_lo {
            self.use_seg_stack[seg_end - 1]
        } else {
            ""
        };
        if name == "self" && seg_end - seg_lo >= 2 {
            seg_end -= 1;
            if !renamed {
                name = self.use_seg_stack[seg_end - 1];
            }
        }
        if name != "_" {
            let start = self.import_segs.len() as u32;
            let len = (seg_end - seg_lo) as u32;
            self.import_segs.extend_from_slice(&self.use_seg_stack[seg_lo..seg_end]);
            self.modules[module].imports.push(Import {
                name,
                seg_start: start,
                seg_len: len,
                glob: false,
            });
        }
        self.use_seg_stack.truncate(seg_lo);
    }

    fn collect_items(&mut self, items_lo: usize, items_hi: usize, module: usize, def_prefix_id: u32) {
        for idx in items_lo..items_hi {
            let item = self.child_stack[idx];
            let kind = self.kind(item);
            if kind == N::ItemUse {
                let (klo, khi) = self.push_kids(item);
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::UseTree {
                        self.use_tree(kid, 0, 0, module);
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
                    let ires = self.intern_extern(res);
                    self.modules[module].types.insert(alias, ires);
                }
                continue;
            }
            let Some(name) = self.item_name(item) else { continue };
            let path = join_path(&self.def_paths[def_prefix_id as usize], name);
            let path_id = self.intern_def(path);
            match kind {
                N::ItemFn => {
                    self.modules[module].values.insert(name, IRes::Def("Fn", path_id));
                }
                N::ItemConst => {
                    if name != "_" {
                        self.modules[module].values.insert(name, IRes::Def("Const", path_id));
                    }
                }
                N::ItemStatic => {
                    self.modules[module].values.insert(name, IRes::Def("Static", path_id));
                }
                N::ItemType => {
                    self.modules[module].types.insert(name, IRes::Def("TyAlias", path_id));
                }
                N::ItemUnion => {
                    self.modules[module].types.insert(name, IRes::Def("Union", path_id));
                }
                N::ItemStruct => {
                    let hi = self.ast.hi[item as usize];
                    let (klo, khi) = self.push_kids(item);
                    let mut tuple = self.tokens.kind[hi as usize - 2] == T::CloseParen;
                    let mut named = self.tokens.kind[hi as usize - 1] == T::CloseBrace;
                    for i in klo..khi {
                        let k = self.kind(self.child_stack[i]);
                        if k == N::TupleField {
                            tuple = true;
                        } else if k == N::NamedField {
                            named = true;
                        }
                    }
                    self.child_stack.truncate(klo);
                    self.modules[module].types.insert(name, IRes::Def("Struct", path_id));
                    if tuple {
                        self.modules[module].values.insert(name, IRes::Def("Ctor(Struct,Fn)", path_id));
                    } else if !named {
                        self.modules[module].values.insert(name, IRes::Def("Ctor(Struct,Const)", path_id));
                    }
                }
                N::ItemEnum => {
                    self.modules[module].types.insert(name, IRes::Def("Enum", path_id));
                    let child = self.new_module(Some(module), None, path_id);
                    self.module_of_def[path_id as usize] = child as u32;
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
                        let variant_path = join_path(&self.def_paths[path_id as usize], variant);
                        let v_id = self.intern_def(variant_path);
                        let mut tuple = self.tokens.kind[at as usize + 1] == T::OpenParen;
                        let named = self.tokens.kind[at as usize + 1] == T::OpenBrace;
                        if !tuple {
                            let (vklo, vkhi) = self.push_kids(kid);
                            for j in vklo..vkhi {
                                if self.kind(self.child_stack[j]) == N::TupleField {
                                    tuple = true;
                                    break;
                                }
                            }
                            self.child_stack.truncate(vklo);
                        }
                        self.modules[child].types.insert(variant, IRes::Def("Variant", v_id));
                        if tuple {
                            self.modules[child].values.insert(variant, IRes::Def("Ctor(Variant,Fn)", v_id));
                        } else if !named {
                            self.modules[child].values.insert(variant, IRes::Def("Ctor(Variant,Const)", v_id));
                        }
                    }
                    self.child_stack.truncate(klo);
                }
                N::ItemTrait => {
                    self.modules[module].types.insert(name, IRes::Def("Trait", path_id));
                    let child = self.new_module(Some(module), None, path_id);
                    self.module_of_def[path_id as usize] = child as u32;
                    let (klo, khi) = self.push_kids(item);
                    for i in klo..khi {
                        let kid = self.child_stack[i];
                        let Some(member) = self.item_name(kid) else { continue };
                        let member_path = join_path(&self.def_paths[path_id as usize], member);
                        let m_id = self.intern_def(member_path);
                        match self.kind(kid) {
                            N::ItemFn => {
                                self.modules[child].values.insert(member, IRes::Def("AssocFn", m_id));
                            }
                            N::ItemConst => {
                                self.modules[child].values.insert(member, IRes::Def("AssocConst", m_id));
                            }
                            N::ItemType => {
                                self.modules[child].types.insert(member, IRes::Def("AssocTy", m_id));
                            }
                            _ => {}
                        }
                    }
                    self.child_stack.truncate(klo);
                }
                N::ItemMod => {
                    self.modules[module].types.insert(name, IRes::Def("Mod", path_id));
                    let child = self.new_module(Some(module), None, path_id);
                    self.module_of_def[path_id as usize] = child as u32;
                    let (klo, khi) = self.push_kids(item);
                    let ilo = self.child_stack.len();
                    for i in klo..khi {
                        let kid = self.child_stack[i];
                        if self.kind(kid).is_item() {
                            self.child_stack.push(kid);
                        }
                    }
                    let ihi = self.child_stack.len();
                    if ilo < ihi {
                        self.collect_items(ilo, ihi, child, path_id);
                    }
                    self.child_stack.truncate(klo);
                }
                _ => {}
            }
        }
    }

    fn lookup_in_module(&mut self, module: usize, name: &'a str, ns: Ns) -> Option<IRes> {
        let found = if ns == Ns::Type {
            self.modules[module].types.get(name)
        } else {
            self.modules[module].values.get(name)
        };
        if found.is_some() {
            return found;
        }
        let import_count = self.modules[module].imports.len();
        if import_count == 0 {
            return None;
        }
        if !visited_insert(&mut self.visited, (module, name, ns)) {
            return None;
        }
        for i in 0..import_count {
            let imp = self.modules[module].imports[i];
            if !imp.glob
                && imp.name == name
                && let Some(res) = self.resolve_import(module, imp.seg_start, imp.seg_len, ns)
            {
                return Some(res);
            }
        }
        for i in 0..import_count {
            let imp = self.modules[module].imports[i];
            if imp.glob
                && let Some(target) = self
                    .resolve_import(module, imp.seg_start, imp.seg_len, Ns::Type)
                    .and_then(|res| self.scope_for(res))
                && let Some(res) = self.lookup_scope(target, name, ns)
            {
                return Some(res);
            }
        }
        None
    }

    #[inline(always)]
    fn named_parent(&self, module: usize) -> Option<usize> {
        let named = self.modules[module].named;
        self.modules[named].parent.map(|parent| self.modules[parent].named)
    }

    fn first_segment(&mut self, module: usize, name: &'a str, ns: Ns, single: bool) -> Option<IRes> {
        match name {
            "crate" => return Some(IRes::Def("Mod", 0)),
            "self" if !single || ns == Ns::Type => {
                let named = self.modules[module].named;
                return Some(IRes::Def("Mod", self.modules[named].path_id));
            }
            "super" => {
                return self
                    .named_parent(module)
                    .map(|parent| IRes::Def("Mod", self.modules[parent].path_id));
            }
            _ => {}
        }
        let mut scope = Some(module);
        while let Some(current) = scope {
            if let Some(res) = self.lookup_in_module(current, name, ns) {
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
            return Some(self.intern_extern(res));
        }
        if let Some(res) = self.externs.prelude(name, ns) {
            return Some(self.intern_extern(res));
        }
        if ns == Ns::Type
            && let Some(p) = primitive(name)
        {
            return Some(IRes::Prim(p));
        }
        None
    }

    #[inline(always)]
    fn scope_for(&self, res: IRes) -> Option<Scope> {
        match res {
            IRes::Def("Mod", 0) => Some(Scope::Local(0)),
            IRes::Def("Mod" | "Enum" | "Trait", id) => {
                let m = self.module_of_def[id as usize];
                if m != u32::MAX { Some(Scope::Local(m as usize)) } else { None }
            }
            IRes::Extern(id) => match &self.extern_res[id as usize] {
                Res::Extern(handle, kind, _) if matches!(*kind, "Mod" | "Enum" | "Trait") => Some(Scope::Extern(*handle)),
                _ => None,
            },
            _ => None,
        }
    }

    #[inline(always)]
    fn lookup_scope(&mut self, scope: Scope, name: &'a str, ns: Ns) -> Option<IRes> {
        match scope {
            Scope::Local(module) => self.lookup_in_module(module, name, ns),
            Scope::Extern(handle) => self.externs.child(handle, name, ns).map(|r| self.intern_extern(r)),
        }
    }

    fn resolve_import(&mut self, module: usize, seg_start: u32, seg_len: u32, ns: Ns) -> Option<IRes> {
        let count = seg_len as usize;
        if count == 0 {
            return None;
        }
        let start = seg_start as usize;
        let single = count == 1;
        let first = self.import_segs[start];
        let mut res = self.first_segment(module, first, if single { ns } else { Ns::Type }, false)?;
        for idx in 1..count {
            let target = self.scope_for(res)?;
            let last = idx + 1 == count;
            let seg = self.import_segs[start + idx];
            res = self.lookup_scope(target, seg, if last { ns } else { Ns::Type })?;
        }
        Some(res)
    }

    #[inline(always)]
    fn context(&self, token: u32) -> u32 {
        self.contexts.get(token as usize).copied().unwrap_or(0)
    }

    #[inline]
    fn lexical(&self, name: &str, ns: Ns, token: u32) -> Option<IRes> {
        if ns == Ns::Type {
            if name == "Self" && self.self_allowed > 0 {
                return Some(IRes::SelfTy);
            }
            let slice = &self.type_ribs[self.type_rib_base..];
            if slice.is_empty() {
                return None;
            }
            if armed(Canary::SyntaxResolveOldestLocal) {
                for &(rib_name, res) in slice {
                    if rib_name == name {
                        return Some(res);
                    }
                }
            } else {
                for &(rib_name, res) in slice.iter().rev() {
                    if rib_name == name {
                        return Some(res);
                    }
                }
            }
            return None;
        }
        let slice = &self.value_ribs[self.value_rib_base..];
        if slice.is_empty() {
            return None;
        }
        let hygienic = !armed(Canary::SyntaxResolveIgnoresHygiene) && !self.contexts.is_empty();
        let context = if hygienic { self.context(token) } else { 0 };
        if armed(Canary::SyntaxResolveOldestLocal) {
            for &(rib_name, res) in slice {
                if rib_name == name {
                    if let IRes::Local(binding) = res
                        && hygienic
                        && self.context(binding) != context
                    {
                        continue;
                    }
                    return Some(res);
                }
            }
        } else {
            for &(rib_name, res) in slice.iter().rev() {
                if rib_name == name {
                    if let IRes::Local(binding) = res
                        && hygienic
                        && self.context(binding) != context
                    {
                        continue;
                    }
                    return Some(res);
                }
            }
        }
        None
    }

    #[inline(always)]
    fn is_enum_or_trait(&self, res: IRes) -> bool {
        match res {
            IRes::Def(kind, _) => kind == "Enum" || kind == "Trait",
            IRes::Extern(id) => matches!(&self.extern_res[id as usize], Res::Extern(_, kind, _) if *kind == "Enum" || *kind == "Trait"),
            _ => false,
        }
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
        self.visited.clear();
        let first_ns = if single { ns } else { Ns::Type };
        let mut res = if global {
            self.externs.global(first_name).map(|r| self.intern_extern(r))
        } else {
            self.lexical(first_name, first_ns, first_tok)
                .or_else(|| self.first_segment(module, first_name, first_ns, single))
        }
        .unwrap_or(IRes::Err);
        let mut resolved = 1usize;
        while resolved < seg_count {
            let Some(target) = self.scope_for(res) else { break };
            let last = resolved + 1 == seg_count;
            let seg = self.seg_stack[slo + resolved];
            let seg_name = self.text(self.ast.lo[seg as usize]);
            self.visited.clear();
            match self.lookup_scope(target, seg_name, if last { ns } else { Ns::Type }) {
                Some(next) => res = next,
                None => {
                    if self.is_enum_or_trait(res) {
                        break;
                    }
                    res = IRes::Err;
                    resolved = seg_count;
                    break;
                }
            }
            resolved += 1;
        }
        let lo = self.ast.lo[path as usize];
        let last_seg = self.seg_stack[slo + resolved.min(seg_count) - 1];
        let hi = self.ast.hi[last_seg as usize];
        self.emit_res(lo, hi, res);
        for i in slo..shi {
            let seg = self.seg_stack[i];
            if self.ast.size[seg as usize] > 1 {
                let (sklo, skhi) = self.push_kids(seg);
                for j in sklo..skhi {
                    let kid = self.child_stack[j];
                    self.walk(kid, module);
                }
                self.child_stack.truncate(sklo);
            }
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
                    self.visited.clear();
                    let found = self
                        .lexical(name, Ns::Value, name_token)
                        .or_else(|| self.first_segment(module, name, Ns::Value, true));
                    if let Some(res) = found {
                        let is_const_or_unit = match res {
                            IRes::Def(kind, _) => matches!(kind, "Ctor(Struct,Const)" | "Ctor(Variant,Const)" | "Const" | "AssocConst"),
                            IRes::Extern(id) => matches!(
                                &self.extern_res[id as usize],
                                Res::Extern(_, kind, _) if matches!(*kind, "Ctor(Struct,Const)" | "Ctor(Variant,Const)" | "Const" | "AssocConst")
                            ),
                            _ => false,
                        };
                        if is_const_or_unit {
                            self.emit_res(lo, self.ast.hi[pat as usize], res);
                            self.child_stack.truncate(klo);
                            return;
                        }
                    }
                }
                self.bind_stack.push((name, name_token));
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
                if self.ast.size[pat as usize] <= 1 {
                    return;
                }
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

    #[inline(always)]
    fn commit_bindings(&mut self, blo: usize) {
        for &(name, token) in &self.bind_stack[blo..] {
            self.value_ribs.push((name, IRes::Local(token)));
        }
        self.bind_stack.truncate(blo);
        assert!(self.type_ribs.len() + self.value_ribs.len() < RIBS_MAX);
    }

    fn generics(&mut self, node: u32, owner_id: u32, module: usize) {
        let (klo, khi) = self.push_kids(node);
        for i in klo..khi {
            let kid = self.child_stack[i];
            match self.kind(kid) {
                N::TypeParam => {
                    let lo = crate::spans::skip_outer_attrs(self.tokens, self.ast.lo[kid as usize], self.ast.hi[kid as usize]);
                    let name = self.text(lo);
                    let p = join_path(&self.def_paths[owner_id as usize], name);
                    let pid = self.intern_def(p);
                    self.type_ribs.push((name, IRes::Def("TyParam", pid)));
                }
                N::ConstParam => {
                    let lo = crate::spans::skip_outer_attrs(self.tokens, self.ast.lo[kid as usize], self.ast.hi[kid as usize]);
                    let name = self.text(lo + 1);
                    let p = join_path(&self.def_paths[owner_id as usize], name);
                    let pid = self.intern_def(p);
                    self.value_ribs.push((name, IRes::Def("ConstParam", pid)));
                }
                _ => {}
            }
        }
        for i in klo..khi {
            let kid = self.child_stack[i];
            if self.ast.size[kid as usize] > 1 {
                let (ilo, ihi) = self.push_kids(kid);
                for j in ilo..ihi {
                    let part = self.child_stack[j];
                    self.walk(part, module);
                }
                self.child_stack.truncate(ilo);
            }
        }
        self.child_stack.truncate(klo);
    }

    fn block_module(&mut self, block: u32, module: usize, owner_id: u32) -> usize {
        let (klo, khi) = self.push_kids(block);
        let mut has_stmt_item = false;
        for i in klo..khi {
            if self.kind(self.child_stack[i]) == N::StmtItem {
                has_stmt_item = true;
                break;
            }
        }
        if !has_stmt_item {
            self.child_stack.truncate(klo);
            return module;
        }
        let ilo = self.child_stack.len();
        for i in klo..khi {
            let kid = self.child_stack[i];
            if self.kind(kid) == N::StmtItem {
                let (sklo, skhi) = self.push_kids(kid);
                for j in sklo..skhi {
                    let inner = self.child_stack[j];
                    if self.kind(inner).is_item() {
                        self.child_stack.push(inner);
                    }
                }
                let copied = self.child_stack.len() - skhi;
                if copied > 0 {
                    self.child_stack.copy_within(skhi.., sklo);
                }
                self.child_stack.truncate(sklo + copied);
            }
        }
        let ihi = self.child_stack.len();
        if ilo == ihi {
            self.child_stack.truncate(klo);
            return module;
        }
        let named = self.modules[module].named;
        let child = self.new_module(Some(module), Some(named), owner_id);
        self.modules[child].named = named;
        self.collect_items(ilo, ihi, child, owner_id);
        self.child_stack.truncate(klo);
        child
    }

    fn item(&mut self, item: u32, module: usize, owner_prefix_id: u32) {
        let kind = self.kind(item);
        if matches!(kind, N::ItemUse | N::ItemMacroRules | N::ItemMacCall | N::ItemExternCrate) {
            return;
        }
        let name = self.item_name(item).unwrap_or("");
        let owner_id = if name.is_empty() {
            owner_prefix_id
        } else if let Some(IRes::Def(_, id)) = self.modules[module]
            .types
            .get(name)
            .or_else(|| self.modules[module].values.get(name))
        {
            if kind == N::ItemMod || self.def_paths[owner_prefix_id as usize] == self.def_paths[self.modules[module].path_id as usize] {
                id
            } else {
                let p = join_path(&self.def_paths[owner_prefix_id as usize], name);
                self.intern_def(p)
            }
        } else {
            let p = join_path(&self.def_paths[owner_prefix_id as usize], name);
            self.intern_def(p)
        };
        let t_mark = self.type_ribs.len();
        let v_mark = self.value_ribs.len();
        let saved_self = self.self_allowed;
        let (klo, khi) = self.push_kids(item);
        match kind {
            N::ItemMod => {
                let child = if let Some(IRes::Def("Mod", id)) = self.modules[module].types.get(name) {
                    let m = self.module_of_def[id as usize];
                    if m != u32::MAX { m as usize } else { module }
                } else {
                    module
                };
                let saved_t_base = self.type_rib_base;
                let saved_v_base = self.value_rib_base;
                self.type_rib_base = self.type_ribs.len();
                self.value_rib_base = self.value_ribs.len();
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid).is_item() {
                        self.item(kid, child, owner_id);
                    }
                }
                self.type_rib_base = saved_t_base;
                self.value_rib_base = saved_v_base;
            }
            N::ItemImpl | N::ItemTrait => {
                self.self_allowed += 1;
                let impl_owner_id = if kind == N::ItemTrait { owner_id } else { owner_prefix_id };
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::Generics {
                        self.generics(kid, impl_owner_id, module);
                    }
                }
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    match self.kind(kid) {
                        N::Generics => {}
                        k if k.is_item() => self.item(kid, module, impl_owner_id),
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
                        self.generics(kid, owner_id, module);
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
                            let inner = self.block_module(kid, module, owner_id);
                            self.block(kid, inner, owner_id);
                        }
                        _ => self.walk(kid, module),
                    }
                }
            }
            _ => {
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    if self.kind(kid) == N::Generics {
                        self.generics(kid, owner_id, module);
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
        self.type_ribs.truncate(t_mark);
        self.value_ribs.truncate(v_mark);
        self.self_allowed = saved_self;
    }

    fn block(&mut self, block: u32, module: usize, owner_id: u32) {
        let t_mark = self.type_ribs.len();
        let v_mark = self.value_ribs.len();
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
                                    let child = self.block_module(else_block, module, owner_id);
                                    self.block(else_block, child, owner_id);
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
                    let saved_t_base = self.type_rib_base;
                    let saved_v_base = self.value_rib_base;
                    let saved_t_len = self.type_ribs.len();
                    let saved_v_len = self.value_ribs.len();
                    self.type_rib_base = saved_t_len;
                    self.value_rib_base = saved_v_len;
                    for j in ilo..ihi {
                        let item = self.child_stack[j];
                        if self.kind(item).is_item() {
                            self.item(item, module, owner_id);
                        }
                    }
                    self.type_ribs.truncate(saved_t_len);
                    self.value_ribs.truncate(saved_v_len);
                    self.type_rib_base = saved_t_base;
                    self.value_rib_base = saved_v_base;
                    self.child_stack.truncate(ilo);
                }
                _ => self.walk(stmt, module),
            }
        }
        self.child_stack.truncate(klo);
        self.type_ribs.truncate(t_mark);
        self.value_ribs.truncate(v_mark);
    }

    fn walk(&mut self, node: u32, module: usize) {
        let kind = self.kind(node);
        match kind {
            N::PatMac | N::TyMac | N::MacArgs | N::Attr | N::InnerAttr | N::DocAttr => return,
            N::ExprMac | N::StmtMac => {
                let lo = self.ast.lo[node as usize];
                let hi = self.ast.hi[node as usize];
                let Some(bang) = (lo..hi).find(|&i| self.tokens.kind[i as usize] == T::Bang) else {
                    return;
                };
                let Some(arguments) = self.macro_args.get(bang) else {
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
                let owner_id = self.modules[module].path_id;
                let child = self.block_module(node, module, owner_id);
                self.block(node, child, owner_id);
                return;
            }
            N::ExprLet => {
                self.walk_let(node, module);
                return;
            }
            k if k.is_item() => {
                let owner_id = self.modules[module].path_id;
                self.item(node, module, owner_id);
                return;
            }
            N::Path => {
                self.resolve_path_node(node, Ns::Type, module);
                return;
            }
            N::ExprPath if self.ast.size[node as usize] == 1 => {
                let token = self.ast.lo[node as usize];
                let name = self.text(token);
                self.visited.clear();
                let res = self
                    .lexical(name, Ns::Value, token)
                    .or_else(|| self.first_segment(module, name, Ns::Value, true))
                    .unwrap_or(IRes::Err);
                self.emit_res(token, token + 1, res);
                return;
            }
            _ => {}
        }
        if self.ast.size[node as usize] == 1 {
            return;
        }
        let (klo, khi) = self.push_kids(node);
        match kind {
            N::ExprPath => {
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
                let t_mark = self.type_ribs.len();
                let v_mark = self.value_ribs.len();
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
                self.type_ribs.truncate(t_mark);
                self.value_ribs.truncate(v_mark);
            }
            N::Arm => {
                let t_mark = self.type_ribs.len();
                let v_mark = self.value_ribs.len();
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
                self.type_ribs.truncate(t_mark);
                self.value_ribs.truncate(v_mark);
            }
            N::ExprIf | N::ExprWhile => {
                let t_mark = self.type_ribs.len();
                let v_mark = self.value_ribs.len();
                for i in klo..khi {
                    let kid = self.child_stack[i];
                    match self.kind(kid) {
                        N::ExprLet => self.walk_let(kid, module),
                        N::ExprBinary => self.walk_condition(kid, module),
                        N::Block => {
                            self.walk(kid, module);
                            self.type_ribs.truncate(t_mark);
                            self.value_ribs.truncate(v_mark);
                        }
                        _ => self.walk(kid, module),
                    }
                }
                self.type_ribs.truncate(t_mark);
                self.value_ribs.truncate(v_mark);
            }
            N::ExprFor => {
                let t_mark = self.type_ribs.len();
                let v_mark = self.value_ribs.len();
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
                self.type_ribs.truncate(t_mark);
                self.value_ribs.truncate(v_mark);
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

fn macro_arguments(input: &Input, subs: &mut Vec<Ast>, out: &mut MacroArgs, expanded: bool) {
    let tokens = input.tokens;
    let kinds = &tokens.kind;
    let count = kinds.len();
    if count < 3 {
        return;
    }
    let text = |at: usize| &input.source[tokens.start[at] as usize..tokens.end[at] as usize];
    for bang in 1..count - 1 {
        if kinds[bang] != T::Bang || kinds[bang - 1] != T::Ident || !kinds[bang + 1].is_open() {
            continue;
        }
        let at = bang - 1;
        let len = tokens.end[at] - tokens.start[at];
        let format = matches!(len, 11 | 14 | 17) && FORMAT_MACROS.contains(&text(at));
        if expanded && !format {
            let start = subs.len();
            let mut cursor = bang + 2;
            while cursor < count - 1 && !kinds[cursor].is_close() {
                let mut ast = Ast::default();
                let Some(end) = fragment_end(tokens, input.source, input.edition, cursor, Fragment::Expr, &mut ast) else {
                    break;
                };
                if end <= cursor || !(kinds[end].is_close() || matches!(kinds[end], T::Comma | T::Semi)) {
                    break;
                }
                subs.push(ast);
                if kinds[end].is_close() {
                    break;
                }
                cursor = end + 1;
            }
            let first = out.indices.len() as u32;
            out.indices.extend(start..subs.len());
            out.entries.push((bang as u32, first, (subs.len() - start) as u32));
            continue;
        }
        if !format {
            continue;
        }
        let mut depth = 0usize;
        let mut cursor = at + 2;
        let start_idx = out.indices.len() as u32;
        while cursor < count {
            let kind = kinds[cursor];
            if kind.is_open() {
                depth += 1;
            } else if kind.is_close() {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            } else if kind == T::Comma && depth == 1 {
                let mut start = cursor + 1;
                if kinds[start].is_ident_like() && kinds[start + 1] == T::Eq {
                    start += 2;
                }
                if kinds[start].is_close() {
                    break;
                }
                let mut ast = Ast::default();
                let Some(end) = fragment_end(tokens, input.source, input.edition, start, Fragment::Expr, &mut ast) else {
                    break;
                };
                out.indices.push(subs.len());
                subs.push(ast);
                cursor = end;
                continue;
            }
            cursor += 1;
        }
        let entry_len = out.indices.len() as u32 - start_idx;
        out.entries.push((bang as u32, start_idx, entry_len));
    }
}

pub fn resolve(input: &Input, externs: &dyn Externs, out: &mut Vec<Resolution>) {
    resolve_inner(input, externs, out, false);
}

pub fn resolve_expansion(input: &Input, out: &mut Vec<Resolution>) {
    resolve_inner(input, &NoExterns, out, true);
}

fn resolve_inner(input: &Input, externs: &dyn Externs, out: &mut Vec<Resolution>, expanded: bool) {
    out.clear();
    let ast = input.ast;
    assert!(ast.error.is_none());
    let mut subs = Vec::new();
    let mut macro_args = MacroArgs {
        entries: Vec::new(),
        indices: Vec::new(),
    };
    macro_arguments(input, &mut subs, &mut macro_args, expanded);
    let node_count = ast.kind.len();
    let mut reused_out = std::mem::take(out);
    let out_est = (node_count / 6).max(32);
    if reused_out.capacity() < out_est {
        reused_out.reserve(out_est);
    }
    let mut def_paths = Vec::with_capacity((node_count / 32).max(16));
    let mut module_of_def = Vec::with_capacity((node_count / 32).max(16));
    def_paths.push(String::new());
    module_of_def.push(0);
    let mut resolver = Resolver {
        source: input.source,
        tokens: input.tokens,
        ast,
        contexts: input.contexts,
        subs: &subs,
        macro_args: &macro_args,
        externs,
        modules: Vec::with_capacity((node_count / 64).max(8)),
        def_paths,
        module_of_def,
        extern_res: Vec::new(),
        import_segs: Vec::with_capacity(64),
        use_seg_stack: Vec::with_capacity(16),
        type_ribs: Vec::with_capacity(32),
        value_ribs: Vec::with_capacity(64),
        type_rib_base: 0,
        value_rib_base: 0,
        self_allowed: 0,
        out: reused_out,
        child_stack: Vec::with_capacity(256),
        seg_stack: Vec::with_capacity(32),
        bind_stack: Vec::with_capacity(32),
        visited: Vec::with_capacity(16),
    };
    let root = resolver.new_module(None, None, 0);
    let (klo, khi) = resolver.push_kids(ast.root());
    let top_lo = resolver.child_stack.len();
    for i in klo..khi {
        let kid = resolver.child_stack[i];
        if ast.kind[kid as usize].is_item() {
            resolver.child_stack.push(kid);
        }
    }
    let top_hi = resolver.child_stack.len();
    resolver.collect_items(top_lo, top_hi, root, 0);
    for i in top_lo..top_hi {
        let item = resolver.child_stack[i];
        resolver.item(item, root, 0);
    }
    resolver.child_stack.truncate(klo);
    if !resolver.out.is_sorted_by_key(|r| (r.token_lo, r.token_hi)) {
        resolver.out.sort_by_key(|r| (r.token_lo, r.token_hi));
    }
    *out = resolver.out;
}
