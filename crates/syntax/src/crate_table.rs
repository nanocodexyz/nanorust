use crate::File;
use crate::ast::N;
use crate::hash::{Hasher, hash_bytes};
use crate::identity::{self, Change, Item};
use crate::token::{Edition, T};
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeSet;

pub const RECORD_MAGIC: [u8; 8] = *b"NRSYNID1";
pub const RECORD_VERSION: u32 = 1;
pub const HEADER_BYTES: usize = 64;
pub const FILE_BYTES: usize = 24;
pub const ENTRY_BYTES: usize = 72;
pub const FILE_KEY: &str = "#file";
pub const MODULE_DEPTH_MAX: usize = 64;
pub const FILES_MAX: usize = 1 << 20;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TableError {
    Parse { path: String, offset: u32, what: &'static str },
    TooDeep { path: String },
    TooManyFiles,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordError {
    Short,
    Magic,
    Version(u32),
    Bounds,
    Utf8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub key: String,
    pub kind: N,
    pub file: u32,
    pub anchor: u32,
    pub interface: u128,
    pub body: u128,
    pub layout: u128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFile {
    pub path: String,
    pub content: u128,
    pub present: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub root: String,
    pub edition: Edition,
    pub cfg: String,
    pub files: Vec<SourceFile>,
    pub entries: Vec<Entry>,
    pub literal_includes: Option<BTreeSet<String>>,
}

struct Pending {
    path: String,
    prefix: String,
    dir: String,
    depth: usize,
}

pub fn normalize(path: &str) -> String {
    let absolute = path.starts_with('/');
    let mut parts: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                if parts.last().is_some_and(|last| *last != "..") {
                    parts.pop();
                } else if !absolute {
                    parts.push("..");
                }
            }
            _ => parts.push(part),
        }
    }
    let joined = parts.join("/");
    if absolute { format!("/{joined}") } else { joined }
}

fn join(dir: &str, name: &str) -> String {
    if name.starts_with('/') {
        return name.to_string();
    }
    if dir.is_empty() {
        name.to_string()
    } else {
        format!("{dir}/{name}")
    }
}

fn parent(path: &str) -> &str {
    match path.rfind('/') {
        Some(at) => &path[..at],
        None => "",
    }
}

fn unquote(text: &str) -> String {
    if let Some(raw) = text.strip_prefix('r') {
        let hashes = raw.bytes().take_while(|&b| b == b'#').count();
        let end = raw.len().saturating_sub(hashes + 1);
        return raw.get(hashes + 1..end).unwrap_or("").to_string();
    }
    let inner = text.strip_prefix('"').and_then(|rest| rest.strip_suffix('"')).unwrap_or(text);
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some(other) => out.push(other),
                None => {}
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn path_attribute(source: &str, file: &File, item: &Item) -> Option<String> {
    let mut direct = Vec::new();
    let mut conditional = Vec::new();
    attribute_paths(
        source,
        file,
        item.token_lo as usize,
        attributes_end(file, item),
        &mut direct,
        &mut conditional,
    );
    direct.into_iter().next()
}

fn module_name(source: &str, file: &File, item: &Item) -> String {
    let tokens = &file.tokens;
    let mut at = item.token_lo as usize;
    while at < item.token_hi as usize {
        if tokens.kind[at] == T::KwMod {
            let name = &source[tokens.start[at + 1] as usize..tokens.end[at + 1] as usize];
            return name.strip_prefix("r#").unwrap_or(name).to_string();
        }
        at += 1;
    }
    String::new()
}

fn out_of_line(file: &File, item: &Item) -> bool {
    item.kind == N::ItemMod && file.tokens.kind[item.token_hi as usize - 1] == T::Semi
}

pub trait Sources {
    fn read(&mut self, path: &str) -> Option<Vec<u8>>;
    fn exists(&mut self, path: &str) -> bool;
}

struct Declaration {
    key: String,
    name: String,
    direct: Vec<String>,
    conditional: Vec<String>,
    inline: Vec<String>,
    from_macro_rules: bool,
}

fn attribute_paths(source: &str, file: &File, lo: usize, hi: usize, direct: &mut Vec<String>, conditional: &mut Vec<String>) {
    let tokens = &file.tokens;
    let text = |at: usize| &source[tokens.start[at] as usize..tokens.end[at] as usize];
    let mut at = lo;
    while at + 1 < hi {
        if tokens.kind[at] != T::Pound || tokens.kind[at + 1] != T::OpenBracket {
            at += 1;
            continue;
        }
        let start = at + 2;
        let mut depth = 0u32;
        let mut end = at + 1;
        while end < hi {
            let kind = tokens.kind[end];
            if kind.is_open() {
                depth += 1;
            } else if kind.is_close() {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            end += 1;
        }
        if start + 2 < end
            && tokens.kind[start] == T::Ident
            && text(start) == "path"
            && tokens.kind[start + 1] == T::Eq
            && matches!(tokens.kind[start + 2], T::Str | T::RawStr)
        {
            direct.push(unquote(text(start + 2)));
        } else if start < end && tokens.kind[start] == T::Ident && text(start) == "cfg_attr" {
            for inner in start..end.saturating_sub(2) {
                if tokens.kind[inner] == T::Ident
                    && text(inner) == "path"
                    && tokens.kind[inner + 1] == T::Eq
                    && matches!(tokens.kind[inner + 2], T::Str | T::RawStr)
                    && matches!(tokens.kind[inner - 1], T::Comma)
                {
                    conditional.push(unquote(text(inner + 2)));
                }
            }
        }
        at = end + 1;
    }
}

fn attributes_end(file: &File, item: &Item) -> usize {
    crate::spans::skip_outer_attrs(&file.tokens, item.token_lo, item.token_hi) as usize
}

fn attributes_start(file: &File, lo: usize, mut at: usize) -> usize {
    let tokens = &file.tokens;
    if at > lo && tokens.kind[at - 1] == T::CloseParen && at >= lo + 2 {
        let mut back = at - 1;
        while back > lo && tokens.kind[back] != T::OpenParen {
            back -= 1;
        }
        if back > lo && tokens.kind[back - 1] == T::KwPub {
            at = back - 1;
        }
    } else if at > lo && tokens.kind[at - 1] == T::KwPub {
        at -= 1;
    }
    while at > lo + 1 && tokens.kind[at - 1] == T::CloseBracket {
        let mut depth = 0u32;
        let mut back = at - 1;
        loop {
            let kind = tokens.kind[back];
            if kind.is_close() {
                depth += 1;
            } else if kind.is_open() {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            if back == lo {
                return at;
            }
            back -= 1;
        }
        if back > lo && tokens.kind[back - 1] == T::Pound {
            at = back - 1;
        } else {
            break;
        }
    }
    at
}

fn inline_components(source: &str, file: &File, items: &[Item], mut ancestor: u32) -> Vec<String> {
    let mut inline = Vec::new();
    while ancestor != 0 && ancestor != identity::ROOT {
        let outer = &items[ancestor as usize];
        if outer.kind == N::ItemMod {
            inline.push(path_attribute(source, file, outer).unwrap_or_else(|| module_name(source, file, outer)));
        }
        ancestor = outer.parent;
    }
    inline.reverse();
    inline
}

fn macro_modules(source: &str, file: &File, items: &[Item], item: &Item, out: &mut Vec<Declaration>) {
    let tokens = &file.tokens;
    let text = |at: usize| &source[tokens.start[at] as usize..tokens.end[at] as usize];
    let parent_key = if item.parent == 0 || item.parent == identity::ROOT {
        String::new()
    } else {
        format!("{}::", items[item.parent as usize].key)
    };
    let inline = inline_components(source, file, items, item.parent);
    let lo = item.token_lo as usize;
    let hi = item.token_hi as usize;
    for at in lo..hi.saturating_sub(2) {
        if tokens.kind[at] != T::KwMod || !matches!(tokens.kind[at + 1], T::Ident | T::RawIdent) || tokens.kind[at + 2] != T::Semi {
            continue;
        }
        let name = text(at + 1);
        let name = name.strip_prefix("r#").unwrap_or(name).to_string();
        let mut direct = Vec::new();
        let mut conditional = Vec::new();
        attribute_paths(source, file, attributes_start(file, lo, at), at, &mut direct, &mut conditional);
        out.push(Declaration {
            key: format!("{parent_key}mod {name}"),
            name,
            direct,
            conditional,
            inline: inline.clone(),
            from_macro_rules: item.kind == N::ItemMacroRules,
        });
    }
}

fn literal_includes(source: &str, file: &File, out: &mut Vec<String>) -> bool {
    let tokens = &file.tokens;
    let text = |at: usize| &source[tokens.start[at] as usize..tokens.end[at] as usize];
    let mut resolved = true;
    for at in 0..tokens.kind.len().saturating_sub(2) {
        if !matches!(tokens.kind[at], T::Ident | T::RawIdent) || tokens.kind[at + 1] != T::Bang {
            continue;
        }
        let name = text(at).trim_start_matches("r#");
        if !matches!(name, "include" | "include_str" | "include_bytes") {
            continue;
        }
        let args = &tokens.kind[at + 2..];
        if name == "include" {
            resolved = false;
        }
        if let [open, T::Str | T::RawStr, tail @ ..] = args
            && open.is_open()
            && tail
                .strip_prefix(&[T::Comma])
                .unwrap_or(tail)
                .first()
                .is_some_and(|kind| kind.is_close())
            && (args[1] == T::RawStr || !text(at + 3).contains('\\'))
        {
            out.push(unquote(text(at + 3)));
        } else {
            resolved = false;
        }
    }
    resolved
}

fn unique(seen: &mut std::collections::BTreeMap<String, u32>, key: String) -> String {
    let count = seen.entry(key.clone()).or_insert(0);
    *count += 1;
    if *count == 1 { key } else { format!("{key} #{count}") }
}

pub fn build(root: &str, edition: Edition, cfg: &str, sources: &mut dyn Sources) -> Result<Table, TableError> {
    let root = normalize(root);
    let mut table = Table {
        root: root.clone(),
        edition,
        cfg: cfg.to_string(),
        files: Vec::new(),
        entries: Vec::new(),
        literal_includes: Some(BTreeSet::new()),
    };
    let mut queue = vec![Pending {
        path: root.clone(),
        prefix: String::new(),
        dir: parent(&root).to_string(),
        depth: 0,
    }];
    let mut seen = std::collections::BTreeMap::new();
    let mut file = File::default();
    let mut items: Vec<Item> = Vec::new();
    let mut declarations: Vec<Declaration> = Vec::new();
    let mut includes: Vec<String> = Vec::new();
    let mut next = 0;
    while next < queue.len() {
        if table.files.len() >= FILES_MAX {
            return Err(TableError::TooManyFiles);
        }
        let pending = &queue[next];
        next += 1;
        let (path, prefix, dir, depth) = (pending.path.clone(), pending.prefix.clone(), pending.dir.clone(), pending.depth);
        let index = table.files.len() as u32;
        let bytes = match sources.read(&path) {
            Some(bytes) => bytes,
            None => {
                table.files.push(SourceFile {
                    path,
                    content: 0,
                    present: false,
                });
                continue;
            }
        };
        table.files.push(SourceFile {
            path: path.clone(),
            content: hash_bytes(&bytes),
            present: true,
        });
        let source = match String::from_utf8(bytes) {
            Ok(source) => source,
            Err(_) => {
                return Err(TableError::Parse {
                    path,
                    offset: 0,
                    what: "file is not UTF-8",
                });
            }
        };
        if let Some(error) = file.parse(&source, edition) {
            let offset = file.tokens.start.get(error.token as usize).copied().unwrap_or(source.len() as u32);
            return Err(TableError::Parse {
                path,
                offset,
                what: error.what,
            });
        }
        identity::items(&source, &file.tokens, &file.ast, &mut items);
        declarations.clear();
        for item in &items {
            let key = if item.key.is_empty() {
                format!("{prefix}{FILE_KEY}")
            } else {
                format!("{prefix}{}", item.key)
            };
            let key = unique(&mut seen, key);
            table.entries.push(Entry {
                key: key.clone(),
                kind: item.kind,
                file: index,
                anchor: item.anchor,
                interface: item.interface,
                body: item.body,
                layout: item.layout,
            });
            if out_of_line(&file, item) {
                let mut direct = Vec::new();
                let mut conditional = Vec::new();
                attribute_paths(
                    &source,
                    &file,
                    item.token_lo as usize,
                    attributes_end(&file, item),
                    &mut direct,
                    &mut conditional,
                );
                declarations.push(Declaration {
                    key: key[prefix.len()..].to_string(),
                    name: module_name(&source, &file, item),
                    direct,
                    conditional,
                    inline: inline_components(&source, &file, &items, item.parent),
                    from_macro_rules: false,
                });
            } else if item.kind == N::ItemMacCall || item.kind == N::ItemMacroRules {
                let start = declarations.len();
                macro_modules(&source, &file, &items, item, &mut declarations);
                for declaration in &mut declarations[start..] {
                    let key = unique(&mut seen, format!("{prefix}{}", declaration.key));
                    let mut hasher = Hasher::new();
                    hasher.bytes(declaration.name.as_bytes());
                    for path in declaration.direct.iter().chain(&declaration.conditional) {
                        hasher.bytes(path.as_bytes());
                    }
                    table.entries.push(Entry {
                        key: key.clone(),
                        kind: N::ItemMod,
                        file: index,
                        anchor: item.anchor,
                        interface: hasher.finish(),
                        body: 0,
                        layout: 0,
                    });
                    declaration.key = key[prefix.len()..].to_string();
                }
            }
        }
        let file_dir = parent(&path).to_string();
        includes.clear();
        if !literal_includes(&source, &file, &mut includes) {
            table.literal_includes = None;
        }
        for include in &includes {
            let included = normalize(&join(&file_dir, include));
            if let Some(paths) = &mut table.literal_includes {
                paths.insert(included.clone());
            }
            let content = sources.read(&included).map(|bytes| hash_bytes(&bytes));
            let key = unique(&mut seen, format!("{prefix}#include {include}"));
            table.entries.push(Entry {
                key,
                kind: N::ItemMacCall,
                file: index,
                anchor: 0,
                interface: content.unwrap_or(0),
                body: 0,
                layout: 0,
            });
            table.files.push(SourceFile {
                path: included,
                content: content.unwrap_or(0),
                present: content.is_some(),
            });
        }
        for declaration in &declarations {
            if depth + 1 >= MODULE_DEPTH_MAX {
                return Err(TableError::TooDeep { path });
            }
            let mut inline_dir = dir.clone();
            for component in &declaration.inline {
                inline_dir = join(&inline_dir, component);
            }
            let name = &declaration.name;
            let base = if declaration.inline.is_empty() {
                file_dir.clone()
            } else {
                inline_dir.clone()
            };
            let mut candidates: Vec<(String, String)> = Vec::new();
            for attribute in declaration.direct.iter().chain(&declaration.conditional) {
                let child = normalize(&join(&base, attribute));
                let child_dir = parent(&child).to_string();
                candidates.push((child, child_dir));
            }
            if declaration.direct.is_empty() {
                let mut dirs = vec![inline_dir.clone()];
                if declaration.from_macro_rules {
                    dirs.push(parent(&table.root).to_string());
                }
                for module_dir in dirs {
                    let flat = normalize(&join(&module_dir, &format!("{name}.rs")));
                    let nested = normalize(&join(&module_dir, &format!("{name}/mod.rs")));
                    let child_dir = if armed(Canary::SyntaxModuleDirIgnoresParent) {
                        module_dir.clone()
                    } else {
                        normalize(&join(&module_dir, name))
                    };
                    let child = if sources.exists(&flat) || !sources.exists(&nested) {
                        flat
                    } else {
                        nested
                    };
                    candidates.push((child, child_dir));
                }
            }
            let mut walked = 0;
            for (child, child_dir) in &candidates {
                if !sources.exists(child) || queue.iter().any(|pending| pending.path == *child) {
                    continue;
                }
                let module_prefix = if walked == 0 {
                    format!("{prefix}{}::", declaration.key)
                } else {
                    format!("{prefix}{}[{child}]::", declaration.key)
                };
                queue.push(Pending {
                    path: child.clone(),
                    prefix: module_prefix,
                    dir: child_dir.clone(),
                    depth: depth + 1,
                });
                walked += 1;
            }
            if walked == 0 && !candidates.is_empty() && !queue.iter().any(|pending| pending.path == candidates[0].0) {
                let (child, child_dir) = candidates[0].clone();
                queue.push(Pending {
                    path: child,
                    prefix: format!("{prefix}{}::", declaration.key),
                    dir: child_dir,
                    depth: depth + 1,
                });
            }
        }
    }
    table.entries.sort_by(|a, b| a.key.cmp(&b.key));
    Ok(table)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    pub at: u32,
    pub file: u32,
    pub offset: u32,
    pub len: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Splice {
    pub file: u32,
    pub semi: u32,
    pub child: u32,
    pub open: u32,
    pub close: u32,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CrateSource {
    pub text: String,
    pub files: Vec<String>,
    pub segments: Vec<Segment>,
    pub texts: Vec<String>,
    pub ranges: Vec<(u32, u32)>,
    pub splices: Vec<Splice>,
    pub module_paths: Vec<Vec<String>>,
}

impl CrateSource {
    pub fn locate(&self, at: u32) -> Option<(u32, u32)> {
        let index = self.segments.partition_point(|segment| segment.at <= at).checked_sub(1)?;
        let segment = self.segments[index];
        (at < segment.at + segment.len).then_some((segment.file, segment.offset + at - segment.at))
    }
}

pub fn inline_crate(root: &str, edition: Edition, sources: &mut dyn Sources) -> Result<CrateSource, TableError> {
    let root = normalize(root);
    let mut out = CrateSource::default();
    inline_file(&root, parent(&root), &[], edition, 0, sources, &mut out)?;
    Ok(out)
}

fn copy_segment(out: &mut CrateSource, file: u32, source: &str, lo: usize, hi: usize) {
    if hi > lo {
        out.segments.push(Segment {
            at: out.text.len() as u32,
            file,
            offset: lo as u32,
            len: (hi - lo) as u32,
        });
        out.text.push_str(&source[lo..hi]);
    }
}

fn module_ident(source: &str, file: &File, lo: u32, hi: u32) -> String {
    let tokens = &file.tokens;
    let mut at = lo as usize;
    while at + 1 < hi as usize {
        if tokens.kind[at] == T::KwMod {
            return source[tokens.start[at + 1] as usize..tokens.end[at + 1] as usize].to_string();
        }
        at += 1;
    }
    String::new()
}

struct InlineMod {
    lo: u32,
    hi: u32,
    inline_dirs: Vec<String>,
    inline_idents: Vec<String>,
}

fn collect_out_of_line_mods(
    source: &str,
    file: &File,
    node: u32,
    dirs: &mut Vec<String>,
    idents: &mut Vec<String>,
    out: &mut Vec<InlineMod>,
) {
    let mut children = Vec::new();
    file.ast.children(node, &mut children);
    for child in children {
        let kind = file.ast.kind[child as usize];
        if kind == N::ItemMod {
            let lo = file.ast.lo[child as usize];
            let hi = file.ast.hi[child as usize];
            if hi > lo && file.tokens.kind[hi as usize - 1] == T::Semi {
                out.push(InlineMod {
                    lo,
                    hi,
                    inline_dirs: dirs.clone(),
                    inline_idents: idents.clone(),
                });
            } else {
                let ident = module_ident(source, file, lo, hi);
                let plain = ident.strip_prefix("r#").unwrap_or(&ident).to_string();
                let mut direct = Vec::new();
                let mut conditional = Vec::new();
                let attrs_end = crate::spans::skip_outer_attrs(&file.tokens, lo, hi) as usize;
                attribute_paths(source, file, lo as usize, attrs_end, &mut direct, &mut conditional);
                dirs.push(direct.into_iter().next().unwrap_or(plain));
                idents.push(ident);
                collect_out_of_line_mods(source, file, child, dirs, idents, out);
                dirs.pop();
                idents.pop();
            }
        }
    }
}

fn inline_file(
    path: &str,
    dir: &str,
    module_path: &[String],
    edition: Edition,
    depth: usize,
    sources: &mut dyn Sources,
    out: &mut CrateSource,
) -> Result<(), TableError> {
    if depth >= MODULE_DEPTH_MAX {
        return Err(TableError::TooDeep { path: path.to_string() });
    }
    if out.files.len() >= FILES_MAX {
        return Err(TableError::TooManyFiles);
    }
    let index = out.files.len() as u32;
    out.files.push(path.to_string());
    out.texts.push(String::new());
    out.ranges.push((out.text.len() as u32, 0));
    out.module_paths.push(module_path.to_vec());
    let bytes = sources.read(path).unwrap_or_default();
    let source = String::from_utf8(bytes).map_err(|_| TableError::Parse {
        path: path.to_string(),
        offset: 0,
        what: "file is not UTF-8",
    })?;
    let mut file = File::default();
    if let Some(error) = file.parse(&source, edition) {
        return Err(TableError::Parse {
            path: path.to_string(),
            offset: file.tokens.start.get(error.token as usize).copied().unwrap_or(source.len() as u32),
            what: error.what,
        });
    }
    let source = source.as_str();
    let mut declarations = Vec::new();
    let mut dirs = Vec::new();
    let mut idents = Vec::new();
    collect_out_of_line_mods(source, &file, file.ast.root(), &mut dirs, &mut idents, &mut declarations);
    declarations.sort_by_key(|item| item.lo);
    let mut cursor = 0usize;
    for item in declarations {
        let ident = module_ident(source, &file, item.lo, item.hi);
        let name = ident.strip_prefix("r#").unwrap_or(&ident);
        let mut direct = Vec::new();
        let mut conditional = Vec::new();
        let attrs_end = crate::spans::skip_outer_attrs(&file.tokens, item.lo, item.hi) as usize;
        attribute_paths(source, &file, item.lo as usize, attrs_end, &mut direct, &mut conditional);
        let mut module_dir = dir.to_string();
        for component in &item.inline_dirs {
            module_dir = join(&module_dir, component);
        }
        let base = if item.inline_dirs.is_empty() {
            parent(path)
        } else {
            module_dir.as_str()
        };
        let mut chosen = None;
        for attribute in direct.iter().chain(&conditional) {
            let child = normalize(&join(base, attribute));
            if sources.exists(&child) {
                let child_dir = parent(&child).to_string();
                chosen = Some((child, child_dir));
                break;
            }
        }
        if chosen.is_none() && direct.is_empty() {
            let flat = normalize(&join(&module_dir, &format!("{name}.rs")));
            let nested = normalize(&join(&module_dir, &format!("{name}/mod.rs")));
            let child = if sources.exists(&flat) || !sources.exists(&nested) {
                flat
            } else {
                nested
            };
            let child_dir = if armed(Canary::SyntaxModuleDirIgnoresParent) {
                module_dir.clone()
            } else {
                normalize(&join(&module_dir, name))
            };
            if sources.exists(&child) {
                chosen = Some((child, child_dir));
            }
        }
        let Some((child, child_dir)) = chosen else {
            continue;
        };
        if out.files.contains(&child) {
            continue;
        }
        let mut child_mod_path = module_path.to_vec();
        child_mod_path.extend(item.inline_idents);
        child_mod_path.push(ident);
        let semi = item.hi as usize - 1;
        copy_segment(out, index, source, cursor, file.tokens.start[semi] as usize);
        let open = out.text.len() as u32;
        let child_index = out.files.len() as u32;
        out.text.push_str(
            "{
",
        );
        inline_file(&child, &child_dir, &child_mod_path, edition, depth + 1, sources, out)?;
        out.text.push_str(
            "
}",
        );
        out.splices.push(Splice {
            file: index,
            semi: file.tokens.start[semi],
            child: child_index,
            open,
            close: out.text.len() as u32 - 1,
        });
        cursor = file.tokens.end[semi] as usize;
    }
    copy_segment(out, index, source, cursor, source.len());
    out.ranges[index as usize].1 = out.text.len() as u32;
    out.texts[index as usize] = source.to_string();
    Ok(())
}

fn put32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put128(out: &mut Vec<u8>, value: u128) {
    out.extend_from_slice(&value.to_le_bytes());
}

pub fn identity_of(root: &str, edition: Edition, cfg: &str) -> u128 {
    let mut hasher = Hasher::new();
    hasher.bytes(root.as_bytes());
    hasher.word(edition as u64);
    hasher.bytes(cfg.as_bytes());
    hasher.finish()
}

pub fn encode(table: &Table, out: &mut Vec<u8>) {
    out.clear();
    let mut strings: Vec<u8> = Vec::new();
    let mut intern = |text: &str| -> (u32, u32) {
        let offset = strings.len() as u32;
        strings.extend_from_slice(text.as_bytes());
        (offset, text.len() as u32)
    };
    let (root_offset, root_len) = intern(&table.root);
    let (cfg_offset, cfg_len) = intern(&table.cfg);
    let files: Vec<(u32, u32)> = table.files.iter().map(|file| intern(&file.path)).collect();
    let keys: Vec<(u32, u32)> = table.entries.iter().map(|entry| intern(&entry.key)).collect();
    let strings_offset = HEADER_BYTES + FILE_BYTES * table.files.len() + ENTRY_BYTES * table.entries.len();
    out.reserve(strings_offset + strings.len());
    out.extend_from_slice(&RECORD_MAGIC);
    put32(out, RECORD_VERSION);
    put32(out, table.edition as u32);
    put128(out, identity_of(&table.root, table.edition, &table.cfg));
    put32(out, table.files.len() as u32);
    put32(out, table.entries.len() as u32);
    put32(out, strings_offset as u32);
    put32(out, strings.len() as u32);
    put32(out, root_offset);
    put32(out, root_len);
    put32(out, cfg_offset);
    put32(out, cfg_len);
    assert!(out.len() == HEADER_BYTES);
    for (file, (offset, len)) in table.files.iter().zip(&files) {
        put32(out, *offset);
        put32(out, *len | if file.present { 0 } else { 1 << 31 });
        put128(out, file.content);
    }
    for (entry, (offset, len)) in table.entries.iter().zip(&keys) {
        put32(out, *offset);
        put32(out, *len);
        put32(out, entry.kind as u32);
        put32(out, entry.file);
        put32(out, entry.anchor);
        put32(out, 0);
        put128(out, entry.interface);
        put128(out, entry.body);
        put128(out, entry.layout);
    }
    assert!(out.len() == strings_offset);
    out.extend_from_slice(&strings);
}

#[derive(Clone, Copy)]
pub struct Record<'a> {
    bytes: &'a [u8],
    files: usize,
    entries: usize,
    strings: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EntryView<'a> {
    pub key: &'a str,
    pub kind: u32,
    pub file: u32,
    pub anchor: u32,
    pub interface: u128,
    pub body: u128,
    pub layout: u128,
}

fn get32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4 bytes"))
}

fn get128(bytes: &[u8], at: usize) -> u128 {
    u128::from_le_bytes(bytes[at..at + 16].try_into().expect("16 bytes"))
}

impl<'a> Record<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Record<'a>, RecordError> {
        if bytes.len() < HEADER_BYTES {
            return Err(RecordError::Short);
        }
        if bytes[..8] != RECORD_MAGIC {
            return Err(RecordError::Magic);
        }
        let version = get32(bytes, 8);
        if version != RECORD_VERSION {
            return Err(RecordError::Version(version));
        }
        let files = get32(bytes, 32) as usize;
        let entries = get32(bytes, 36) as usize;
        let strings = get32(bytes, 40) as usize;
        let strings_len = get32(bytes, 44) as usize;
        if strings != HEADER_BYTES + FILE_BYTES * files + ENTRY_BYTES * entries || strings + strings_len != bytes.len() {
            return Err(RecordError::Bounds);
        }
        let record = Record {
            bytes,
            files,
            entries,
            strings,
        };
        for at in 0..files {
            let base = HEADER_BYTES + FILE_BYTES * at;
            record.string(get32(bytes, base), get32(bytes, base + 4) & !(1 << 31))?;
        }
        for at in 0..entries {
            let base = HEADER_BYTES + FILE_BYTES * files + ENTRY_BYTES * at;
            record.string(get32(bytes, base), get32(bytes, base + 4))?;
        }
        record.string(get32(bytes, 48), get32(bytes, 52))?;
        record.string(get32(bytes, 56), get32(bytes, 60))?;
        Ok(record)
    }

    fn string(&self, offset: u32, len: u32) -> Result<&'a str, RecordError> {
        let start = self.strings + offset as usize;
        let end = start + len as usize;
        if end > self.bytes.len() {
            return Err(RecordError::Bounds);
        }
        std::str::from_utf8(&self.bytes[start..end]).map_err(|_| RecordError::Utf8)
    }

    pub fn identity(&self) -> u128 {
        get128(self.bytes, 16)
    }

    pub fn root(&self) -> &'a str {
        self.string(get32(self.bytes, 48), get32(self.bytes, 52)).expect("validated")
    }

    pub fn file_count(&self) -> usize {
        self.files
    }

    pub fn entry_count(&self) -> usize {
        self.entries
    }

    pub fn file(&self, at: usize) -> (&'a str, u128, bool) {
        assert!(at < self.files);
        let base = HEADER_BYTES + FILE_BYTES * at;
        let len = get32(self.bytes, base + 4);
        let path = self.string(get32(self.bytes, base), len & !(1 << 31)).expect("validated");
        (path, get128(self.bytes, base + 8), len >> 31 == 0)
    }

    pub fn entry(&self, at: usize) -> EntryView<'a> {
        assert!(at < self.entries);
        let base = HEADER_BYTES + FILE_BYTES * self.files + ENTRY_BYTES * at;
        let b = self.bytes;
        EntryView {
            key: self.string(get32(b, base), get32(b, base + 4)).expect("validated"),
            kind: get32(b, base + 8),
            file: get32(b, base + 12),
            anchor: get32(b, base + 16),
            interface: get128(b, base + 24),
            body: get128(b, base + 40),
            layout: get128(b, base + 56),
        }
    }

    pub fn same_files(&self, other: &Record) -> bool {
        self.files == other.files && (0..self.files).all(|at| self.file(at) == other.file(at))
    }
}

fn compare(old: &EntryView, new: &EntryView) -> Change {
    if old.interface != new.interface || old.kind != new.kind {
        Change::Interface
    } else if old.body != new.body {
        Change::Body
    } else if old.layout != new.layout {
        Change::Layout
    } else if old.anchor != new.anchor || old.file != new.file {
        Change::Moved
    } else {
        Change::Unchanged
    }
}

pub fn diff<'a>(old: &Record<'a>, new: &Record<'a>, out: &mut Vec<(&'a str, Change)>) {
    out.clear();
    let (mut a, mut b) = (0, 0);
    while a < old.entry_count() || b < new.entry_count() {
        let left = (a < old.entry_count()).then(|| old.entry(a));
        let right = (b < new.entry_count()).then(|| new.entry(b));
        match (left, right) {
            (Some(left), Some(right)) if left.key == right.key => {
                let change = compare(&left, &right);
                if change != Change::Unchanged {
                    out.push((right.key, change));
                }
                a += 1;
                b += 1;
            }
            (Some(left), Some(right)) if left.key < right.key => {
                out.push((left.key, Change::Removed));
                a += 1;
            }
            (Some(left), None) => {
                out.push((left.key, Change::Removed));
                a += 1;
            }
            (_, Some(right)) => {
                out.push((right.key, Change::Added));
                b += 1;
            }
            (None, None) => unreachable!(),
        }
    }
}

pub fn body_only(changes: &[(&str, Change)]) -> bool {
    changes.iter().all(|(key, change)| match change {
        Change::Unchanged | Change::Moved | Change::Layout => true,
        Change::Body => !key.ends_with(FILE_KEY),
        _ => false,
    })
}
