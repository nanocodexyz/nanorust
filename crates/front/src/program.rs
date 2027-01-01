use crate::check::{Coerce, Cx, IterStage, Res, Typeck};
use crate::collect::{CfgEntry, Items, SourceFile, collect, lower_signatures};
use crate::lower::{Ctx, FnAbi, Lower, LowerScratch, cold_fn_symbol, fn_abi};
use crate::syn::Src;
use crate::ty::{K, Ty, Tys};
use crate::world::{AdtRepr, DefKind, Encoding, ImplsBySelfIndex, Layout, NONE, Pass, Prim, Repr, Scalar, WorkerWorldDelta, World};
use crate::{Error, R};
use nanorust_export::{Builder as ExportBuilder, S as ExportSection, schema};
use nanorust_index::{IndexSlice, IndexVec};
use nanorust_ir::{
    Body, Callee, DataId, DataInit, FastMap, FastSet, FuncId, InstData, Linkage, Module, SigId, Signature, SymbolRef, Visibility,
};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

static STRICT_NO_FALLBACK: AtomicBool = AtomicBool::new(false);
static LAZY_BIN: AtomicBool = AtomicBool::new(false);

#[derive(Clone, Debug, Default)]
pub struct LazyConfig {
    pub enabled: bool,
    pub whole_workspace: bool,
    pub include_pub_roots: bool,
    pub roots: Vec<String>,
}

pub fn max_threads() -> usize {
    crate::pool::max_workers()
}

fn build_file_line_starts_par(files: &[SourceFile]) -> std::sync::Arc<Vec<Vec<u32>>> {
    let n = files.len();
    let workers = crate::pool::workers_for(n, 4);
    if workers <= 1 {
        return std::sync::Arc::new(files.iter().map(|f| crate::lower::build_line_starts(&f.source)).collect());
    }
    let next = AtomicUsize::new(0);
    let mut parts: Vec<Vec<(usize, Vec<u32>)>> = (0..workers).map(|_| Vec::new()).collect();
    crate::pool::run_workers_mut(&mut parts, |_, out| {
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= n {
                break;
            }
            out.push((i, crate::lower::build_line_starts(&files[i].source)));
        }
    });
    let mut res: Vec<Vec<u32>> = vec![Vec::new(); n];
    for part in parts {
        for (i, ls) in part {
            res[i] = ls;
        }
    }
    std::sync::Arc::new(res)
}

fn ast_body_weight(world: &World, items: &Items, def: u32) -> usize {
    let Some(&file) = items.def_file.get(&def) else {
        return 0;
    };
    let node = world.def_node[def as usize];
    if node == NONE {
        return 0;
    }
    let src = items.files[file as usize].src();
    src.hi(node).saturating_sub(src.lo(node)) as usize
}

fn parallel_ensure_dep_derives(
    workspace_deps: Vec<WorkspaceDep>,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
) -> Vec<WorkspaceDep> {
    let total_files: usize = workspace_deps.iter().map(|d| 1 + d.files.len()).sum();
    let max_workers = max_threads();
    if total_files < 4 || max_workers < 2 {
        return workspace_deps
            .into_iter()
            .map(|dep| WorkspaceDep {
                name: dep.name,
                root: ensure_dep_derives(dep.root, overflow_checks, cfg),
                files: dep
                    .files
                    .into_iter()
                    .map(|(k, v)| (k, ensure_dep_derives(v, overflow_checks, cfg)))
                    .collect(),
            })
            .collect();
    }
    let mut names: Vec<String> = Vec::with_capacity(workspace_deps.len());
    let mut flat: Vec<(usize, Option<std::path::PathBuf>, SourceFile)> = Vec::with_capacity(total_files);
    for (dep_idx, dep) in workspace_deps.into_iter().enumerate() {
        names.push(dep.name);
        flat.push((dep_idx, None, dep.root));
        for (path, sf) in dep.files {
            flat.push((dep_idx, Some(path), sf));
        }
    }
    let mut order: Vec<(usize, usize)> = flat.iter().enumerate().map(|(i, (_, _, sf))| (i, sf.source.len())).collect();
    order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let workers = crate::pool::workers_for_cap(flat.len(), crate::pool::MIN_ITEMS_PER_WORKER_PARSE, max_workers);
    let mut slots: Vec<Option<(usize, Option<std::path::PathBuf>, SourceFile)>> = flat.into_iter().map(Some).collect();
    type DepDeriveJob = (usize, usize, Option<std::path::PathBuf>, SourceFile);
    let mut indexed_inputs: Vec<DepDeriveJob> = Vec::with_capacity(order.len());
    for (slot_idx, _) in order {
        let (dep_idx, path, sf) = slots[slot_idx].take().expect("dep file");
        indexed_inputs.push((slot_idx, dep_idx, path, sf));
    }
    let inputs_mutex: Vec<std::sync::Mutex<Option<DepDeriveJob>>> =
        indexed_inputs.into_iter().map(|item| std::sync::Mutex::new(Some(item))).collect();
    let next = AtomicUsize::new(0);
    let inputs_ref = &inputs_mutex;
    let mut out_slots: Vec<Option<(usize, Option<std::path::PathBuf>, SourceFile)>> = (0..inputs_ref.len()).map(|_| None).collect();
    let mut batches: Vec<Vec<DepDeriveJob>> = (0..workers).map(|_| Vec::new()).collect();
    crate::pool::run_workers_mut(&mut batches, |_, local| {
        loop {
            let pos = next.fetch_add(1, Ordering::Relaxed);
            if pos >= inputs_ref.len() {
                break;
            }
            let Some((slot_idx, dep_idx, path, sf)) = inputs_ref[pos].lock().expect("dep derive lock").take() else {
                continue;
            };
            let sf = ensure_dep_derives(sf, overflow_checks, cfg);
            local.push((slot_idx, dep_idx, path, sf));
        }
    });
    for batch in batches {
        for (slot_idx, dep_idx, path, sf) in batch {
            out_slots[slot_idx] = Some((dep_idx, path, sf));
        }
    }
    let mut dep_roots: Vec<Option<SourceFile>> = (0..names.len()).map(|_| None).collect();
    let mut dep_maps: Vec<BTreeMap<std::path::PathBuf, SourceFile>> = (0..names.len()).map(|_| BTreeMap::new()).collect();
    for item in out_slots.into_iter().flatten() {
        let (dep_idx, path, sf) = item;
        if let Some(p) = path {
            dep_maps[dep_idx].insert(p, sf);
        } else {
            dep_roots[dep_idx] = Some(sf);
        }
    }
    names
        .into_iter()
        .zip(dep_roots.into_iter().zip(dep_maps))
        .filter_map(|(name, (root_opt, files))| {
            Some(WorkspaceDep {
                name,
                root: root_opt?,
                files,
            })
        })
        .collect()
}

pub struct Outcome {
    pub def: u32,
    pub result: Result<(), Error>,
}

pub struct Program {
    pub world: World,
    pub items: Items,
    pub module: Module,
    pub outcomes: Vec<Outcome>,
    pub check_ns: u64,
    pub lower_ns: u64,
}

pub struct WorkspaceDep {
    pub name: String,
    pub root: SourceFile,
    pub files: BTreeMap<std::path::PathBuf, SourceFile>,
}

pub struct ColdConfig {
    pub crate_name: String,
    pub cfg: Option<Vec<(String, Option<String>)>>,
    pub overflow_checks: bool,
    pub panic_symbols: BTreeMap<String, (String, Signature)>,
    pub workspace_deps: Vec<WorkspaceDep>,
}

impl ColdConfig {
    pub fn strict_no_fallback() -> bool {
        if STRICT_NO_FALLBACK.load(Ordering::Relaxed) {
            return true;
        }
        std::env::var_os("NANORUST_FRONT_STRICT").is_some_and(|v| !v.is_empty() && v != "0")
    }

    pub fn set_strict_no_fallback(enabled: bool) {
        STRICT_NO_FALLBACK.store(enabled, Ordering::Relaxed);
    }

    pub fn lazy_bin() -> bool {
        if LAZY_BIN.load(Ordering::Relaxed) {
            return true;
        }
        std::env::var_os("NANORUST_FRONT_LAZY").is_some_and(|v| !v.is_empty() && v != "0")
    }

    pub fn set_lazy_bin(enabled: bool) {
        LAZY_BIN.store(enabled, Ordering::Relaxed);
    }
}

impl Default for ColdConfig {
    fn default() -> Self {
        ColdConfig {
            crate_name: String::new(),
            cfg: None,
            overflow_checks: true,
            panic_symbols: BTreeMap::new(),
            workspace_deps: Vec::new(),
        }
    }
}

#[derive(Clone, Copy, Default, Debug)]
pub struct ColdTimings {
    pub load_records_ns: u64,
    pub collect_ns: u64,
    pub signatures_ns: u64,
    pub check_ns: u64,
    pub declare_ns: u64,
    pub lower_ns: u64,
    pub mono_ns: u64,
    pub verify_ns: u64,
}

pub struct ColdProgram {
    pub world: World,
    pub items: Items,
    pub module: Module,
    pub precompiled: BTreeMap<String, nanorust_backend::Precompiled>,
    pub bodies: usize,
    pub checked: usize,
    pub lowered: usize,
    pub monomorphized: usize,
    pub unresolved_extern_calls: usize,
    pub unresolved_extern_counts: BTreeMap<String, usize>,
    pub signature_errors: usize,
    signature_error_indices: Vec<usize>,
    pub refused: Vec<(String, Error)>,
    pub verdict_hits: usize,
    pub verdict_misses: usize,
}

pub(crate) fn source_kernel_hash(source: &str) -> u128 {
    if source.contains("kernel") {
        nanorust_ir::kernel_source_hash(source)
    } else {
        0
    }
}

pub fn expand_file(
    path: &str,
    text: &str,
    edition: nanorust_syntax::Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
) -> SourceFile {
    expand_file_with_env(path, text, edition, overflow_checks, cfg, &crate::macros::MacroEnv::default())
}

pub fn expand_file_with_env(
    path: &str,
    text: &str,
    edition: nanorust_syntax::Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    menv: &crate::macros::MacroEnv<'_>,
) -> SourceFile {
    expand_file_with_library(path, text, edition, overflow_checks, cfg, menv, None)
}

#[inline]
pub fn has_macro_invocation(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut offset = 0usize;
    while let Some(rel) = bytes[offset..].iter().position(|&b| b == b'!') {
        let i = offset + rel;
        if bytes.get(i + 1) != Some(&b'=') {
            let mut j = i;
            while j > 0 && bytes[j - 1].is_ascii_whitespace() {
                j -= 1;
            }
            if j > 0 {
                let prev = bytes[j - 1];
                if prev.is_ascii_alphanumeric() || prev == b'_' {
                    return true;
                }
            }
        }
        offset = i + 1;
    }
    false
}

fn expand_inline_stringify(source: &str) -> Option<String> {
    if !source.contains("stringify") {
        return None;
    }
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len());
    let mut i = 0usize;
    let mut changed = false;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push_str(&source[start..i]);
            continue;
        }
        let ident_start = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
        let after_name = i + "stringify".len();
        let ident_end = after_name >= bytes.len() || !(bytes[after_name].is_ascii_alphanumeric() || bytes[after_name] == b'_');
        if ident_start && ident_end && source[i..].starts_with("stringify") {
            let mut bang = after_name;
            while bang < bytes.len() && bytes[bang].is_ascii_whitespace() {
                bang += 1;
            }
            if bang < bytes.len() && bytes[bang] == b'!' {
                let mut j = bang + 1;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && matches!(bytes[j], b'(' | b'[' | b'{') {
                    let open = bytes[j];
                    let close = match open {
                        b'(' => b')',
                        b'[' => b']',
                        _ => b'}',
                    };
                    let inner_start = j + 1;
                    let mut depth = 1usize;
                    let mut k = inner_start;
                    while k < bytes.len() && depth > 0 {
                        if bytes[k] == b'"' {
                            k += 1;
                            while k < bytes.len() {
                                if bytes[k] == b'\\' && k + 1 < bytes.len() {
                                    k += 2;
                                    continue;
                                }
                                if bytes[k] == b'"' {
                                    k += 1;
                                    break;
                                }
                                k += 1;
                            }
                            continue;
                        }
                        if bytes[k] == open {
                            depth += 1;
                        } else if bytes[k] == close {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        k += 1;
                    }
                    if depth == 0 {
                        let inner = source[inner_start..k].trim();
                        if !inner.contains('$') {
                            out.push('"');
                            for ch in inner.chars() {
                                match ch {
                                    '\\' => out.push_str("\\\\"),
                                    '"' => out.push_str("\\\""),
                                    '\n' => out.push_str("\\n"),
                                    '\r' => out.push_str("\\r"),
                                    '\t' => out.push_str("\\t"),
                                    _ => out.push(ch),
                                }
                            }
                            out.push('"');
                            i = k + 1;
                            changed = true;
                            continue;
                        }
                    }
                }
            }
        }
        let ch = source[i..].chars().next().unwrap_or(' ');
        out.push(ch);
        i += ch.len_utf8();
    }
    changed.then_some(out)
}

pub fn collect_macro_use_modules(source: &str) -> Vec<String> {
    let mut out: Vec<_> = macro_use_modules(source, nanorust_syntax::Edition::E2024, None, None)
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    out.sort();
    out.dedup();
    out
}

pub(crate) fn macro_use_modules(
    source: &str,
    edition: nanorust_syntax::Edition,
    cfg: Option<&[(String, Option<String>)]>,
    before: Option<&str>,
) -> Vec<(String, Option<String>)> {
    use nanorust_syntax::{N, T};
    if !source.contains("macro_use") {
        return Vec::new();
    }
    let mut file = nanorust_syntax::File::default();
    if file.parse(source, edition).is_some() {
        return Vec::new();
    }
    let src = Src {
        source,
        tokens: &file.tokens,
        ast: &file.ast,
    };
    let mut out = Vec::new();
    for node in src.children(file.ast.root()) {
        if src.kind(node) != N::ItemMod || crate::collect::cfg_off(&src, cfg, node) {
            continue;
        }
        let Some(token) = src.keyword_ident(node, T::KwMod) else {
            continue;
        };
        let name = src.ident(token);
        if before == Some(name) {
            break;
        }
        if src.tok(token + 1) == T::Semi && src.attrs_contain(node, "macro_use") {
            out.push((name.to_string(), crate::collect::mod_path_attr(&src, node, cfg)));
        }
    }
    out
}

pub fn load_dep_macros(records: &[&[u8]], library: &mut nanorust_syntax::expand::Library, edition: nanorust_syntax::Edition) -> usize {
    let Ok(universe) = nanorust_export::Universe::new(records) else {
        return 0;
    };
    let mut files: FastMap<String, Option<String>> = FastMap::default();
    let mut seen: std::collections::BTreeSet<(String, String, String)> = std::collections::BTreeSet::new();
    let mut scratch = String::with_capacity(256);
    let mut loaded = 0usize;
    for (rec_idx, record) in universe.records.iter().enumerate() {
        if nanorust_syntax::expand::STANDARD_CRATES.contains(&record.krate()) {
            continue;
        }
        for row in 0..record.rows(ExportSection::ChildModule) {
            let flags = record.u8(ExportSection::ChildFlags, row);
            if flags & schema::CHILD_NS_MACRO == 0 || flags & schema::CHILD_PUBLIC == 0 {
                continue;
            }
            let def = record.u32(ExportSection::ChildRes, row);
            if def == schema::NONE {
                continue;
            }
            let home = if record.def_flags(def) & schema::DEF_FOREIGN != 0 {
                universe.home(nanorust_export::Def {
                    record: rec_idx as u32,
                    def,
                })
            } else {
                nanorust_export::Def {
                    record: rec_idx as u32,
                    def,
                }
            };
            let home_rec = &universe.records[home.record as usize];
            if nanorust_syntax::expand::STANDARD_CRATES.contains(&home_rec.krate())
                || home_rec.def_flags(home.def) & schema::DEF_FOREIGN != 0
            {
                continue;
            }
            let Some((file, lo, hi)) = home_rec.def_span(home.def) else {
                continue;
            };
            if !files.contains_key(file) {
                files.insert(file.to_string(), std::fs::read_to_string(file).ok());
            }
            let Some(text) = files
                .get(file)
                .and_then(|c| c.as_deref())
                .and_then(|t| t.get(lo as usize..hi as usize))
            else {
                continue;
            };
            let module_path = record.def_path_string(record.u32(ExportSection::ChildModule, row));
            let module = module_path.split_once("::").map(|(_, rest)| rest).unwrap_or("");
            let child_name = record.str(record.u32(ExportSection::ChildName, row));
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

fn hygienic_expansion(exp: nanorust_syntax::expand::Expansion, edition: nanorust_syntax::Edition) -> String {
    use nanorust_syntax::resolve::{self, Res};
    use nanorust_syntax::{N, T};
    let mut text = exp.source;
    if exp.expanded == 0 || !exp.origins_exact || !text.contains("let") {
        return text;
    }
    let mut file = nanorust_syntax::File::default();
    nanorust_syntax::lex(&text, edition, &mut file.tokens);
    let kinds = &file.tokens.kind;
    if kinds.len() != exp.contexts.len() + 1 || !kinds.iter().zip(&exp.contexts).any(|(&kind, &ctxt)| kind == T::KwLet && ctxt != 0) {
        return text;
    }
    nanorust_syntax::parse(&file.tokens, &text, edition, &mut file.ast);
    if file.ast.error.is_some() {
        return text;
    }
    let mut input = resolve::Input {
        source: &text,
        tokens: &file.tokens,
        ast: &file.ast,
        edition,
        contexts: &[],
    };
    let mut uses = Vec::new();
    resolve::resolve_expansion(&input, &mut uses);
    let mut shadowed = BTreeMap::new();
    for usage in &uses {
        let Res::Local(binding) = usage.res else { continue };
        let at = binding as usize;
        if exp.contexts[at] != 0
            && exp.contexts[usage.token_lo as usize] == 0
            && matches!(
                &kinds[..at],
                [.., T::KwLet] | [.., T::KwLet, T::KwMut | T::KwRef] | [.., T::KwLet, T::KwRef, T::KwMut]
            )
        {
            shadowed.insert(usage.token_lo, binding);
        }
    }
    if shadowed.is_empty() {
        return text;
    }
    input.contexts = &exp.contexts;
    resolve::resolve_expansion(&input, &mut uses);
    let mut renames = BTreeMap::new();
    for usage in &uses {
        if let Some(&binding) = shadowed.get(&usage.token_lo)
            && usage.res != Res::Local(binding)
        {
            renames.entry(binding).or_insert_with(|| {
                let mut name = format!("__nr_binding_{binding}");
                while text.contains(&name) {
                    name.push('_');
                }
                name
            });
        }
    }
    if renames.is_empty() {
        return text;
    }
    let mut edits = renames.clone();
    for usage in uses {
        if let Res::Local(binding) = usage.res
            && let Some(name) = renames.get(&binding)
        {
            edits.insert(usage.token_lo, name.clone());
        }
    }
    for (node, kind) in file.ast.kind.iter().enumerate() {
        let lo = file.ast.lo[node];
        if *kind == N::FieldInit
            && file.ast.hi[node] == lo + 1
            && let Some(name) = edits.get_mut(&lo)
        {
            let at = lo as usize;
            let field = &text[file.tokens.start[at] as usize..file.tokens.end[at] as usize];
            name.insert_str(0, ": ");
            name.insert_str(0, field);
        }
    }
    for (token, name) in edits.into_iter().rev() {
        let at = token as usize;
        text.replace_range(file.tokens.start[at] as usize..file.tokens.end[at] as usize, &name);
    }
    text
}

fn replace_format_args_marker(source: String) -> String {
    let mut marker = String::with_capacity(25);
    marker.push_str("__nanorust_");
    marker.push_str("format_args__(");
    if !source.contains(marker.as_str()) {
        return source;
    }
    let bytes = source.as_bytes();
    let mlen = marker.len();
    let mut out = String::with_capacity(source.len());
    let mut pos = 0;
    while let Some(rel) = source[pos..].find(marker.as_str()) {
        let idx = pos + rel;
        if idx > 0 && bytes[idx - 1] == b'"' {
            out.push_str(&source[pos..idx + mlen]);
        } else {
            out.push_str(&source[pos..idx]);
            out.push_str("format_args!(");
        }
        pos = idx + mlen;
    }
    out.push_str(&source[pos..]);
    out
}

pub fn expand_file_with_library(
    path: &str,
    text: &str,
    edition: nanorust_syntax::Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    menv: &crate::macros::MacroEnv<'_>,
    library: Option<&nanorust_syntax::expand::Library>,
) -> SourceFile {
    let raw_hash = source_kernel_hash(text);
    let has_bang = has_macro_invocation(text);
    let asm_source = if has_bang && text.contains("asm!") {
        crate::macros::expand_macro_use_mods(text, path, edition, cfg, menv)
    } else {
        None
    };
    let text = asm_source.as_deref().unwrap_or(text);
    let env_pairs: Vec<(&str, &str)> = menv
        .env
        .map(|m| m.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect())
        .unwrap_or_default();
    let env_opt = (!env_pairs.is_empty()).then_some(env_pairs.as_slice());
    let needs_rules = text.contains("cfg_attr") && cfg.is_some()
        || has_bang && (text.contains("macro_rules") || library.is_some_and(|lib| lib.any_invoked_in(text)));
    let pre = if needs_rules {
        let cfg_pairs: Vec<(&str, Option<&str>)> = cfg.unwrap_or(&[]).iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect();
        let options = nanorust_syntax::expand::Options {
            edition,
            file_name: path,
            crate_name: "",
            cfg: &cfg_pairs,
            env: env_opt,
            library,
            read: None,
        };
        match nanorust_syntax::expand::expand_with(text, &options) {
            Ok(exp) => replace_format_args_marker(hygienic_expansion(exp, edition)),
            _ => text.to_string(),
        }
    } else {
        text.to_string()
    };
    let debug_asserts = overflow_checks && cfg.is_none_or(|c| c.iter().any(|(k, v)| k == "debug_assertions" && v.is_none()));
    let has_cfg = cfg.is_some() && pre.contains('#') && pre.contains("cfg");
    let (mut source, mut file, local_rules_after) = if has_bang || has_cfg || crate::macros::is_standalone_mode(&pre, cfg) {
        let (s, f) = crate::macros::expand_with_env(&pre, path, edition, debug_asserts, cfg, menv);
        let lra = s != pre && s.contains("macro_rules!");
        (s, f, lra)
    } else {
        let mut parsed = nanorust_syntax::File::default();
        let _ = parsed.parse(&pre, edition);
        (pre, parsed, false)
    };
    if (library.is_some() && has_bang) || local_rules_after {
        let cfg_pairs: Vec<(&str, Option<&str>)> = cfg.unwrap_or(&[]).iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect();
        let options = nanorust_syntax::expand::Options {
            edition,
            file_name: path,
            crate_name: "",
            cfg: &cfg_pairs,
            env: env_opt,
            library,
            read: None,
        };
        for round in 0..3 {
            let has_lib = library.is_some_and(|lib| lib.any_invoked_in(&source));
            let has_local = round == 0 && local_rules_after;
            if !has_lib && !has_local {
                break;
            }
            let Ok(exp) = nanorust_syntax::expand::expand_with(&source, &options) else {
                break;
            };
            let next_pre = replace_format_args_marker(hygienic_expansion(exp, edition));
            if next_pre == source {
                break;
            }
            let (next_src, next_file) = crate::macros::expand_with_env(&next_pre, path, edition, debug_asserts, cfg, menv);
            source = next_src;
            file = next_file;
        }
    }
    if has_bang || needs_rules {
        for _ in 0..3 {
            let Some(pre_nested) = expand_inline_stringify(&source) else {
                break;
            };
            let (next_src, next_file) = crate::macros::expand_with_env(&pre_nested, path, edition, debug_asserts, cfg, menv);
            if next_src == source {
                break;
            }
            source = next_src;
            file = next_file;
        }
    }
    if (source.contains("#[derive") || source.contains("derive("))
        && let Some(derived) = crate::derive::synthesize(&source, &file, cfg)
    {
        let mut reparsed = nanorust_syntax::File::default();
        if reparsed.parse(&derived, edition).is_none() {
            source = derived;
            file = reparsed;
        }
    }
    mark_source_expanded(&source, overflow_checks, cfg.map_or(0, |c| c.len()));
    SourceFile {
        path: path.to_string(),
        source,
        file,
        raw_hash,
    }
}

pub fn parse_file(path: &str, source: String) -> Result<SourceFile, String> {
    parse_edition(path, source, nanorust_syntax::Edition::E2024)
}

pub fn parse_edition(path: &str, source: String, edition: nanorust_syntax::Edition) -> Result<SourceFile, String> {
    let raw_hash = source_kernel_hash(&source);
    let mut file = nanorust_syntax::File::default();
    if let Some(error) = file.parse(&source, edition) {
        return Err(format!("{path}: parse error {error:?}"));
    }
    Ok(SourceFile {
        path: path.to_string(),
        source,
        file,
        raw_hash,
    })
}

pub fn build(root: SourceFile, load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>, clock: &mut dyn FnMut() -> u64) -> R<Program> {
    let mut world = World::new();
    let mut items = Items {
        skip_keys: true,
        ..Items::default()
    };
    let root_node = root.file.ast.root();
    items.push_file(root, String::new());
    collect(&mut world, &mut items, 0, root_node, 0, load)?;
    collect_adt_reprs(&mut world, &items);
    lower_signatures(&mut world, &mut items)?;
    let mut module = Module::new();
    let mut checked: Vec<Typeck> = Vec::new();
    let mut outcomes = Vec::new();
    let start = clock();
    for def in items.bodies.clone() {
        let mut cx = Cx::new(&mut world, &items, def);
        let res = cx.check_fn();
        let (t, _) = cx.into_parts();
        match res {
            Ok(()) => checked.push(t),
            Err(error) => outcomes.push(Outcome { def, result: Err(error) }),
        }
    }
    let check_ns = clock() - start;
    let mut ctx = Ctx::new(items.files.iter().map(|file| file.path.clone()).collect());
    ctx.file_line_starts = std::sync::Arc::new(
        items
            .files
            .iter()
            .map(|file| crate::lower::build_line_starts(&file.source))
            .collect(),
    );
    ctx.allow_cold_mono = true;
    for def in items.bodies.clone() {
        if !matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn)
            || world.def_ty[def as usize].is_none()
            || world.def_params[def as usize] != 0
        {
            continue;
        }
        let sig_ty = world.def_ty[def as usize];
        let Ok((sig, args, ret)) = fn_abi(&mut world, sig_ty) else {
            continue;
        };
        let name = world.path(def);
        let has_body = checked.iter().any(|t| t.def == def);
        let linkage = if has_body { Linkage::Export } else { Linkage::Import };
        let func = module.declare_func(&name, sig.clone(), linkage, Visibility::Default);
        ctx.fns.insert(
            def,
            std::sync::Arc::new(FnAbi {
                can_unwind: false,
                func,
                args,
                ret,
                sig,
                arg_casts: Vec::new(),
                ret_cast: Vec::new(),
            }),
        );
    }
    let start = clock();
    let checked_map: BTreeMap<u32, usize> = checked.iter().enumerate().map(|(i, t)| (t.def, i)).collect();
    for t in &checked {
        if world.def_params[t.def as usize] != 0 {
            outcomes.push(Outcome {
                def: t.def,
                result: Ok(()),
            });
            continue;
        }
        let file = items.def_file[&t.def];
        let src = items.files[file as usize].src();
        let result = Lower::new(&mut world, src, t, &mut module, &mut ctx).and_then(|lower| lower.lower_fn());
        match result {
            Ok(body) => {
                let func = ctx.fns[&t.def].func;
                module.funcs[func].body = Some(body);
                outcomes.push(Outcome {
                    def: t.def,
                    result: Ok(()),
                });
            }
            Err(error) => {
                if let Some(abi) = ctx.fns.get(&t.def) {
                    module.funcs[abi.func].linkage = Linkage::Import;
                }
                outcomes.push(Outcome {
                    def: t.def,
                    result: Err(error),
                });
            }
        }
    }
    let mut cursor = 0usize;
    while cursor < ctx.mono_queue.len() {
        let (def, subst, abi) = ctx.mono_queue[cursor].clone();
        cursor += 1;
        let Some(&idx) = checked_map.get(&def) else {
            continue;
        };
        let t = &checked[idx];
        let file = items.def_file[&def];
        let src = items.files[file as usize].src();
        if let Ok(body) = Lower::instance(&mut world, src, t, &mut module, &mut ctx, abi.clone(), subst).and_then(|l| l.lower_fn()) {
            module.funcs[abi.func].linkage = Linkage::Export;
            module.funcs[abi.func].body = Some(body);
        }
    }
    let lower_ns = clock() - start;
    outcomes.sort_by_key(|outcome| outcome.def);
    Ok(Program {
        world,
        items,
        module,
        outcomes,
        check_ns,
        lower_ns,
    })
}

pub fn build_crate_with_deps(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
) -> R<ColdProgram> {
    build_crate_with_deps_timed(root, load, deps, config).map(|(p, _)| p)
}

pub fn build_crate_with_deps_timed(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
) -> R<(ColdProgram, ColdTimings)> {
    build_crate_with_deps_impl(root, load, deps, None, config, false, None, None, None, None)
}

pub fn build_crate_with_deps_timed_fail_fast(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
) -> R<(ColdProgram, ColdTimings)> {
    build_crate_with_deps_impl(root, load, deps, None, config, true, None, None, None, None)
}

pub fn build_crate_with_deps_timed_aliases(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
    aliases: &BTreeMap<String, String>,
    fail_fast: bool,
) -> R<(ColdProgram, ColdTimings)> {
    let prepared = prepare_and_check_impl_with_aliases(root, load, deps, None, config, fail_fast, None, None, None, None, aliases, None)?;
    let (program, _, timings) = lower_and_finish_impl(prepared, None, None, false)?;
    Ok((program, timings))
}

#[allow(clippy::too_many_arguments)]
pub fn build_crate_with_deps_timed_aliases_lazy(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
    aliases: &BTreeMap<String, String>,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    lazy: Option<&LazyConfig>,
) -> R<(ColdProgram, ColdTimings)> {
    let prepared = prepare_and_check_impl_with_aliases(
        root, load, deps, None, config, false, None, worker_cap, pool_lock, None, aliases, lazy,
    )?;
    let (program, _, timings) = lower_and_finish_impl(prepared, worker_cap, pool_lock, false)?;
    Ok((program, timings))
}

pub struct SharedDepRecord {
    pub bytes: &'static [u8],
    pub record: nanorust_export::Record<'static>,
    pub krate: String,
    pub lang: Vec<(String, u128)>,
    pub has_monos: bool,
    pub has_valid_layouts: bool,
    pub has_cross_crate_v0_mono: bool,
    pub impls_by_self_rows: Vec<(u128, u64, u32)>,
    pub layout_entries: Vec<(u64, u32)>,
    pub mono_entries: Vec<(u64, u32)>,
}

impl SharedDepRecord {
    pub fn from_bytes(bytes: &'static [u8], validate: bool) -> Result<Self, nanorust_export::RecordError> {
        Self::from_bytes_mode(bytes, validate, false)
    }

    fn from_bytes_mode(bytes: &'static [u8], validate: bool, for_base: bool) -> Result<Self, nanorust_export::RecordError> {
        let (base_rec, index) = if validate {
            nanorust_export::Record::parse_and_index(bytes)?
        } else {
            nanorust_export::Record::open_and_index(bytes)?
        };
        let index_static: &'static nanorust_export::RecordIndex = Box::leak(Box::new(index));
        let record = base_rec.with_index(index_static);
        let krate = record.krate().to_string();
        let n_lang = record.rows(ExportSection::LangName);
        let mut lang = Vec::with_capacity(n_lang);
        for row in 0..n_lang {
            let name = record.str(record.u32(ExportSection::LangName, row)).to_string();
            let def = record.u32(ExportSection::LangDef, row);
            lang.push((name, record.def_hash(def)));
        }
        let has_monos = record.rows(ExportSection::MonoDef) > 0;
        let has_valid_layouts = rec_has_valid_layouts(&record);

        if for_base {
            return Ok(SharedDepRecord {
                bytes,
                record,
                krate,
                lang,
                has_monos,
                has_valid_layouts,
                has_cross_crate_v0_mono: false,
                impls_by_self_rows: Vec::new(),
                layout_entries: Vec::new(),
                mono_entries: Vec::new(),
            });
        }

        let n_impls = record.rows(ExportSection::ImplDef);
        let mut impls_by_self_rows = Vec::new();
        for row in 0..n_impls {
            let trait_row = record.u32(ExportSection::ImplTrait, row);
            if trait_row == NONE {
                continue;
            }
            if record.def_flags(record.u32(ExportSection::ImplDef, row)) & schema::DEF_FOREIGN != 0 {
                continue;
            }
            let simple = record.u128(ExportSection::ImplSimple, row);
            if simple == 0 {
                continue;
            }
            let trait_lo = record.def_hash(trait_row) as u64;
            impls_by_self_rows.push((simple, trait_lo, row as u32));
        }

        let layout_entries = if has_valid_layouts {
            World::build_layout_index_data(&[record], &[0])
                .into_iter()
                .map(|(k, _, r)| (k, r))
                .collect()
        } else {
            Vec::new()
        };

        let mut has_cross_crate_v0_mono = false;
        if has_monos {
            let n_monos = record.rows(ExportSection::MonoDef);
            for row in 0..n_monos {
                let sym = record.str(record.u32(ExportSection::MonoSymbol, row));
                if let Some(inst) = crate::patch::v0_instantiating_crate(sym)
                    && !matches!(
                        inst,
                        "core"
                            | "alloc"
                            | "std"
                            | "proc_macro"
                            | "test"
                            | "addr2line"
                            | "gimli"
                            | "object"
                            | "rustc_demangle"
                            | "miniz_oxide"
                            | "hashbrown"
                            | "panic_unwind"
                            | "unwind"
                    )
                    && inst != krate
                {
                    has_cross_crate_v0_mono = true;
                    break;
                }
            }
        }
        let mono_entries = if has_monos && !has_cross_crate_v0_mono {
            World::build_mono_index_data(&[record], &[0], None, &FastSet::default())
                .into_iter()
                .map(|(k, _, r)| (k, r))
                .collect()
        } else {
            Vec::new()
        };

        Ok(SharedDepRecord {
            bytes,
            record,
            krate,
            lang,
            has_monos,
            has_valid_layouts,
            has_cross_crate_v0_mono,
            impls_by_self_rows,
            layout_entries,
            mono_entries,
        })
    }
}

pub struct SharedBaseDeps {
    pub records: Vec<std::sync::Arc<SharedDepRecord>>,
    pub raw_bytes: Vec<&'static [u8]>,
    pub raw_recs: Vec<nanorust_export::Record<'static>>,
    pub krates: std::sync::Arc<FastSet<String>>,
    pub lang: std::sync::Arc<FastMap<String, u128>>,
    pub mono_recs: std::sync::Arc<Vec<u16>>,
    pub layout_recs: std::sync::Arc<Vec<u16>>,
    pub impls_pool: std::sync::Arc<[(u64, u16, u32)]>,
    pub impls_ranges: std::sync::Arc<FastMap<u128, (u32, u32)>>,
    pub mono_sorted: std::sync::Arc<[(u64, u16, u32)]>,
    pub layout_sorted: std::sync::Arc<[(u64, u16, u32)]>,
    pub base_universe: std::sync::Arc<nanorust_export::Universe<'static>>,
}

impl SharedBaseDeps {
    pub fn from_blobs(blobs: &[&'static [u8]], validate: bool, max_jobs: usize) -> Result<Self, String> {
        let count = blobs.len();
        let mut built_slots: Vec<Option<Result<std::sync::Arc<SharedDepRecord>, String>>> = (0..count).map(|_| None).collect();
        let workers = crate::pool::workers_for_cap(count, 1, max_jobs.max(1));
        if workers <= 1 {
            for (idx, &blob) in blobs.iter().enumerate() {
                built_slots[idx] = Some(
                    SharedDepRecord::from_bytes_mode(blob, validate, true)
                        .map(std::sync::Arc::new)
                        .map_err(|e| format!("{e:?}")),
                );
            }
        } else {
            let mut order: Vec<usize> = (0..count).collect();
            order.sort_by(|&a, &b| blobs[b].len().cmp(&blobs[a].len()).then_with(|| a.cmp(&b)));
            let next = AtomicUsize::new(0);
            type IndexedSlot = (usize, Result<std::sync::Arc<SharedDepRecord>, String>);
            let mut per_worker: Vec<Vec<IndexedSlot>> = (0..workers).map(|_| Vec::new()).collect();
            crate::pool::run_workers_mut(&mut per_worker, |_, out| {
                loop {
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    if pos >= count {
                        break;
                    }
                    let idx = order[pos];
                    let res = SharedDepRecord::from_bytes_mode(blobs[idx], validate, true)
                        .map(std::sync::Arc::new)
                        .map_err(|e| format!("{e:?}"));
                    out.push((idx, res));
                }
            });
            for chunk in per_worker {
                for (idx, res) in chunk {
                    built_slots[idx] = Some(res);
                }
            }
        }
        let mut records = Vec::with_capacity(count);
        for slot in built_slots {
            records.push(slot.expect("shared dep slot")?);
        }
        let raw_bytes: Vec<&'static [u8]> = records.iter().map(|r| r.bytes).collect();
        let raw_recs: Vec<nanorust_export::Record<'static>> = records.iter().map(|r| r.record).collect();
        let base_universe = std::sync::Arc::new(nanorust_export::Universe::from_records(raw_recs.clone()).map_err(|e| format!("{e:?}"))?);
        let mut krates: FastSet<String> = FastSet::default();
        let mut lang: FastMap<String, u128> = FastMap::default();
        let mut mono_recs: Vec<u16> = Vec::new();
        let mut layout_recs: Vec<u16> = Vec::new();
        for (idx, dep) in records.iter().enumerate() {
            let id = idx as u16;
            krates.insert(dep.krate.clone());
            if dep.has_monos {
                mono_recs.push(id);
            }
            if dep.has_valid_layouts {
                layout_recs.push(id);
            }
            for (name, hash) in &dep.lang {
                lang.entry(name.clone()).or_insert(*hash);
            }
        }
        let idx_workers = crate::pool::workers_for_cap(3, 1, max_jobs.max(1));
        let (impls_pool_vec, impls_ranges_map, mono_sorted_vec, layout_sorted_vec) = if idx_workers <= 1 {
            let (p, r) = World::build_impls_by_self_data(&raw_recs);
            let m = World::build_mono_index_data(&raw_recs, &mono_recs, None, &FastSet::default());
            let l = World::build_layout_index_data(&raw_recs, &layout_recs);
            (p, r, m, l)
        } else {
            type ImplsIndexData = (Vec<(u64, u16, u32)>, FastMap<u128, (u32, u32)>);
            let impls_slot: std::sync::Mutex<Option<ImplsIndexData>> = std::sync::Mutex::new(None);
            let mono_slot: std::sync::Mutex<Option<Vec<(u64, u16, u32)>>> = std::sync::Mutex::new(None);
            let lay_slot: std::sync::Mutex<Option<Vec<(u64, u16, u32)>>> = std::sync::Mutex::new(None);
            let next = AtomicUsize::new(0);
            crate::pool::run_workers(idx_workers, |_, _| {
                loop {
                    let task = next.fetch_add(1, Ordering::Relaxed);
                    match task {
                        0 => {
                            *mono_slot.lock().unwrap_or_else(|e| e.into_inner()) =
                                Some(World::build_mono_index_data(&raw_recs, &mono_recs, None, &FastSet::default()));
                        }
                        1 => {
                            *impls_slot.lock().unwrap_or_else(|e| e.into_inner()) = Some(World::build_impls_by_self_data(&raw_recs));
                        }
                        2 => {
                            *lay_slot.lock().unwrap_or_else(|e| e.into_inner()) =
                                Some(World::build_layout_index_data(&raw_recs, &layout_recs));
                        }
                        _ => break,
                    }
                }
            });
            let (p, r) = impls_slot.into_inner().unwrap_or_else(|e| e.into_inner()).expect("impls");
            let m = mono_slot.into_inner().unwrap_or_else(|e| e.into_inner()).expect("mono");
            let l = lay_slot.into_inner().unwrap_or_else(|e| e.into_inner()).expect("lay");
            (p, r, m, l)
        };
        Ok(SharedBaseDeps {
            records,
            raw_bytes,
            raw_recs,
            krates: std::sync::Arc::new(krates),
            lang: std::sync::Arc::new(lang),
            mono_recs: std::sync::Arc::new(mono_recs),
            layout_recs: std::sync::Arc::new(layout_recs),
            impls_pool: std::sync::Arc::from(impls_pool_vec),
            impls_ranges: std::sync::Arc::new(impls_ranges_map),
            mono_sorted: std::sync::Arc::from(mono_sorted_vec),
            layout_sorted: std::sync::Arc::from(layout_sorted_vec),
            base_universe,
        })
    }
}

fn install_shared_deps(
    world: &mut World,
    base: &SharedBaseDeps,
    extra: &[std::sync::Arc<SharedDepRecord>],
) -> Result<(Vec<&'static [u8]>, Option<ImplsBySelfIndex>), Error> {
    let base_len = base.raw_recs.len();
    if extra.is_empty() {
        world.ext.recs = base.raw_recs.clone();
        world.ext.universe = Some(std::sync::Arc::clone(&base.base_universe));
        world.ext.krates = std::sync::Arc::clone(&base.krates);
        world.ext.lang = std::sync::Arc::clone(&base.lang);
        world.ext.mono_recs = std::sync::Arc::clone(&base.mono_recs);
        world.ext.layout_recs = std::sync::Arc::clone(&base.layout_recs);
        world.refresh_marker_hashes();
        let impls_idx = (std::sync::Arc::clone(&base.impls_pool), std::sync::Arc::clone(&base.impls_ranges));
        world.install_impls_by_self_index_arc(std::sync::Arc::clone(&base.impls_pool), std::sync::Arc::clone(&base.impls_ranges));
        world.install_mono_index_arc(std::sync::Arc::clone(&base.mono_sorted), base.mono_recs.len());
        world.install_layout_index_arc(std::sync::Arc::clone(&base.layout_sorted), base.layout_recs.len());
        return Ok((base.raw_bytes.clone(), Some(impls_idx)));
    }

    let total_recs = base_len + extra.len();
    let mut raw_bytes = Vec::with_capacity(total_recs);
    raw_bytes.extend_from_slice(&base.raw_bytes);
    let mut recs = Vec::with_capacity(total_recs);
    recs.extend_from_slice(&base.raw_recs);
    let mut krates = (*base.krates).clone();
    let mut lang = (*base.lang).clone();
    let mut mono_recs = (*base.mono_recs).clone();
    let mut layout_recs = (*base.layout_recs).clone();
    let mut has_extra_impls = false;
    let mut has_extra_layouts = false;
    let mut has_extra_monos = false;
    let mut any_cross_v0 = false;
    for (i, dep) in extra.iter().enumerate() {
        let id = (base_len + i) as u16;
        raw_bytes.push(dep.bytes);
        recs.push(dep.record);
        krates.insert(dep.krate.clone());
        if dep.has_monos {
            mono_recs.push(id);
            has_extra_monos = true;
            if dep.has_cross_crate_v0_mono {
                any_cross_v0 = true;
            }
        }
        if dep.has_valid_layouts {
            layout_recs.push(id);
            if !dep.layout_entries.is_empty() {
                has_extra_layouts = true;
            }
        }
        if !dep.impls_by_self_rows.is_empty() {
            has_extra_impls = true;
        }
        for (name, hash) in &dep.lang {
            lang.entry(name.clone()).or_insert(*hash);
        }
    }
    let universe = nanorust_export::Universe::from_records(recs.clone()).map_err(|_| Error::Unsupported("export record", u32::MAX))?;
    world.ext.recs = recs;
    world.ext.universe = Some(std::sync::Arc::new(universe));
    world.ext.krates = std::sync::Arc::new(krates);
    world.ext.lang = std::sync::Arc::new(lang);
    world.ext.mono_recs = std::sync::Arc::new(mono_recs);
    world.ext.layout_recs = std::sync::Arc::new(layout_recs);
    world.refresh_marker_hashes();

    let (impls_pool, impls_ranges) = if !has_extra_impls {
        (std::sync::Arc::clone(&base.impls_pool), std::sync::Arc::clone(&base.impls_ranges))
    } else {
        let mut by_simple: FastMap<u128, Vec<(u64, u16, u32)>> = FastMap::default();
        let mut extra_count = 0usize;
        for (i, dep) in extra.iter().enumerate() {
            let rec_id = (base_len + i) as u16;
            for &(simple, trait_lo, row) in &dep.impls_by_self_rows {
                by_simple.entry(simple).or_default().push((trait_lo, rec_id, row));
                extra_count += 1;
            }
        }
        let mut extra_cap = extra_count;
        for &simple in by_simple.keys() {
            if let Some(&(s, e)) = base.impls_ranges.get(&simple) {
                extra_cap += (e - s) as usize;
            }
        }
        let mut pool = Vec::with_capacity(base.impls_pool.len() + extra_cap);
        pool.extend_from_slice(&base.impls_pool);
        let mut ranges = (*base.impls_ranges).clone();
        let mut keys: Vec<u128> = by_simple.keys().copied().collect();
        keys.sort_unstable();
        for simple in keys {
            let new_start = pool.len() as u32;
            if let Some(&(old_s, old_e)) = ranges.get(&simple) {
                pool.extend_from_slice(&base.impls_pool[old_s as usize..old_e as usize]);
            }
            if let Some(entries) = by_simple.get(&simple) {
                pool.extend_from_slice(entries);
            }
            let new_end = pool.len() as u32;
            if new_end - new_start > 1 {
                pool[new_start as usize..new_end as usize].sort_unstable_by_key(|x| x.0);
            }
            ranges.insert(simple, (new_start, new_end));
        }
        (std::sync::Arc::from(pool), std::sync::Arc::new(ranges))
    };
    let impls_idx = (std::sync::Arc::clone(&impls_pool), std::sync::Arc::clone(&impls_ranges));
    world.install_impls_by_self_index_arc(impls_pool, impls_ranges);

    if !has_extra_layouts {
        world.install_layout_index_arc(std::sync::Arc::clone(&base.layout_sorted), world.ext.layout_recs.len());
    } else {
        let mut extra_lay: Vec<(u64, u16, u32)> = Vec::new();
        for (i, dep) in extra.iter().enumerate() {
            if dep.has_valid_layouts {
                let rec_id = (base_len + i) as u16;
                for &(key, row) in &dep.layout_entries {
                    extra_lay.push((key, rec_id, row));
                }
            }
        }
        extra_lay.sort_unstable();
        let a = &*base.layout_sorted;
        let b = &extra_lay;
        let mut merged = Vec::with_capacity(a.len() + b.len());
        let (mut ia, mut ib) = (0usize, 0usize);
        while ia < a.len() && ib < b.len() {
            if a[ia] <= b[ib] {
                merged.push(a[ia]);
                ia += 1;
            } else {
                merged.push(b[ib]);
                ib += 1;
            }
        }
        merged.extend_from_slice(&a[ia..]);
        merged.extend_from_slice(&b[ib..]);
        world.install_layout_index_arc(std::sync::Arc::from(merged), world.ext.layout_recs.len());
    }

    if !has_extra_monos {
        world.install_mono_index_arc(std::sync::Arc::clone(&base.mono_sorted), world.ext.mono_recs.len());
    } else if any_cross_v0 {
        let sorted = World::build_mono_index_data(&world.ext.recs, &world.ext.mono_recs, None, &FastSet::default());
        world.install_mono_index_arc(std::sync::Arc::from(sorted), world.ext.mono_recs.len());
    } else {
        let mut extra_mono: Vec<(u64, u16, u32)> = Vec::new();
        for (i, dep) in extra.iter().enumerate() {
            if dep.has_monos {
                let rec_id = (base_len + i) as u16;
                for &(key, row) in &dep.mono_entries {
                    extra_mono.push((key, rec_id, row));
                }
            }
        }
        extra_mono.sort_by_key(|e| e.0);
        let a = &*base.mono_sorted;
        let b = &extra_mono;
        let mut merged = Vec::with_capacity(a.len() + b.len());
        let (mut ia, mut ib) = (0usize, 0usize);
        while ia < a.len() && ib < b.len() {
            if a[ia].0 <= b[ib].0 {
                merged.push(a[ia]);
                ia += 1;
            } else {
                merged.push(b[ib]);
                ib += 1;
            }
        }
        merged.extend_from_slice(&a[ia..]);
        merged.extend_from_slice(&b[ib..]);
        world.install_mono_index_arc(std::sync::Arc::from(merged), world.ext.mono_recs.len());
    }

    Ok((raw_bytes, Some(impls_idx)))
}

pub fn build_crate_with_deps_timed_cached(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
    fail_fast: bool,
    verdict_cache: Option<&mut crate::verdict::ItemVerdictCache>,
) -> R<(ColdProgram, ColdTimings)> {
    build_crate_with_deps_impl(root, load, deps, None, config, fail_fast, verdict_cache, None, None, None)
}

#[allow(clippy::too_many_arguments)]
pub fn build_crate_with_deps_timed_cached_lazy(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
    fail_fast: bool,
    verdict_cache: Option<&mut crate::verdict::ItemVerdictCache>,
    lazy: Option<&LazyConfig>,
) -> R<(ColdProgram, ColdTimings)> {
    build_crate_with_deps_impl(root, load, deps, None, config, fail_fast, verdict_cache, None, None, lazy)
}

fn acquire_phase_cap<'a>(
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&'a std::sync::Mutex<()>>,
    min_heavy: usize,
    _block_if_large: bool,
) -> (usize, Option<std::sync::MutexGuard<'a, ()>>) {
    let cap = worker_cap.map_or_else(crate::pool::max_workers, |f| f(min_heavy).max(1));
    if cap <= 1 {
        return (1, None);
    }
    let Some(lock) = pool_lock else {
        return (cap, None);
    };
    if let Ok(guard) = lock.try_lock() {
        (cap, Some(guard))
    } else {
        (1, None)
    }
}

pub struct PreparedCrate {
    world: World,
    items: Items,
    checked_map: Vec<Option<Typeck>>,
    checked_count: usize,
    bodies: usize,
    signature_error_indices: Vec<usize>,
    refused: Vec<(String, Error)>,
    verdict_hits: usize,
    verdict_misses: usize,
    local_defs_end: u32,
    dep_records: Vec<&'static [u8]>,
    impls_index: Option<ImplsBySelfIndex>,
    crate_name: String,
    fail_fast: bool,
    lazy_mode: bool,
    whole_workspace_lazy: bool,
    lazy_reached_consts: Option<FastSet<u32>>,
    deferred_sigs: Option<DeferredFnSigs>,
    pub timings: ColdTimings,
    early_stop: bool,
}

pub fn build_crate_with_shared_deps_timed(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    base: &SharedBaseDeps,
    extra: &[std::sync::Arc<SharedDepRecord>],
    config: ColdConfig,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
) -> R<(ColdProgram, ColdTimings)> {
    build_crate_with_deps_impl(
        root,
        load,
        Vec::new(),
        Some((base, extra)),
        config,
        false,
        None,
        worker_cap,
        pool_lock,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn build_crate_with_shared_deps_timed_lazy(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    base: &SharedBaseDeps,
    extra: &[std::sync::Arc<SharedDepRecord>],
    config: ColdConfig,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    lazy: Option<&LazyConfig>,
) -> R<(ColdProgram, ColdTimings)> {
    build_crate_with_deps_impl(
        root,
        load,
        Vec::new(),
        Some((base, extra)),
        config,
        false,
        None,
        worker_cap,
        pool_lock,
        lazy,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn prepare_and_check_crate(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    base: &SharedBaseDeps,
    extra: &[std::sync::Arc<SharedDepRecord>],
    config: ColdConfig,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    on_early_ready: Option<&mut dyn FnMut(&mut World)>,
) -> R<PreparedCrate> {
    prepare_and_check_impl(
        root,
        load,
        Vec::new(),
        Some((base, extra)),
        config,
        false,
        None,
        worker_cap,
        pool_lock,
        on_early_ready,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn prepare_and_check_crate_lazy(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    base: &SharedBaseDeps,
    extra: &[std::sync::Arc<SharedDepRecord>],
    config: ColdConfig,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    on_early_ready: Option<&mut dyn FnMut(&mut World)>,
    lazy: Option<&LazyConfig>,
) -> R<PreparedCrate> {
    prepare_and_check_impl(
        root,
        load,
        Vec::new(),
        Some((base, extra)),
        config,
        false,
        None,
        worker_cap,
        pool_lock,
        on_early_ready,
        lazy,
    )
}

pub fn upgrade_prepared_deps(
    prepared: &mut PreparedCrate,
    base: &SharedBaseDeps,
    final_extra: &[std::sync::Arc<SharedDepRecord>],
) -> R<()> {
    let base_len = base.raw_recs.len();
    if prepared.world.ext.recs.len() != base_len + final_extra.len() {
        return Err(Error::Missing("dependency export count changed between stages".to_string()));
    }
    let mut changed = false;
    for (i, dep) in final_extra.iter().enumerate() {
        let slot = base_len + i;
        if !std::ptr::eq(prepared.dep_records[slot].as_ptr(), dep.bytes.as_ptr()) || prepared.dep_records[slot].len() != dep.bytes.len() {
            if prepared.world.ext.recs[slot].defs() != dep.record.defs() {
                return Err(Error::Missing("dependency export defs changed between stages".to_string()));
            }
            prepared.dep_records[slot] = dep.bytes;
            prepared.world.ext.recs[slot] = dep.record;
            changed = true;
        }
    }
    if !changed {
        return Ok(());
    }
    assert!(prepared.world.ext.mono_miss.is_empty());
    assert!(prepared.world.ext.mono_index.is_empty());
    let universe = nanorust_export::Universe::from_records(prepared.world.ext.recs.clone())
        .map_err(|_| Error::Unsupported("export record", u32::MAX))?;
    prepared.world.ext.universe = Some(std::sync::Arc::new(universe));
    prepared.world.ext.drop_memo.clear();
    prepared.world.ext.clear_nrx_meta_cache();
    prepared.world.layouts.clear();
    prepared.world.layout_of.clear();
    let mut layout_recs = (*base.layout_recs).clone();
    let mut has_extra_layouts = false;
    let mut mono_recs = (*base.mono_recs).clone();
    let mut has_extra_monos = false;
    let mut any_cross_v0 = false;
    for (i, dep) in final_extra.iter().enumerate() {
        let id = (base_len + i) as u16;
        if dep.has_valid_layouts {
            layout_recs.push(id);
            if !dep.layout_entries.is_empty() {
                has_extra_layouts = true;
            }
        }
        if dep.has_monos {
            mono_recs.push(id);
            has_extra_monos = true;
            if dep.has_cross_crate_v0_mono {
                any_cross_v0 = true;
            }
        }
    }
    prepared.world.ext.layout_recs = std::sync::Arc::new(layout_recs);
    if !has_extra_layouts {
        prepared
            .world
            .install_layout_index_arc(std::sync::Arc::clone(&base.layout_sorted), prepared.world.ext.layout_recs.len());
    } else {
        let mut extra_lay: Vec<(u64, u16, u32)> = Vec::new();
        for (i, dep) in final_extra.iter().enumerate() {
            if dep.has_valid_layouts {
                let rec_id = (base_len + i) as u16;
                for &(key, row) in &dep.layout_entries {
                    extra_lay.push((key, rec_id, row));
                }
            }
        }
        extra_lay.sort_unstable();
        let a = &*base.layout_sorted;
        let b = &extra_lay;
        let mut merged = Vec::with_capacity(a.len() + b.len());
        let (mut ia, mut ib) = (0usize, 0usize);
        while ia < a.len() && ib < b.len() {
            if a[ia] <= b[ib] {
                merged.push(a[ia]);
                ia += 1;
            } else {
                merged.push(b[ib]);
                ib += 1;
            }
        }
        merged.extend_from_slice(&a[ia..]);
        merged.extend_from_slice(&b[ib..]);
        prepared
            .world
            .install_layout_index_arc(std::sync::Arc::from(merged), prepared.world.ext.layout_recs.len());
    }
    prepared.world.ext.mono_recs = std::sync::Arc::new(mono_recs);
    if !has_extra_monos {
        prepared
            .world
            .install_mono_index_arc(std::sync::Arc::clone(&base.mono_sorted), prepared.world.ext.mono_recs.len());
    } else if any_cross_v0 {
        let sorted = World::build_mono_index_data(&prepared.world.ext.recs, &prepared.world.ext.mono_recs, None, &FastSet::default());
        prepared
            .world
            .install_mono_index_arc(std::sync::Arc::from(sorted), prepared.world.ext.mono_recs.len());
    } else {
        let mut extra_mono: Vec<(u64, u16, u32)> = Vec::new();
        for (i, dep) in final_extra.iter().enumerate() {
            if dep.has_monos {
                let rec_id = (base_len + i) as u16;
                for &(key, row) in &dep.mono_entries {
                    extra_mono.push((key, rec_id, row));
                }
            }
        }
        extra_mono.sort_by_key(|e| e.0);
        let a = &*base.mono_sorted;
        let b = &extra_mono;
        let mut merged = Vec::with_capacity(a.len() + b.len());
        let (mut ia, mut ib) = (0usize, 0usize);
        while ia < a.len() && ib < b.len() {
            if a[ia].0 <= b[ib].0 {
                merged.push(a[ia]);
                ia += 1;
            } else {
                merged.push(b[ib]);
                ib += 1;
            }
        }
        merged.extend_from_slice(&a[ia..]);
        merged.extend_from_slice(&b[ib..]);
        prepared
            .world
            .install_mono_index_arc(std::sync::Arc::from(merged), prepared.world.ext.mono_recs.len());
    }
    Ok(())
}

pub type VerifyEntry = (FuncId, u32, u8);
pub type LowerFinishOut = (ColdProgram, Vec<VerifyEntry>, ColdTimings);

pub fn lower_and_finish_crate(
    mut prepared: PreparedCrate,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    skip_front_verify: bool,
) -> R<LowerFinishOut> {
    prepared.world.ext.drop_memo.clear();
    prepared.world.layouts.clear();
    prepared.world.layout_of.clear();
    lower_and_finish_impl(prepared, worker_cap, pool_lock, skip_front_verify)
}

pub fn verify_and_prune_cold_program(built: &mut ColdProgram, crate_name: &str, to_verify: &[(FuncId, u32, u8)], strict: bool) {
    let mut scratch = crate::pool::take_verify_scratch();
    let mut verify_errors: Vec<(usize, String)> = Vec::new();
    for (idx, &(func, _, _)) in to_verify.iter().enumerate() {
        if func.index() < built.module.funcs.len()
            && built.module.funcs[func].body.is_some()
            && let Err(error) = if strict {
                nanorust_ir::verify_function_scratch(&built.module, func, &mut scratch)
            } else {
                nanorust_ir::verify_function_fast_scratch(&built.module, func, &mut scratch)
            }
        {
            verify_errors.push((idx, format!("ir verify: {error:?}")));
        }
    }
    crate::pool::put_verify_scratch(scratch);
    if verify_errors.is_empty() {
        return;
    }
    for (idx, msg) in verify_errors {
        let (func, id, kind) = to_verify[idx];
        built.module.funcs[func].body = None;
        built.module.funcs[func].linkage = Linkage::Import;
        if kind == 0 {
            built.lowered = built.lowered.saturating_sub(1);
        } else if kind == 1 {
            built.monomorphized = built.monomorphized.saturating_sub(1);
        }
        let label = if kind == 2 {
            let parent = built.world.closures[id as usize].parent_def;
            format!("{}::__closure_{id}", built.world.path(parent))
        } else {
            built.world.path(id)
        };
        let err = Error::Missing(msg);
        if strict {
            let span_def = if kind == 2 {
                built.world.closures[id as usize].parent_def
            } else {
                id
            };
            panic_strict(crate_name, "verify", &label, &format_error_span(&built.items, span_def, &err), &err);
        }
        built.refused.push((label, err));
    }
    for f in &mut built.module.funcs {
        if f.body.is_none() && f.linkage != Linkage::Import {
            f.linkage = Linkage::Import;
        }
    }
    let _ = canonicalize_module_with_map(&mut built.module);
}

#[allow(clippy::too_many_arguments)]
fn build_crate_with_deps_impl(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    shared_deps: Option<(&SharedBaseDeps, &[std::sync::Arc<SharedDepRecord>])>,
    config: ColdConfig,
    fail_fast: bool,
    verdict_cache: Option<&mut crate::verdict::ItemVerdictCache>,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    lazy: Option<&LazyConfig>,
) -> R<(ColdProgram, ColdTimings)> {
    let prepared = prepare_and_check_impl(
        root,
        load,
        deps,
        shared_deps,
        config,
        fail_fast,
        verdict_cache,
        worker_cap,
        pool_lock,
        None,
        lazy,
    )?;
    let (prog, _, timings) = lower_and_finish_impl(prepared, worker_cap, pool_lock, false)?;
    Ok((prog, timings))
}

#[allow(clippy::too_many_arguments)]
fn prepare_and_check_impl(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    shared_deps: Option<(&SharedBaseDeps, &[std::sync::Arc<SharedDepRecord>])>,
    config: ColdConfig,
    fail_fast: bool,
    verdict_cache: Option<&mut crate::verdict::ItemVerdictCache>,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    on_early_ready: Option<&mut dyn FnMut(&mut World)>,
    lazy: Option<&LazyConfig>,
) -> R<PreparedCrate> {
    let empty = BTreeMap::new();
    prepare_and_check_impl_with_aliases(
        root,
        load,
        deps,
        shared_deps,
        config,
        fail_fast,
        verdict_cache,
        worker_cap,
        pool_lock,
        on_early_ready,
        &empty,
        lazy,
    )
}

fn inline_mod_subdir(prefix: &str, name: &str) -> Vec<String> {
    let mut parts: Vec<String> = Vec::new();
    for seg in prefix.split("::") {
        if let Some(m) = seg.strip_prefix("mod ")
            && !m.is_empty()
        {
            parts.push(m.to_string());
        }
    }
    if parts.last().is_some_and(|last| last == name) {
        parts.pop();
    }
    parts
}

fn register_extern_aliases(world: &mut World, aliases: &BTreeMap<String, String>) {
    if aliases.is_empty() {
        return;
    }
    for (alias, real_krate) in aliases {
        let alias_sym = world.syms.intern(alias);
        if world.workspace_crates.contains_key(&alias_sym) {
            continue;
        }
        let real_sym = world.syms.intern(real_krate);
        if let Some(&ws_def) = world.workspace_crates.get(&real_sym) {
            std::sync::Arc::make_mut(&mut world.workspace_crates).insert(alias_sym, ws_def);
            continue;
        }
        let target = world
            .ext
            .recs
            .iter()
            .enumerate()
            .find(|(_, rec)| rec.krate() == real_krate.as_str())
            .and_then(|(rec_id, _)| {
                world
                    .ext
                    .universe
                    .as_ref()
                    .and_then(|u| u.crate_root(rec_id as u32))
                    .map(|d| (rec_id as u16, d.def))
            });
        if let Some((rec_id, root_row)) = target
            && let Some(ext_def) = world.def_for_rec_def(rec_id, root_row)
        {
            std::sync::Arc::make_mut(&mut world.workspace_crates).insert(alias_sym, ext_def);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn prepare_and_check_impl_with_aliases(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    shared_deps: Option<(&SharedBaseDeps, &[std::sync::Arc<SharedDepRecord>])>,
    config: ColdConfig,
    fail_fast: bool,
    verdict_cache: Option<&mut crate::verdict::ItemVerdictCache>,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    on_early_ready: Option<&mut dyn FnMut(&mut World)>,
    extern_aliases: &BTreeMap<String, String>,
    lazy: Option<&LazyConfig>,
) -> R<PreparedCrate> {
    let strict = ColdConfig::strict_no_fallback();
    let default_lazy = LazyConfig {
        enabled: true,
        whole_workspace: false,
        include_pub_roots: false,
        roots: Vec::new(),
    };
    let active_lazy: Option<&LazyConfig> = match lazy {
        Some(cfg) if cfg.enabled => Some(cfg),
        Some(_) => None,
        None if ColdConfig::lazy_bin() => Some(&default_lazy),
        None => None,
    };
    let lazy_mode = active_lazy.is_some();
    let whole_workspace_lazy = active_lazy.is_some_and(|cfg| cfg.whole_workspace);
    let crate_name_for_diag = config.crate_name.clone();
    let overflow_checks_cfg = config.overflow_checks;
    let cfg_for_bridge = config.cfg.clone();
    let mut timings = ColdTimings::default();
    let t0 = std::time::Instant::now();
    let mut world = World::new();
    world.overflow_checks = config.overflow_checks;
    world.skip_nrx_meta = whole_workspace_lazy;
    world.panic_symbols = std::sync::Arc::new(config.panic_symbols);
    let mut prebuilt_impls_index: Option<ImplsBySelfIndex> = None;
    let dep_records = if let Some((base, extra)) = shared_deps {
        let (bytes, impls_idx) = install_shared_deps(&mut world, base, extra)?;
        prebuilt_impls_index = impls_idx;
        bytes
    } else {
        let bytes = deps.clone();
        if !deps.is_empty() {
            world
                .load_records(deps, None)
                .map_err(|_| Error::Unsupported("export record", u32::MAX))?;
            let mut layout_recs = Vec::new();
            for (idx, rec) in world.ext.recs.iter().enumerate() {
                if rec_has_valid_layouts(rec) {
                    layout_recs.push(idx as u16);
                }
            }
            world.ext.layout_recs = std::sync::Arc::new(layout_recs);
        }
        bytes
    };
    let deps_preindexed = shared_deps.is_some();
    register_extern_aliases(&mut world, extern_aliases);
    timings.load_records_ns = t0.elapsed().as_nanos() as u64;
    let t1 = std::time::Instant::now();
    let mut items = Items {
        cfg: config.cfg,
        skip_keys: true,
        ..Items::default()
    };
    let recs_snap = world.ext.recs.clone();
    let has_ext = !recs_snap.is_empty();
    let mono_recs_snap = world.ext.mono_recs.clone();
    let layout_recs_snap = world.ext.layout_recs.clone();
    let local_rec_snap = world.ext.local_rec;
    let local_shards_snap = world.ext.local_shards.clone();
    let local_bodies_end: usize;
    let local_defs_end: u32;
    let mut checked_map: Vec<Option<Typeck>> = Vec::new();
    let mut checked_count = 0usize;
    let mut verdict_hits = 0usize;
    let mut verdict_misses = 0usize;
    let mut refused = Vec::new();
    let mut bodies = 0usize;
    let collect_err: Option<Error>;
    let mut sig_err: Option<Error> = None;
    let mut impls_index: Option<ImplsBySelfIndex> = prebuilt_impls_index;
    let workspace_deps = parallel_ensure_dep_derives(config.workspace_deps, overflow_checks_cfg, items.cfg.as_deref());
    if deps_preindexed {
        let root_node = root.file.ast.root();
        items.push_file(root, String::new());
        let mut err: Option<Error> = None;
        let mut lbe = 0usize;
        let mut lde = 0u32;
        if let Err(e) = collect(&mut world, &mut items, 0, root_node, 0, load) {
            err = Some(e);
        } else {
            lbe = items.bodies.len();
            lde = world.def_kind.len() as u32;
            for mut dep in workspace_deps {
                let dep_name = world.syms.intern(&dep.name);
                let dep_root = world.add_def(DefKind::Crate, dep_name, crate::world::NONE, crate::world::NONE);
                std::sync::Arc::make_mut(&mut world.workspace_crates).insert(dep_name, dep_root);
                let dep_root_sf = dep.root;
                let dep_root_node = dep_root_sf.file.ast.root();
                let dep_file_idx = items.files.len() as u32;
                items.push_file(dep_root_sf, String::new());
                let mut dep_load = |parent: &str, name: &str, prefix: &str| -> Option<SourceFile> {
                    let parent_path = std::path::Path::new(parent);
                    let dir = parent_path.parent()?;
                    let stem = parent_path.file_stem()?.to_str()?;
                    let base = if matches!(stem, "lib" | "main" | "mod") {
                        dir.to_path_buf()
                    } else {
                        dir.join(stem)
                    };
                    let mut candidates = vec![base.join(format!("{name}.rs")), base.join(name).join("mod.rs")];
                    let inline_segs = inline_mod_subdir(prefix, name);
                    if !inline_segs.is_empty() {
                        let mut sub = dir.to_path_buf();
                        for seg in &inline_segs {
                            sub.push(seg);
                        }
                        candidates.push(sub.join(format!("{name}.rs")));
                        candidates.push(sub.join(name).join("mod.rs"));
                    }
                    for candidate in candidates {
                        if let Some(sf) = dep.files.remove(&candidate) {
                            return Some(sf);
                        }
                    }
                    let target_rs = format!("{name}.rs");
                    let found = dep
                        .files
                        .keys()
                        .find(|p| {
                            p.starts_with(dir)
                                && (p.file_name().and_then(|n| n.to_str()) == Some(target_rs.as_str())
                                    || (p.file_name().and_then(|n| n.to_str()) == Some("mod.rs")
                                        && p.parent().and_then(|par| par.file_name()).and_then(|n| n.to_str()) == Some(name)))
                        })
                        .cloned();
                    if let Some(found) = found {
                        return dep.files.remove(&found);
                    }
                    None
                };
                if let Err(e) = collect(&mut world, &mut items, dep_file_idx, dep_root_node, dep_root, &mut dep_load) {
                    err = Some(e);
                    break;
                }
            }
        }
        local_bodies_end = lbe;
        local_defs_end = lde;
        collect_err = err;
        timings.collect_ns = t1.elapsed().as_nanos() as u64;
    } else {
        let mut idx_tasks: Vec<u8> = Vec::with_capacity(3);
        if has_ext {
            idx_tasks.push(0);
        }
        if !mono_recs_snap.is_empty() {
            idx_tasks.push(1);
        }
        if !layout_recs_snap.is_empty() {
            idx_tasks.push(2);
        }
        let idx_next = AtomicUsize::new(0);
        type ImplsData = (Vec<(u64, u16, u32)>, FastMap<u128, (u32, u32)>);
        let impls_res: std::sync::Mutex<Option<ImplsData>> = std::sync::Mutex::new(None);
        let mono_res: std::sync::Mutex<Option<Vec<(u64, u16, u32)>>> = std::sync::Mutex::new(None);
        let layout_res: std::sync::Mutex<Option<Vec<(u64, u16, u32)>>> = std::sync::Mutex::new(None);
        let collect_cell = std::cell::RefCell::new(Some((&mut world, &mut items, root, workspace_deps, load)));
        let run_idx_tasks = || loop {
            let pos = idx_next.fetch_add(1, Ordering::Relaxed);
            if pos >= idx_tasks.len() {
                break;
            }
            match idx_tasks[pos] {
                0 => {
                    let data = World::build_impls_by_self_data(&recs_snap);
                    *impls_res.lock().unwrap_or_else(|e| e.into_inner()) = Some(data);
                }
                1 => {
                    let data = World::build_mono_index_data(&recs_snap, &mono_recs_snap, local_rec_snap, &local_shards_snap);
                    *mono_res.lock().unwrap_or_else(|e| e.into_inner()) = Some(data);
                }
                _ => {
                    let data = World::build_layout_index_data(&recs_snap, &layout_recs_snap);
                    *layout_res.lock().unwrap_or_else(|e| e.into_inner()) = Some(data);
                }
            }
        };
        let collect_out: std::sync::Mutex<(usize, u32, Option<Error>, u64)> = std::sync::Mutex::new((0, 0, None, 0));
        let desired_collect_workers = (1 + idx_tasks.len()).min(crate::pool::max_workers());
        struct SyncCollectCell<'a, T>(&'a std::cell::RefCell<Option<T>>);
        unsafe impl<T> Sync for SyncCollectCell<'_, T> {}
        impl<'a, T> SyncCollectCell<'a, T> {
            fn take(&self) -> Option<T> {
                self.0.borrow_mut().take()
            }
        }
        let sync_cell = SyncCollectCell(&collect_cell);
        crate::pool::run_workers(desired_collect_workers, |wi, _| {
            if wi == 0 {
                let (w, it, root_sf, ws_deps, load_fn) = sync_cell.take().expect("collect slot");
                let root_node = root_sf.file.ast.root();
                it.push_file(root_sf, String::new());
                let mut err: Option<Error> = None;
                let mut lbe = 0usize;
                let mut lde = 0u32;
                if let Err(e) = collect(w, it, 0, root_node, 0, load_fn) {
                    err = Some(e);
                } else {
                    lbe = it.bodies.len();
                    lde = w.def_kind.len() as u32;
                    for mut dep in ws_deps {
                        let dep_name = w.syms.intern(&dep.name);
                        let dep_root = w.add_def(DefKind::Crate, dep_name, crate::world::NONE, crate::world::NONE);
                        std::sync::Arc::make_mut(&mut w.workspace_crates).insert(dep_name, dep_root);
                        let dep_root_sf = dep.root;
                        let dep_root_node = dep_root_sf.file.ast.root();
                        let dep_file_idx = it.files.len() as u32;
                        it.push_file(dep_root_sf, String::new());
                        let mut dep_load = |parent: &str, name: &str, prefix: &str| -> Option<SourceFile> {
                            let parent_path = std::path::Path::new(parent);
                            let dir = parent_path.parent()?;
                            let stem = parent_path.file_stem()?.to_str()?;
                            let base = if matches!(stem, "lib" | "main" | "mod") {
                                dir.to_path_buf()
                            } else {
                                dir.join(stem)
                            };
                            let mut candidates = vec![base.join(format!("{name}.rs")), base.join(name).join("mod.rs")];
                            let inline_segs = inline_mod_subdir(prefix, name);
                            if !inline_segs.is_empty() {
                                let mut sub = dir.to_path_buf();
                                for seg in &inline_segs {
                                    sub.push(seg);
                                }
                                candidates.push(sub.join(format!("{name}.rs")));
                                candidates.push(sub.join(name).join("mod.rs"));
                            }
                            for candidate in candidates {
                                if let Some(sf) = dep.files.remove(&candidate) {
                                    return Some(sf);
                                }
                            }
                            let target_rs = format!("{name}.rs");
                            let found = dep
                                .files
                                .keys()
                                .find(|p| {
                                    p.starts_with(dir)
                                        && (p.file_name().and_then(|n| n.to_str()) == Some(target_rs.as_str())
                                            || (p.file_name().and_then(|n| n.to_str()) == Some("mod.rs")
                                                && p.parent().and_then(|par| par.file_name()).and_then(|n| n.to_str()) == Some(name)))
                                })
                                .cloned();
                            if let Some(found) = found {
                                return dep.files.remove(&found);
                            }
                            None
                        };
                        if let Err(e) = collect(w, it, dep_file_idx, dep_root_node, dep_root, &mut dep_load) {
                            err = Some(e);
                            break;
                        }
                    }
                }
                let ns = t1.elapsed().as_nanos() as u64;
                *collect_out.lock().unwrap_or_else(|e| e.into_inner()) = (lbe, lde, err, ns);
            }
            run_idx_tasks();
        });
        let (lbe, lde, cerr, cns) = collect_out.into_inner().unwrap_or_else(|e| e.into_inner());
        local_bodies_end = lbe;
        local_defs_end = lde;
        collect_err = cerr;
        timings.collect_ns = cns;
        if let Some((pool, ranges)) = impls_res.into_inner().unwrap_or_else(|e| e.into_inner()) {
            let pool_arc: std::sync::Arc<[(u64, u16, u32)]> = std::sync::Arc::from(pool);
            let ranges_arc = std::sync::Arc::new(ranges);
            impls_index = Some((std::sync::Arc::clone(&pool_arc), std::sync::Arc::clone(&ranges_arc)));
            world.install_impls_by_self_index_arc(pool_arc, ranges_arc);
        }
        if let Some(sorted) = mono_res.into_inner().unwrap_or_else(|e| e.into_inner()) {
            world.install_mono_index_arc(std::sync::Arc::from(sorted), mono_recs_snap.len());
        }
        if let Some(sorted) = layout_res.into_inner().unwrap_or_else(|e| e.into_inner()) {
            world.install_layout_index_arc(std::sync::Arc::from(sorted), layout_recs_snap.len());
        }
    }
    if let Some(e) = collect_err {
        return Err(e);
    }
    register_extern_aliases(&mut world, extern_aliases);
    if !fail_fast {
        bridge_external_rlib_crates(
            &mut world,
            &mut items,
            &crate_name_for_diag,
            overflow_checks_cfg,
            cfg_for_bridge.as_deref(),
        )?;
    }
    if whole_workspace_lazy {
        collect_ws_dep_body_items(&mut world, &mut items, local_bodies_end);
    }
    collect_adt_reprs(&mut world, &items);
    let t2 = std::time::Instant::now();
    let mut deferred_sigs: Option<DeferredFnSigs> = None;
    if whole_workspace_lazy && items.pending.len() >= 40_000 {
        let mut all_pending = std::mem::take(&mut items.pending);
        all_pending.sort_unstable();
        let (skeleton, deferred) = partition_lazy_skeleton(&mut world, &mut items, all_pending);
        items.pending = skeleton;
        if let Err(e) = lower_signatures(&mut world, &mut items) {
            sig_err = Some(e);
        }
        if sig_err.is_none() {
            let mut deferred = deferred;
            let failed_skeleton: Vec<u32> = items.signature_errors.iter().map(|&(d, _)| d).collect();
            for d in failed_skeleton {
                if let Some(&f) = items.def_file.get(&d) {
                    let croot = world.crate_root_of(d);
                    let sym = world.def_name[d as usize];
                    if matches!(world.kind(d), DefKind::Fn | DefKind::AssocFn) {
                        deferred.known_fn_syms.insert(sym);
                        deferred.skeleton_fns.entry((croot, sym)).or_default().push((d, f));
                    } else if matches!(world.kind(d), DefKind::Impl) {
                        deferred.by_def.entry(d).or_insert((f, 2));
                    }
                }
            }
            items.signature_errors.clear();
            deferred_sigs = Some(deferred);
        }
    } else if (whole_workspace_lazy && items.pending.len() >= 64) || (!lazy_mode && items.pending.len() >= 256) {
        let mut all_pending = std::mem::take(&mut items.pending);
        all_pending.sort_unstable();
        let mut skeleton: Vec<(u32, u32)> = Vec::with_capacity(all_pending.len());
        let mut par_fns: Vec<(u32, u32)> = Vec::new();
        let callbacks = const_shorthand_functions(&mut world, &items, &all_pending);
        for &(def, file) in &all_pending {
            if !callbacks.contains(&def) && is_plain_parallel_fn(&world, &items, def, file) {
                if world.kind(def) == DefKind::Fn {
                    populate_plain_fn_params(&mut world, &mut items, def, file);
                }
                par_fns.push((def, file));
            } else {
                skeleton.push((def, file));
            }
        }
        items.pending = skeleton;
        if let Err(e) = lower_signatures(&mut world, &mut items) {
            sig_err = Some(e);
        }
        if sig_err.is_none() && !par_fns.is_empty() {
            for &(def, file) in &par_fns {
                if world.kind(def) == DefKind::AssocFn {
                    populate_plain_fn_params(&mut world, &mut items, def, file);
                }
            }
            parallel_lower_fn_sigs(&mut world, &mut items, &par_fns, worker_cap, pool_lock, impls_index.as_ref());
            if !whole_workspace_lazy {
                world.nrx_meta_defs_len = 0;
                world.sync_nrx_meta();
            }
        }
    } else if let Err(e) = lower_signatures(&mut world, &mut items) {
        sig_err = Some(e);
    }
    timings.signatures_ns = t2.elapsed().as_nanos() as u64;
    if let Some(e) = sig_err {
        return Err(e);
    }
    if !fail_fast {
        crate::collect::retry_eval_local_consts(&mut world, &items, local_defs_end);
    }
    let mut signature_error_indices = if lazy_mode {
        Vec::new()
    } else {
        select_signature_errors(&items, &world, &crate_name_for_diag, strict, |def| def < local_defs_end)
    };
    let mut lazy_reached_defs: Option<FastSet<u32>> = None;
    let mut lazy_reached_opaque_owners: Option<FastSet<u32>> = None;
    let mut lazy_reached_consts: Option<FastSet<u32>> = None;
    if let Some(lazy_cfg) = active_lazy {
        let t3 = std::time::Instant::now();
        let scope_defs_end = if lazy_cfg.whole_workspace {
            world.def_kind.len() as u32
        } else {
            local_defs_end
        };
        let scope_bodies: Vec<u32> = if lazy_cfg.whole_workspace {
            items
                .bodies
                .iter()
                .copied()
                .filter(|d| !world.ext.def_src.contains_key(d))
                .collect()
        } else {
            items.bodies[..local_bodies_end].to_vec()
        };
        bodies = scope_bodies.len();
        checked_map.resize_with(world.def_kind.len(), || None);
        crate::collect::materialize_pub_reexports(&mut world, &items, local_defs_end);
        world.sync_nrx_meta();
        if let Some(cb) = on_early_ready {
            cb(&mut world);
        }
        let reach = run_lazy_check_waves(
            &mut world,
            &mut items,
            &scope_bodies,
            local_defs_end,
            scope_defs_end,
            lazy_cfg,
            &mut deferred_sigs,
            &mut checked_map,
            &mut checked_count,
            &mut refused,
            &mut verdict_hits,
            &mut verdict_misses,
            verdict_cache,
            worker_cap,
            pool_lock,
            impls_index.as_ref(),
            strict,
            fail_fast,
            &crate_name_for_diag,
        );
        let final_scope_defs_end = if lazy_cfg.whole_workspace {
            world.def_kind.len() as u32
        } else {
            scope_defs_end
        };
        signature_error_indices = select_signature_errors(&items, &world, &crate_name_for_diag, strict, |def| {
            def < final_scope_defs_end && (reach.is_enqueued(def) || reach.is_reached_adt(def))
        });
        lazy_reached_defs = Some(reach.enqueued_set());
        lazy_reached_opaque_owners = Some(reach.reached_opaque_owners);
        lazy_reached_consts = Some(reach.visited_consts);
        timings.check_ns = t3.elapsed().as_nanos() as u64;
    } else if !fail_fast || signature_error_indices.is_empty() {
        let t3 = std::time::Instant::now();
        let local_bodies: Vec<u32> = items.bodies[..local_bodies_end].to_vec();
        bodies = local_bodies.len();
        checked_map.resize_with(world.def_kind.len(), || None);
        let mut opaque_bodies: Vec<u32> = Vec::new();
        let mut regular_bodies: Vec<u32> = Vec::with_capacity(local_bodies.len());
        for def in local_bodies {
            if has_opaque_return(&world, def) {
                opaque_bodies.push(def);
            } else {
                regular_bodies.push(def);
            }
        }
        let mut stopped = false;
        if !opaque_bodies.is_empty() {
            let mut check_scratch = crate::pool::take_check_scratch();
            for def in opaque_bodies {
                let mut cx = Cx::new_with_scratch(&mut world, &items, def, check_scratch);
                let res = cx.check_fn();
                let (t, s) = cx.into_parts();
                check_scratch = s;
                match res {
                    Ok(()) => {
                        let idx = def as usize;
                        if idx >= checked_map.len() {
                            checked_map.resize_with(idx + 1, || None);
                        }
                        if checked_map[idx].is_none() {
                            checked_count += 1;
                        }
                        checked_map[idx] = Some(t);
                    }
                    Err(error) => {
                        if strict {
                            panic_strict(
                                &crate_name_for_diag,
                                "check",
                                &world.path(def),
                                &format_error_span(&items, def, &error),
                                &error,
                            );
                        }
                        refused.push((world.path(def), error));
                        if fail_fast {
                            stopped = true;
                            break;
                        }
                    }
                }
            }
            crate::pool::put_check_scratch(check_scratch);
        }
        crate::collect::materialize_pub_reexports(&mut world, &items, local_defs_end);
        world.sync_nrx_meta();
        if let Some(cb) = on_early_ready {
            cb(&mut world);
        }
        let mut verdict_env = if !stopped && !regular_bodies.is_empty() && verdict_cache.is_some() {
            Some(crate::verdict::VerdictEnv::new(&world, local_defs_end))
        } else {
            None
        };
        if !stopped && !regular_bodies.is_empty() {
            let regular_bodies = if let (Some(cache), Some(env)) = (verdict_cache.as_deref(), verdict_env.as_mut()) {
                let mut misses = Vec::with_capacity(regular_bodies.len());
                for def in regular_bodies {
                    if let Some(tc) = crate::verdict::try_replay_verdict(cache, &mut world, &items, env, def) {
                        let idx = def as usize;
                        if idx >= checked_map.len() {
                            checked_map.resize_with(idx + 1, || None);
                        }
                        if checked_map[idx].is_none() {
                            checked_count += 1;
                        }
                        checked_map[idx] = Some(tc);
                        verdict_hits += 1;
                    } else {
                        misses.push(def);
                        verdict_misses += 1;
                    }
                }
                misses
            } else {
                regular_bodies
            };
            let checked_now = regular_bodies.clone();
            let check_min = if regular_bodies.len() >= 800 {
                usize::MAX
            } else if regular_bodies.len() >= 400 {
                2
            } else {
                1
            };
            let (check_cap, _check_lease) = acquire_phase_cap(worker_cap, pool_lock, check_min, false);
            let check_workers = crate::pool::workers_for_cap(regular_bodies.len(), crate::pool::MIN_ITEMS_PER_WORKER_CHECK, check_cap);
            if regular_bodies.is_empty() {
            } else if check_workers <= 1 {
                let mut check_scratch = crate::pool::take_check_scratch();
                for def in regular_bodies {
                    let mut cx = Cx::new_with_scratch(&mut world, &items, def, check_scratch);
                    let res = cx.check_fn();
                    let (t, s) = cx.into_parts();
                    check_scratch = s;
                    match res {
                        Ok(()) => {
                            let idx = def as usize;
                            if idx >= checked_map.len() {
                                checked_map.resize_with(idx + 1, || None);
                            }
                            if checked_map[idx].is_none() {
                                checked_count += 1;
                            }
                            checked_map[idx] = Some(t);
                        }
                        Err(error) => {
                            if strict {
                                panic_strict(
                                    &crate_name_for_diag,
                                    "check",
                                    &world.path(def),
                                    &format_error_span(&items, def, &error),
                                    &error,
                                );
                            }
                            refused.push((world.path(def), error));
                            if fail_fast {
                                break;
                            }
                        }
                    }
                }
                crate::pool::put_check_scratch(check_scratch);
            } else {
                let mut order: Vec<(usize, usize)> = regular_bodies
                    .iter()
                    .enumerate()
                    .map(|(i, &def)| (i, ast_body_weight(&world, &items, def)))
                    .collect();
                order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
                world.syms.freeze();
                let base_tys = world.tys.len() as u32;
                let base_defs = world.def_kind.len() as u32;
                let base_dyns = world.ext.dyn_hashes.len() as u32;
                let base_syms = world.syms.len() as u32;
                let base_closures = world.closures.len() as u32;
                let world_ref = crate::world::WorkerWorldRef::new(&world);
                let impls_ref = impls_index.as_ref();
                let next = AtomicUsize::new(0);
                let abort = AtomicBool::new(false);
                let mut worker_outs: Vec<CheckWorkerOut> = (0..check_workers).map(|_| CheckWorkerOut::default()).collect();
                crate::pool::run_workers_mut(&mut worker_outs, |_, out| {
                    let mut w_world = world_ref.clone_for_check(impls_ref);
                    let mut scratch = crate::pool::take_check_scratch();
                    loop {
                        if fail_fast && abort.load(Ordering::Relaxed) {
                            break;
                        }
                        let pos = next.fetch_add(1, Ordering::Relaxed);
                        if pos >= order.len() {
                            break;
                        }
                        let job_idx = order[pos].0;
                        let def = regular_bodies[job_idx];
                        let c0 = w_world.closures.len() as u32;
                        let mut cx = Cx::new_with_scratch(&mut w_world, &items, def, scratch);
                        let res = cx.check_fn();
                        let (t, s) = cx.into_parts();
                        scratch = s;
                        let c1 = w_world.closures.len() as u32;
                        if res.is_err() && fail_fast {
                            abort.store(true, Ordering::Relaxed);
                        }
                        out.jobs.push((job_idx, def, c0, c1, res.map(|()| t)));
                    }
                    crate::pool::put_check_scratch(scratch);
                    out.delta = Some(w_world.extract_delta_with_syms(base_tys, base_defs, base_dyns, base_syms));
                    out.extern_closure_syms = collect_worker_extern_closure_syms(&w_world, base_closures);
                    out.closures = w_world.closures.split_off(base_closures as usize);
                    let mut adts: Vec<u32> = w_world.ext.adt_loaded.iter().filter_map(|(&d, &ok)| ok.then_some(d)).collect();
                    adts.sort_unstable();
                    out.loaded_adts = adts;
                    let base_cv = world_ref.const_values();
                    if !std::sync::Arc::ptr_eq(&w_world.const_values, base_cv) {
                        let mut consts: Vec<(u32, crate::world::ConstVal)> = w_world
                            .const_values
                            .iter()
                            .filter(|(d, _)| !base_cv.contains_key(d))
                            .map(|(&d, v)| (d, v.clone()))
                            .collect();
                        consts.sort_by_key(|(d, _)| *d);
                        out.const_values = consts;
                    }
                });
                drop(_check_lease);
                let mut job_loc: Vec<Option<(usize, usize)>> = vec![None; regular_bodies.len()];
                for (wi, out) in worker_outs.iter().enumerate() {
                    for (ji, &(job_idx, _, _, _, _)) in out.jobs.iter().enumerate() {
                        job_loc[job_idx] = Some((wi, ji));
                    }
                }
                let mut adt_hashes: Vec<u128> = Vec::new();
                for out in &worker_outs {
                    let delta = out.delta.as_ref().expect("check worker delta");
                    for &adt in &out.loaded_adts {
                        let m_adt = world.translate_def_from_delta(delta, adt);
                        if let Some(&h) = world.def_hash.get(&m_adt) {
                            adt_hashes.push(h);
                        } else if let Some(&(rec_id, row)) = world.ext.def_src.get(&m_adt) {
                            adt_hashes.push(world.ext.recs[rec_id as usize].def_hash(row));
                        } else {
                            world.load_adt(m_adt);
                        }
                    }
                }
                adt_hashes.sort_unstable();
                adt_hashes.dedup();
                for h in adt_hashes {
                    if let Some(m_adt) = world.def_for_hash(h) {
                        world.load_adt(m_adt);
                    }
                }
                let mut merged_consts: Vec<(u32, crate::world::ConstVal)> = Vec::new();
                for out in &worker_outs {
                    let delta = out.delta.as_ref().expect("check worker delta");
                    for (d, val) in &out.const_values {
                        let md = world.translate_def_from_delta(delta, *d);
                        if !world.const_values.contains_key(&md) {
                            let mut v = val.clone();
                            translate_const_val_from_delta(&mut world, delta, &mut v);
                            merged_consts.push((md, v));
                        }
                    }
                }
                let had_new_consts = !merged_consts.is_empty();
                merged_consts.sort_by_key(|(d, _)| *d);
                if !merged_consts.is_empty() {
                    let cv = std::sync::Arc::make_mut(&mut world.const_values);
                    for (md, v) in merged_consts {
                        cv.entry(md).or_insert(v);
                    }
                }
                let mut memos: Vec<Vec<Ty>> = worker_outs
                    .iter()
                    .map(|out| vec![Ty::NONE; out.delta.as_ref().map_or(0, |d| d.kind.len())])
                    .collect();
                let mut w_cmaps: Vec<Vec<u32>> = worker_outs.iter().map(|out| vec![NONE; out.closures.len()]).collect();
                for wi in 0..worker_outs.len() {
                    let delta = worker_outs[wi].delta.as_ref().expect("check worker delta");
                    merge_worker_extern_closures(
                        &mut world,
                        delta,
                        base_closures,
                        base_closures,
                        &worker_outs[wi].closures,
                        &worker_outs[wi].extern_closure_syms,
                        &mut w_cmaps[wi],
                        &mut memos[wi],
                    );
                }
                let any_failed = worker_outs.iter().any(|out| out.jobs.iter().any(|(_, _, _, _, r)| r.is_err()));
                let use_par_translate = !fail_fast && !any_failed && worker_outs.len() >= 2 && regular_bodies.len() >= 64;
                if use_par_translate {
                    for &loc in &job_loc {
                        let Some((wi, ji)) = loc else {
                            continue;
                        };
                        let (_, _, c0, c1, ref outcome) = worker_outs[wi].jobs[ji];
                        if outcome.is_ok() && c1 > c0 {
                            let delta = worker_outs[wi].delta.as_ref().expect("check worker delta");
                            merge_worker_closure_range(
                                &mut world,
                                delta,
                                base_closures,
                                base_closures,
                                c0,
                                c1,
                                &worker_outs[wi].closures,
                                &mut w_cmaps[wi],
                                &mut memos[wi],
                            );
                        }
                    }
                    let mut def_maps: Vec<Vec<u32>> = Vec::with_capacity(worker_outs.len());
                    let mut sym_maps: Vec<Vec<u32>> = Vec::with_capacity(worker_outs.len());
                    for wi in 0..worker_outs.len() {
                        let delta = worker_outs[wi].delta.as_ref().expect("check worker delta");
                        let memo = &mut memos[wi];
                        let cmap = &w_cmaps[wi];
                        let cl = if cmap.is_empty() {
                            None
                        } else {
                            Some((base_closures, cmap.as_slice()))
                        };
                        let mut dmap = Vec::with_capacity(delta.new_def_hashes.len());
                        for i in 0..delta.new_def_hashes.len() {
                            dmap.push(world.translate_def_from_delta(delta, delta.base_defs + i as u32));
                        }
                        let mut smap = Vec::with_capacity(delta.new_syms.len());
                        for i in 0..delta.new_syms.len() {
                            smap.push(world.translate_sym_from_delta(delta, delta.base_syms + i as u32));
                        }
                        for rel in 0..delta.kind.len() {
                            if memo[rel].is_none() {
                                world.translate_ty_from_delta_with_closures(delta, cl, Ty(delta.base_tys + rel as u32), memo);
                            }
                        }
                        def_maps.push(dmap);
                        sym_maps.push(smap);
                    }
                    let memos_ref = &memos;
                    let cmaps_ref = &w_cmaps;
                    let def_maps_ref = &def_maps;
                    let sym_maps_ref = &sym_maps;
                    let mut par_items: Vec<(_, Vec<u32>)> = worker_outs
                        .iter_mut()
                        .map(|out| (std::mem::take(&mut out.jobs), Vec::new()))
                        .collect();
                    let deltas_ref: Vec<&WorkerWorldDelta> = worker_outs
                        .iter()
                        .map(|out| out.delta.as_ref().expect("check worker delta"))
                        .collect();
                    let def_kind_ref = &world.def_kind;
                    let def_parent_ref = &world.def_parent;
                    let def_src_ref = &world.ext.def_src;
                    let adt_loaded_ref = &world.ext.adt_loaded;
                    crate::pool::run_workers_mut(&mut par_items, |wi, (jobs, unloaded_adts)| {
                        let delta = deltas_ref[wi];
                        let ty_map = &memos_ref[wi];
                        let def_map = &def_maps_ref[wi];
                        let sym_map = &sym_maps_ref[wi];
                        let cmap = &cmaps_ref[wi];
                        for (_, _, _, _, outcome) in jobs.iter_mut() {
                            if let Ok(tc) = outcome {
                                translate_typeck_readonly(
                                    delta.base_tys,
                                    delta.base_defs,
                                    delta.base_syms,
                                    base_closures,
                                    ty_map,
                                    def_map,
                                    sym_map,
                                    cmap,
                                    tc,
                                );
                                if !def_src_ref.is_empty() {
                                    for res in &tc.res {
                                        if let Res::Def(def) = *res
                                            && (def as usize) < def_kind_ref.len()
                                        {
                                            let adt = match def_kind_ref[def as usize] {
                                                DefKind::Struct | DefKind::Enum | DefKind::Union => def,
                                                DefKind::Variant => def_parent_ref[def as usize],
                                                _ => NONE,
                                            };
                                            if adt != NONE && def_src_ref.contains_key(&adt) && !adt_loaded_ref.contains_key(&adt) {
                                                unloaded_adts.push(adt);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    });
                    let mut extra_adts: Vec<u32> = Vec::new();
                    for (wi, (jobs, adts)) in par_items.into_iter().enumerate() {
                        worker_outs[wi].jobs = jobs;
                        extra_adts.extend_from_slice(&adts);
                    }
                    if !extra_adts.is_empty() {
                        extra_adts.sort_unstable();
                        extra_adts.dedup();
                        for adt in extra_adts {
                            world.load_adt(adt);
                        }
                    }
                }
                let mut retry_scratch = None;
                for loc in job_loc {
                    let Some((wi, ji)) = loc else {
                        continue;
                    };
                    let (_, def, c0, c1, outcome) =
                        std::mem::replace(&mut worker_outs[wi].jobs[ji], (0, 0, 0, 0, Err(Error::Missing(String::new()))));
                    let delta = worker_outs[wi].delta.as_ref().expect("check worker delta");
                    let memo = &mut memos[wi];
                    let cmap = &mut w_cmaps[wi];
                    match outcome {
                        Ok(mut tc) => {
                            if !use_par_translate {
                                merge_worker_closure_range(
                                    &mut world,
                                    delta,
                                    base_closures,
                                    base_closures,
                                    c0,
                                    c1,
                                    &worker_outs[wi].closures,
                                    cmap,
                                    memo,
                                );
                                translate_typeck_from_delta(&mut world, delta, base_closures, cmap, &mut tc, memo);
                            }
                            let idx = def as usize;
                            if idx >= checked_map.len() {
                                checked_map.resize_with(idx + 1, || None);
                            }
                            if checked_map[idx].is_none() {
                                checked_count += 1;
                            }
                            checked_map[idx] = Some(tc);
                        }
                        Err(worker_err) => {
                            if had_new_consts {
                                let scratch = retry_scratch.take().unwrap_or_else(crate::pool::take_check_scratch);
                                let mut cx = Cx::new_with_scratch(&mut world, &items, def, scratch);
                                let retry_res = cx.check_fn();
                                let (t, s) = cx.into_parts();
                                retry_scratch = Some(s);
                                match retry_res {
                                    Ok(()) => {
                                        let idx = def as usize;
                                        if idx >= checked_map.len() {
                                            checked_map.resize_with(idx + 1, || None);
                                        }
                                        if checked_map[idx].is_none() {
                                            checked_count += 1;
                                        }
                                        checked_map[idx] = Some(t);
                                    }
                                    Err(error) => {
                                        if strict {
                                            panic_strict(
                                                &crate_name_for_diag,
                                                "check",
                                                &world.path(def),
                                                &format_error_span(&items, def, &error),
                                                &error,
                                            );
                                        }
                                        refused.push((world.path(def), error));
                                        if fail_fast {
                                            break;
                                        }
                                    }
                                }
                            } else {
                                if strict {
                                    panic_strict(
                                        &crate_name_for_diag,
                                        "check",
                                        &world.path(def),
                                        &format_error_span(&items, def, &worker_err),
                                        &worker_err,
                                    );
                                }
                                refused.push((world.path(def), worker_err));
                                if fail_fast {
                                    break;
                                }
                            }
                        }
                    }
                }
                if let Some(s) = retry_scratch {
                    crate::pool::put_check_scratch(s);
                }
            }
            if let (Some(cache), Some(env)) = (verdict_cache, verdict_env.as_mut()) {
                for def in checked_now {
                    if let Some(tc) = checked_map.get(def as usize).and_then(Option::as_ref) {
                        crate::verdict::record_verdict(cache, &world, &items, env, def, tc);
                    }
                }
            }
        }
        timings.check_ns = t3.elapsed().as_nanos() as u64;
    }
    if fail_fast && (!signature_error_indices.is_empty() || !refused.is_empty()) {
        return Ok(PreparedCrate {
            world,
            items,
            checked_map,
            checked_count,
            bodies,
            signature_error_indices,
            refused,
            verdict_hits,
            verdict_misses,
            local_defs_end,
            dep_records,
            impls_index,
            crate_name: crate_name_for_diag,
            fail_fast,
            lazy_mode,
            whole_workspace_lazy,
            lazy_reached_consts,
            deferred_sigs,
            timings,
            early_stop: true,
        });
    }
    let mut opaque_owners: Vec<u32> = world.opaque_owner.values().copied().collect();
    opaque_owners.sort_unstable();
    opaque_owners.dedup();
    for owner in opaque_owners {
        if lazy_mode {
            let reached = lazy_reached_defs.as_ref().is_some_and(|s| s.contains(&owner))
                || lazy_reached_opaque_owners.as_ref().is_some_and(|s| s.contains(&owner));
            if !reached {
                continue;
            }
        }
        if !whole_workspace_lazy && owner >= local_defs_end && world.async_fns.contains(&owner) {
            continue;
        }
        if world.ext.def_src.contains_key(&owner) {
            let owned_opqs: Vec<u32> = world
                .opaque_owner
                .iter()
                .filter_map(|(&opq, &o)| (o == owner).then_some(opq))
                .collect();
            let all_ext_handled = !owned_opqs.is_empty()
                && owned_opqs.iter().all(|&opq| {
                    if world.ext.def_src.contains_key(&opq) {
                        let _ = world.load_adt(opq);
                        world.ext_mono(opq, Tys::UNIT).is_some()
                            || world.async_meta.contains_key(&opq)
                            || world.opaque_concrete.contains_key(&opq)
                    } else {
                        false
                    }
                });
            if all_ext_handled {
                continue;
            }
        }
        let idx = owner as usize;
        if checked_map.get(idx).and_then(|o| o.as_ref()).is_none() && items.def_file.contains_key(&owner) {
            let scratch = crate::pool::take_check_scratch();
            let mut cx = Cx::new_with_scratch(&mut world, &items, owner, scratch);
            let res = if owner < local_defs_end {
                cx.check_fn()
            } else {
                cx.check_fn_nonstrict()
            };
            let (t, s) = cx.into_parts();
            crate::pool::put_check_scratch(s);
            if res.is_ok() {
                if idx >= checked_map.len() {
                    checked_map.resize_with(idx + 1, || None);
                }
                if checked_map[idx].is_none() {
                    checked_count += 1;
                }
                checked_map[idx] = Some(t);
            }
        }
    }
    if let Some(e) = sig_err {
        return Err(e);
    }
    let early_stop = fail_fast && (!signature_error_indices.is_empty() || !refused.is_empty());
    if fail_fast && !early_stop {
        let defs_before = world.def_kind.len();
        let impls_before = world.impl_self.len();
        let files_before = items.files.len();
        bridge_external_rlib_crates(
            &mut world,
            &mut items,
            &crate_name_for_diag,
            overflow_checks_cfg,
            cfg_for_bridge.as_deref(),
        )?;
        if world.def_kind.len() > defs_before || world.impl_self.len() > impls_before || items.files.len() > files_before {
            collect_adt_reprs(&mut world, &items);
            lower_signatures(&mut world, &mut items)?;
        }
        crate::collect::retry_eval_local_consts(&mut world, &items, local_defs_end);
    }
    if !early_stop {
        populate_async_meta(&mut world, &items, &checked_map);
        store_async_meta_nrx(&mut world);
    }
    Ok(PreparedCrate {
        world,
        items,
        checked_map,
        checked_count,
        bodies,
        signature_error_indices,
        refused,
        verdict_hits,
        verdict_misses,
        local_defs_end,
        dep_records,
        impls_index,
        crate_name: crate_name_for_diag,
        fail_fast,
        lazy_mode,
        whole_workspace_lazy,
        lazy_reached_consts,
        deferred_sigs,
        timings,
        early_stop,
    })
}

fn lower_and_finish_impl(
    prepared: PreparedCrate,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    skip_front_verify: bool,
) -> R<LowerFinishOut> {
    let PreparedCrate {
        mut world,
        mut items,
        mut checked_map,
        checked_count,
        bodies,
        signature_error_indices,
        mut refused,
        verdict_hits,
        verdict_misses,
        local_defs_end,
        dep_records,
        impls_index,
        crate_name: crate_name_for_diag,
        fail_fast,
        lazy_mode,
        whole_workspace_lazy,
        lazy_reached_consts,
        mut deferred_sigs,
        mut timings,
        early_stop,
    } = prepared;
    let signature_errors = signature_error_indices.len();
    let strict = ColdConfig::strict_no_fallback();
    let mut checked = checked_count;
    if early_stop {
        return Ok((
            ColdProgram {
                world,
                items,
                module: Module::new(),
                precompiled: BTreeMap::new(),
                bodies,
                checked,
                lowered: 0,
                monomorphized: 0,
                unresolved_extern_calls: 0,
                unresolved_extern_counts: BTreeMap::new(),
                signature_errors,
                signature_error_indices,
                refused,
                verdict_hits,
                verdict_misses,
            },
            Vec::new(),
            timings,
        ));
    }

    let t4 = std::time::Instant::now();
    let mut module = Module::new();
    let file_paths: Vec<String> = items.files.iter().map(|f| f.path.clone()).collect();
    let file_line_starts = build_file_line_starts_par(&items.files);
    let mut ctx = Ctx::new(file_paths.clone());
    ctx.file_line_starts = std::sync::Arc::clone(&file_line_starts);
    ctx.crate_name = crate_name_for_diag.clone();
    ctx.allow_cold_mono = true;
    ctx.allow_extern_import = !fail_fast;

    let mut decl_abi_errors: FastMap<u32, Error> = FastMap::default();
    for def in 0..world.def_kind.len() as u32 {
        if world.ext.def_src.contains_key(&def)
            || !matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn)
            || world.def_ty[def as usize].is_none()
            || world.def_params[def as usize] != 0
        {
            continue;
        }
        let is_checked = checked_map.get(def as usize).and_then(|o| o.as_ref()).is_some();
        if !is_checked && !world.foreign_defs.contains(&def) {
            let parent = world.def_parent[def as usize];
            let owner = if parent != NONE && world.kind(parent) == DefKind::Impl {
                world.def_parent[parent as usize]
            } else {
                parent
            };
            let nested_dep = def >= local_defs_end && owner != NONE && matches!(world.kind(owner), DefKind::Fn | DefKind::AssocFn);
            if nested_dep || (lazy_mode && (def < local_defs_end || whole_workspace_lazy)) {
                continue;
            }
        }
        let sig_ty = world.def_ty[def as usize];
        let (sig, args, ret) = match fn_abi(&mut world, sig_ty) {
            Ok(v) => v,
            Err(err) => {
                if is_checked {
                    decl_abi_errors.insert(def, err);
                }
                continue;
            }
        };
        let symbol = if let Some(ext_sym) = world.extern_symbols.get(&def) {
            ext_sym.clone()
        } else if world.path_eq(def, "crate::main") {
            "main".to_string()
        } else {
            cold_fn_symbol(&crate_name_for_diag, &world, def, &[])
        };
        let linkage = if is_checked {
            if def < local_defs_end || world.extern_symbols.contains_key(&def) {
                Linkage::Export
            } else {
                Linkage::Local
            }
        } else {
            Linkage::Import
        };
        let func = ctx.get_or_declare_func(&mut module, &symbol, sig.clone(), linkage, Visibility::Default);
        ctx.fns.insert(
            def,
            std::sync::Arc::new(FnAbi {
                can_unwind: !world.foreign_defs.contains(&def),
                func,
                args,
                ret,
                sig,
                arg_casts: Vec::new(),
                ret_cast: Vec::new(),
            }),
        );
    }

    timings.declare_ns = t4.elapsed().as_nanos() as u64;
    let mut merged_closures: FastMap<String, FuncId> = FastMap::default();
    let mut to_verify: Vec<(FuncId, u32, u8)> = Vec::with_capacity(checked_count);
    let mut pre_lowered: FastSet<u32> = FastSet::default();
    let t5 = std::time::Instant::now();
    let mut lowered = 0usize;
    let mut monomorphized = 0usize;
    let mut lower_scratch = crate::pool::take_lower_scratch();

    let const_eval_end = if whole_workspace_lazy {
        world.def_kind.len() as u32
    } else {
        local_defs_end
    };
    eval_missing_consts_and_statics(
        &mut world,
        &items,
        &checked_map,
        &mut module,
        &mut ctx,
        &mut lower_scratch,
        &mut pre_lowered,
        &mut to_verify,
        &mut lowered,
        const_eval_end,
        lazy_reached_consts.as_ref(),
    );

    let mut body_statics = std::collections::BTreeSet::new();
    for t in checked_map.iter().flatten() {
        if world.def_params[t.def as usize] == 0 {
            continue;
        }
        for res in &t.res {
            if let Res::Def(d) = *res
                && d < local_defs_end
                && world.kind(d) == DefKind::Static
            {
                body_statics.insert(d);
            }
        }
    }
    for def in 0..local_defs_end {
        if world.kind(def) != DefKind::Static
            || world.ext.def_src.contains_key(&def)
            || world.foreign_defs.contains(&def)
            || world.tls_statics.contains_key(&def)
            || !world.const_values.contains_key(&def)
            || lazy_reached_consts.as_ref().is_some_and(|reached| !reached.contains(&def))
        {
            continue;
        }
        let Some(&file) = items.def_file.get(&def) else { continue };
        let src = items.files[file as usize].src();
        let node = world.def_node[def as usize];
        let ty = world.def_ty[def as usize];
        if node == NONE || ty.is_none() || ty == Tys::ERROR || (!body_statics.contains(&def) && !node_is_unrestricted_pub(&src, node)) {
            continue;
        }
        let (mut t, _) = Cx::new(&mut world, &items, def).into_parts();
        t.body = node;
        t.ret = ty;
        let data_abi = std::sync::Arc::new(FnAbi {
            can_unwind: false,
            func: FuncId::new(module.funcs.len()),
            args: Vec::new(),
            ret: Pass::Ignore,
            sig: Signature::new(&[], &[]),
            arg_casts: Vec::new(),
            ret_cast: Vec::new(),
        });
        let mut lower = Lower::instance_with_scratch(&mut world, src, &t, &mut module, &mut ctx, data_abi, Vec::new(), &mut lower_scratch)
            .with_items(&items);
        let result = lower.static_data(def, ty, node);
        lower_scratch = lower.into_scratch();
        match result {
            Ok(id) => module.datas[id].linkage = Linkage::Export,
            Err(e) => refused.push((world.path(def), e)),
        }
    }

    if !decl_abi_errors.is_empty() {
        let mut retry_defs: Vec<u32> = decl_abi_errors.keys().copied().collect();
        retry_defs.sort_unstable();
        for def in retry_defs {
            let sig_ty = world.def_ty[def as usize];
            match fn_abi(&mut world, sig_ty) {
                Ok((sig, args, ret)) => {
                    decl_abi_errors.remove(&def);
                    let symbol = if let Some(ext_sym) = world.extern_symbols.get(&def) {
                        ext_sym.clone()
                    } else if world.path_eq(def, "crate::main") {
                        "main".to_string()
                    } else {
                        cold_fn_symbol(&crate_name_for_diag, &world, def, &[])
                    };
                    let linkage = if def < local_defs_end || world.extern_symbols.contains_key(&def) {
                        Linkage::Export
                    } else {
                        Linkage::Local
                    };
                    let func = ctx.get_or_declare_func(&mut module, &symbol, sig.clone(), linkage, Visibility::Default);
                    ctx.fns.insert(
                        def,
                        std::sync::Arc::new(FnAbi {
                            can_unwind: !world.foreign_defs.contains(&def),
                            func,
                            args,
                            ret,
                            sig,
                            arg_casts: Vec::new(),
                            ret_cast: Vec::new(),
                        }),
                    );
                }
                Err(err) => {
                    decl_abi_errors.insert(def, err);
                }
            }
        }
    }

    let mut concrete_jobs: Vec<u32> = Vec::with_capacity(checked_count);
    for (idx, slot) in checked_map.iter().enumerate() {
        if slot.is_none() || world.def_params[idx] != 0 {
            continue;
        }
        let def = idx as u32;
        if !whole_workspace_lazy && def >= local_defs_end && (world.async_fns.contains(&def) || !ctx.fns.contains_key(&def)) {
            continue;
        }
        if pre_lowered.contains(&def) {
            continue;
        }
        if !ctx.fns.contains_key(&def) {
            let err = decl_abi_errors
                .remove(&def)
                .unwrap_or(Error::Unsupported("fn without an ABI", u32::MAX));
            if strict {
                panic_strict(
                    &crate_name_for_diag,
                    "declare",
                    &world.path(def),
                    &format_error_span(&items, def, &err),
                    &err,
                );
            }
            refused.push((world.path(def), err));
            continue;
        }
        concrete_jobs.push(def);
    }

    if fail_fast && !refused.is_empty() {
        return Ok((
            ColdProgram {
                world,
                items,
                module,
                precompiled: ctx.precompiled,
                bodies,
                checked,
                lowered: 0,
                monomorphized: 0,
                unresolved_extern_calls: ctx.unresolved_extern_calls,
                unresolved_extern_counts: ctx.unresolved_extern_counts,
                signature_errors,
                signature_error_indices,
                refused,
                verdict_hits,
                verdict_misses,
            },
            Vec::new(),
            timings,
        ));
    }

    if fail_fast && concrete_jobs.len() >= 150 {
        let probe_count = concrete_jobs.len().min(4);
        let probe_jobs: Vec<u32> = concrete_jobs.drain(..probe_count).collect();
        for def in probe_jobs {
            let Some(t) = checked_map[def as usize].as_ref() else {
                continue;
            };
            let Some(abi) = ctx.fns.get(&def).cloned() else {
                continue;
            };
            let file = items.def_file[&def];
            let src = items.files[file as usize].src();
            let l = Lower::instance_with_scratch(
                &mut world,
                src,
                t,
                &mut module,
                &mut ctx,
                abi.clone(),
                Vec::new(),
                &mut lower_scratch,
            );
            match l.with_items(&items).lower_fn_with_scratch(&mut lower_scratch) {
                Ok(body) => {
                    module.funcs[abi.func].body = Some(body);
                    to_verify.push((abi.func, def, 0));
                }
                Err(error) => {
                    module.funcs[abi.func].linkage = Linkage::Import;
                    refused.push((world.path(def), error));
                    return Ok((
                        ColdProgram {
                            world,
                            items,
                            module,
                            precompiled: ctx.precompiled,
                            bodies,
                            checked,
                            lowered: 0,
                            monomorphized: 0,
                            unresolved_extern_calls: ctx.unresolved_extern_calls,
                            unresolved_extern_counts: ctx.unresolved_extern_counts,
                            signature_errors,
                            signature_error_indices,
                            refused,
                            verdict_hits,
                            verdict_misses,
                        },
                        Vec::new(),
                        timings,
                    ));
                }
            }
            if ctx.unresolved_extern_calls > 0 {
                return Ok((
                    ColdProgram {
                        world,
                        items,
                        module,
                        precompiled: ctx.precompiled,
                        bodies,
                        checked,
                        lowered: 0,
                        monomorphized: 0,
                        unresolved_extern_calls: ctx.unresolved_extern_calls,
                        unresolved_extern_counts: ctx.unresolved_extern_counts,
                        signature_errors,
                        signature_error_indices,
                        refused,
                        verdict_hits,
                        verdict_misses,
                    },
                    Vec::new(),
                    timings,
                ));
            }
        }
    }

    let mut merge_state = ModuleMergeState::from_module(&module);

    let lower_min = if concrete_jobs.len() >= 500 {
        usize::MAX
    } else if concrete_jobs.len() >= 250 {
        3
    } else {
        1
    };
    let (lower_cap, _lower_lease) = acquire_phase_cap(worker_cap, pool_lock, lower_min, false);
    let lower_workers = crate::pool::workers_for_cap(concrete_jobs.len(), crate::pool::MIN_ITEMS_PER_WORKER_LOWER, lower_cap);
    type WaveUpdate = LowerWaveUpdate;
    type LazyCheckedMap = FastMap<u32, Option<std::sync::Arc<Typeck>>>;
    type MainDeltaCursor = (WorkerWorldDelta, u32, u32, u32, u32, FastSet<u32>);
    type LowerSnapBase = (u32, u32, u32, u32);
    type ParLowerState = (
        Vec<DeclTemplateEntry>,
        LowerSnapBase,
        Vec<Option<LowerWorkerSession>>,
        FastMap<u64, WorkerIdMap>,
        Vec<ClosureSeed>,
        LazyCheckedMap,
        usize,
        Vec<WaveUpdate>,
        Option<MainDeltaCursor>,
        usize,
    );
    let mut par_state: Option<ParLowerState> = None;
    const MONO_EXPANSION_WAVES_MAX: usize = 512;
    let mut expansion_waves: FastMap<u32, usize> = FastMap::default();
    let _ = &dep_records;
    if lower_workers >= 2 {
        crate::pool::put_lower_scratch(lower_scratch);
        world.syms.freeze();
        let decl_template = build_decl_template(&ctx, &module);
        let snap_base: LowerSnapBase = (
            world.tys.len() as u32,
            world.def_kind.len() as u32,
            world.ext.dyn_hashes.len() as u32,
            world.syms.len() as u32,
        );
        let mut worker_maps: FastMap<u64, WorkerIdMap> = FastMap::default();
        let mut pending_closures: Vec<ClosureSeed> = Vec::new();
        let lazy_checked: FastMap<u32, Option<std::sync::Arc<Typeck>>> = FastMap::default();
        let synced_world_closures = world.closures.len();
        let wave_updates: Vec<WaveUpdate> = Vec::new();

        let mut indexed_jobs: Vec<(usize, u32)> = concrete_jobs.iter().copied().enumerate().collect();
        indexed_jobs.sort_by(|a, b| {
            ast_body_weight(&world, &items, b.1)
                .cmp(&ast_body_weight(&world, &items, a.1))
                .then_with(|| a.0.cmp(&b.0))
        });
        let world_ref = crate::world::WorkerWorldRef::new(&world);
        let impls_ref = impls_index.as_ref();
        let next = AtomicUsize::new(0);
        let mut slots: Vec<(Option<LowerWorkerSession>, Option<WorkerWaveDelta>)> = (0..lower_workers).map(|_| (None, None)).collect();
        crate::pool::run_workers_mut(&mut slots, |_, (sess_slot, out)| {
            let mut scratch = crate::pool::take_lower_scratch();
            let sess = sess_slot.get_or_insert_with(|| {
                init_lower_worker_session(
                    &world_ref,
                    impls_ref,
                    &decl_template,
                    &file_paths,
                    &file_line_starts,
                    &crate_name_for_diag,
                    !fail_fast,
                )
            });
            let mut results = Vec::new();
            loop {
                let pos = next.fetch_add(1, Ordering::Relaxed);
                if pos >= indexed_jobs.len() {
                    break;
                }
                let (slot_idx, def) = indexed_jobs[pos];
                let Some(t) = checked_map[def as usize].as_ref() else {
                    continue;
                };
                let Some(abi) = sess.w_ctx.fns.get(&def).cloned() else {
                    continue;
                };
                let file = items.def_file[&def];
                let src = items.files[file as usize].src();
                let sym = sess.w_module.funcs[abi.func].name.clone();
                let l = Lower::instance_with_scratch(
                    &mut sess.w_world,
                    src,
                    t,
                    &mut sess.w_module,
                    &mut sess.w_ctx,
                    abi.clone(),
                    Vec::new(),
                    &mut scratch,
                );
                let outcome = l.with_items(&items).lower_fn_with_scratch(&mut scratch);
                results.push(WorkerJobResult {
                    slot_idx,
                    def,
                    symbol: sym,
                    func: abi.func,
                    outcome,
                });
            }
            let delta = collect_worker_wave_delta(sess, results);
            crate::pool::put_lower_scratch(scratch);
            *out = Some(delta);
        });
        drop(_lower_lease);
        let mut sessions: Vec<Option<LowerWorkerSession>> = Vec::with_capacity(lower_workers);
        let mut deltas: Vec<WorkerWaveDelta> = Vec::with_capacity(lower_workers);
        for (s, d) in slots {
            sessions.push(s);
            deltas.push(d.expect("lower delta"));
        }
        merge_wave_deltas(
            deltas,
            concrete_jobs.len(),
            snap_base,
            &mut worker_maps,
            &mut world,
            &items,
            &mut module,
            &mut ctx,
            &mut merge_state,
            &mut merged_closures,
            &mut pending_closures,
            &mut to_verify,
            &mut refused,
            0,
            local_defs_end,
            strict,
            &crate_name_for_diag,
            "lower",
            None,
        );
        par_state = Some((
            decl_template,
            snap_base,
            sessions,
            worker_maps,
            pending_closures,
            lazy_checked,
            synced_world_closures,
            wave_updates,
            None,
            lower_workers,
        ));
        timings.lower_ns = t5.elapsed().as_nanos() as u64;
    } else {
        drop(_lower_lease);
        for &def in &concrete_jobs {
            let Some(t) = checked_map[def as usize].as_ref() else {
                continue;
            };
            let Some(abi) = ctx.fns.get(&def).cloned() else {
                continue;
            };
            let file = items.def_file[&def];
            let src = items.files[file as usize].src();
            let l = Lower::instance_with_scratch(
                &mut world,
                src,
                t,
                &mut module,
                &mut ctx,
                abi.clone(),
                Vec::new(),
                &mut lower_scratch,
            );
            match l.with_items(&items).lower_fn_with_scratch(&mut lower_scratch) {
                Ok(body) => {
                    module.funcs[abi.func].body = Some(body);
                    to_verify.push((abi.func, def, 0));
                }
                Err(error) => {
                    module.funcs[abi.func].linkage = Linkage::Import;
                    if strict {
                        panic_strict(
                            &crate_name_for_diag,
                            "lower",
                            &world.path(def),
                            &format_error_span(&items, def, &error),
                            &error,
                        );
                    }
                    refused.push((world.path(def), error));
                    if fail_fast {
                        break;
                    }
                }
            }
            if fail_fast && ctx.unresolved_extern_calls > 0 {
                break;
            }
        }
        crate::pool::put_lower_scratch(lower_scratch);
        timings.lower_ns = t5.elapsed().as_nanos() as u64;
    }

    for &def in &concrete_jobs {
        let idx = def as usize;
        if idx < checked_map.len() && world.def_params[idx] == 0 {
            checked_map[idx] = None;
        }
    }
    let t6 = std::time::Instant::now();
    let mut cursor = 0usize;
    let mut mono_lazy_checked: FastMap<u32, Option<std::sync::Arc<Typeck>>> =
        if let Some((_, _, _, _, _, lc, _, _, _, _)) = par_state.as_mut() {
            std::mem::take(lc)
        } else {
            FastMap::default()
        };
    let mut mono_check_pool: Option<LazyCheckPool> = None;
    while cursor < ctx.mono_queue.len() && (!fail_fast || (refused.is_empty() && ctx.unresolved_extern_calls == 0)) {
        let mut wave_items: Vec<(u32, Vec<Ty>, std::sync::Arc<FnAbi>, String)> = Vec::new();
        while cursor < ctx.mono_queue.len() {
            let (def, subst, abi) = ctx.mono_queue[cursor].clone();
            cursor += 1;
            let sym = module.funcs[abi.func].name.clone();
            wave_items.push((def, subst, abi, sym));
        }
        wave_items.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.3.cmp(&b.3)));
        for group in wave_items.chunk_by(|a, b| a.0 == b.0) {
            let def = group[0].0;
            let depth = expansion_waves.entry(def).and_modify(|n| *n += 1).or_insert(1);
            if *depth > MONO_EXPANSION_WAVES_MAX {
                return Err(Error::Unsupported("monomorphization recursion limit", world.def_node[def as usize]));
            }
        }

        let mono_min = if wave_items.len() >= 32 {
            usize::MAX
        } else if wave_items.len() >= 8 {
            2
        } else {
            1
        };
        let (mono_cap, mut mono_lease) = acquire_phase_cap(worker_cap, pool_lock, mono_min, false);
        let desired_wave_workers = crate::pool::workers_for_cap(wave_items.len(), crate::pool::MIN_ITEMS_PER_WORKER_MONO, mono_cap);

        if par_state.is_none() && desired_wave_workers < 2 {
            drop(mono_lease);
            let mut seq_scratch = crate::pool::take_lower_scratch();
            for (def, subst, abi, _sym) in wave_items {
                if fail_fast && (!refused.is_empty() || ctx.unresolved_extern_calls > 0) {
                    break;
                }
                let idx = def as usize;
                if checked_map.get(idx).and_then(|o| o.as_ref()).is_none()
                    && (lazy_mode || def >= local_defs_end || world.is_ext_origin(def))
                    && items.def_file.contains_key(&def)
                {
                    let in_lazy_scope = lazy_mode && (def < local_defs_end || (whole_workspace_lazy && !world.is_ext_origin(def)));
                    if let Some(ds) = deferred_sigs.as_mut() {
                        let (plain_batch, complex_batch) = ds.drain_for_wave(&world, &items, &[def], &[]);
                        if !complex_batch.is_empty() {
                            items.pending = complex_batch;
                            let _ = lower_signatures(&mut world, &mut items);
                        }
                        if !plain_batch.is_empty() {
                            parallel_lower_fn_sigs(&mut world, &mut items, &plain_batch, worker_cap, pool_lock, impls_index.as_ref());
                        }
                    }
                    let saved_ext_src = if !in_lazy_scope && world.def_params[def as usize] > 0 {
                        world.load_ext_bounds_meta(def);
                        if let Some(ks) = world.param_kinds(def) {
                            std::sync::Arc::make_mut(&mut world.def_param_kinds).entry(def).or_insert(ks);
                        }
                        world.ext.def_src.remove(&def)
                    } else {
                        None
                    };
                    let scratch = crate::pool::take_check_scratch();
                    let mut cx = Cx::new_with_scratch(&mut world, &items, def, scratch);
                    let res = if in_lazy_scope { cx.check_fn() } else { cx.check_fn_nonstrict() };
                    let (t, s) = cx.into_parts();
                    if let Some(src_entry) = saved_ext_src {
                        world.ext.def_src.insert(def, src_entry);
                    }
                    crate::pool::put_check_scratch(s);
                    match res {
                        Ok(()) => {
                            if idx >= checked_map.len() {
                                checked_map.resize_with(idx + 1, || None);
                            }
                            if in_lazy_scope && checked_map[idx].is_none() {
                                checked += 1;
                            }
                            populate_lazy_async_meta(&mut world, &items, &t, in_lazy_scope);
                            checked_map[idx] = Some(t);
                        }
                        Err(error) if in_lazy_scope => {
                            if strict {
                                panic_strict(
                                    &crate_name_for_diag,
                                    "check",
                                    &world.path(def),
                                    &format_error_span(&items, def, &error),
                                    &error,
                                );
                            }
                            refused.push((world.path(def), error));
                        }
                        Err(_) => {}
                    }
                }
                let Some(t) = checked_map.get(idx).and_then(|o| o.as_ref()) else {
                    continue;
                };
                let file = items.def_file[&def];
                let src = items.files[file as usize].src();
                let l = Lower::instance_with_scratch(&mut world, src, t, &mut module, &mut ctx, abi.clone(), subst, &mut seq_scratch);
                match l.with_items(&items).lower_fn_with_scratch(&mut seq_scratch) {
                    Ok(body) => {
                        module.funcs[abi.func].linkage = if def < local_defs_end && !world.is_ext_origin(def) {
                            Linkage::Export
                        } else {
                            Linkage::Local
                        };
                        module.funcs[abi.func].body = Some(body);
                        to_verify.push((abi.func, def, 1));
                    }
                    Err(error) => {
                        module.funcs[abi.func].linkage = Linkage::Import;
                        if strict {
                            panic_strict(
                                &crate_name_for_diag,
                                "mono",
                                &world.path(def),
                                &format_error_span(&items, def, &error),
                                &error,
                            );
                        }
                        refused.push((world.path(def), error));
                    }
                }
            }
            crate::pool::put_lower_scratch(seq_scratch);
            continue;
        }

        if par_state.is_none() {
            for tc in checked_map.iter().flatten() {
                ensure_typeck_extern_adts(&mut world, tc);
            }
            world.syms.freeze();
            merge_state = ModuleMergeState::from_module(&module);
            let decl_template = build_decl_template(&ctx, &module);
            let snap_base: LowerSnapBase = (
                world.tys.len() as u32,
                world.def_kind.len() as u32,
                world.ext.dyn_hashes.len() as u32,
                world.syms.len() as u32,
            );
            let worker_maps: FastMap<u64, WorkerIdMap> = FastMap::default();
            let mut pending_closures: Vec<ClosureSeed> = Vec::new();
            let mut cl_entries: Vec<(u32, Ty, std::sync::Arc<FnAbi>)> = ctx
                .closure_fns
                .iter()
                .map(|(&(id, key_ty), abi)| (id, key_ty, std::sync::Arc::clone(abi)))
                .collect();
            cl_entries.sort_by_key(|(id, _, abi)| (*id, abi.func.index()));
            for (cid, key_ty, abi) in cl_entries {
                let sym = module.funcs[abi.func].name.clone();
                if module.funcs[abi.func].body.is_some() {
                    merged_closures.entry(sym.clone()).or_insert(abi.func);
                    pending_closures.push(ClosureSeed {
                        closure_id: cid,
                        key_ty,
                        symbol: sym,
                        sig: abi.sig.clone(),
                        args: abi.args.clone(),
                        ret: abi.ret,
                        can_unwind: abi.can_unwind,
                        arg_casts: abi.arg_casts.clone(),
                        ret_cast: abi.ret_cast.clone(),
                    });
                }
            }
            let init_workers = desired_wave_workers.max(2);
            let world_ref = crate::world::WorkerWorldRef::new(&world);
            let impls_ref = impls_index.as_ref();
            let mut sessions: Vec<Option<LowerWorkerSession>> = (0..init_workers).map(|_| None).collect();
            crate::pool::run_workers_mut(&mut sessions, |_, slot| {
                *slot = Some(init_lower_worker_session(
                    &world_ref,
                    impls_ref,
                    &decl_template,
                    &file_paths,
                    &file_line_starts,
                    &crate_name_for_diag,
                    !fail_fast,
                ));
            });
            par_state = Some((
                decl_template,
                snap_base,
                sessions,
                worker_maps,
                pending_closures,
                FastMap::default(),
                world.closures.len(),
                Vec::new(),
                None,
                init_workers,
            ));
        }

        let (
            _decl_template,
            snap_base,
            sessions,
            worker_maps,
            pending_closures,
            _,
            synced_world_closures,
            wave_updates,
            latest_main_delta,
            max_touched_workers,
        ) = par_state.as_mut().expect("par state");
        let lazy_checked = &mut mono_lazy_checked;

        let mut need_check: Vec<u32> = Vec::new();
        type ActiveMonoItem = (u32, Vec<Ty>, std::sync::Arc<FnAbi>, String, bool);
        let mut active_items: Vec<ActiveMonoItem> = Vec::with_capacity(wave_items.len());
        for (def, subst, abi, sym) in wave_items {
            let idx = def as usize;
            if checked_map.get(idx).and_then(|o| o.as_ref()).is_some() {
                active_items.push((def, subst, abi, sym, false));
            } else if (lazy_mode || def >= local_defs_end || world.is_ext_origin(def)) && items.def_file.contains_key(&def) {
                if !lazy_checked.contains_key(&def) {
                    need_check.push(def);
                }
                active_items.push((def, subst, abi, sym, true));
            }
        }
        let mut wave_fn_sigs: Vec<(u32, Ty, bool)> = Vec::new();
        if let Some(ds) = deferred_sigs.as_mut() {
            let active_defs: Vec<u32> = active_items.iter().map(|(d, _, _, _, _)| *d).collect();
            let (plain_batch, complex_batch) = ds.drain_for_wave(&world, &items, &active_defs, &need_check);
            if !complex_batch.is_empty() {
                drop(mono_lease.take());
                items.pending = complex_batch.clone();
                let _ = lower_signatures(&mut world, &mut items);
                for (sd, _) in complex_batch {
                    wave_fn_sigs.push((sd, world.def_ty[sd as usize], world.def_has_self.contains(sd)));
                }
            }
            if !plain_batch.is_empty() {
                drop(mono_lease.take());
                for &(sd, sf) in &plain_batch {
                    if !items.params.contains_key(&sd) {
                        populate_plain_fn_params(&mut world, &mut items, sd, sf);
                    }
                }
                parallel_lower_fn_sigs(&mut world, &mut items, &plain_batch, worker_cap, pool_lock, impls_index.as_ref());
                for (sd, _) in plain_batch {
                    wave_fn_sigs.push((sd, world.def_ty[sd as usize], world.def_has_self.contains(sd)));
                }
            }
        }
        if !need_check.is_empty() {
            drop(mono_lease.take());
            need_check.sort_unstable();
            need_check.dedup();
            let (lc_cap, _lc_lease) = acquire_phase_cap(worker_cap, pool_lock, 2, false);
            let min_lc = if mono_check_pool.is_some() { 8 } else { 16 };
            let lc_workers = if need_check.len() < min_lc {
                1
            } else {
                crate::pool::workers_for_cap(need_check.len(), crate::pool::MIN_ITEMS_PER_WORKER_CHECK, lc_cap)
            };
            if lc_workers <= 1 {
                let mut scratch = crate::pool::take_check_scratch();
                for def in need_check {
                    let in_lazy_scope = lazy_mode && (def < local_defs_end || (whole_workspace_lazy && !world.is_ext_origin(def)));
                    let saved_ext_src = if !in_lazy_scope && world.def_params[def as usize] > 0 {
                        world.load_ext_bounds_meta(def);
                        if let Some(ks) = world.param_kinds(def) {
                            std::sync::Arc::make_mut(&mut world.def_param_kinds).entry(def).or_insert(ks);
                        }
                        world.ext.def_src.remove(&def)
                    } else {
                        None
                    };
                    let mut cx = Cx::new_with_scratch(&mut world, &items, def, scratch);
                    let res = if in_lazy_scope { cx.check_fn() } else { cx.check_fn_nonstrict() };
                    let (t, s) = cx.into_parts();
                    if let Some(src_entry) = saved_ext_src {
                        world.ext.def_src.insert(def, src_entry);
                    }
                    scratch = s;
                    match res {
                        Ok(()) => {
                            if in_lazy_scope {
                                checked += 1;
                            }
                            populate_lazy_async_meta(&mut world, &items, &t, in_lazy_scope);
                            ensure_typeck_extern_adts(&mut world, &t);
                            world.load_ext_bounds_meta(def);
                            lazy_checked.insert(def, Some(std::sync::Arc::new(t)));
                        }
                        Err(error) if in_lazy_scope => {
                            if strict {
                                panic_strict(
                                    &crate_name_for_diag,
                                    "check",
                                    &world.path(def),
                                    &format_error_span(&items, def, &error),
                                    &error,
                                );
                            }
                            refused.push((world.path(def), error));
                            lazy_checked.insert(def, None);
                        }
                        Err(_) => {
                            lazy_checked.insert(def, None);
                        }
                    }
                }
                crate::pool::put_check_scratch(scratch);
            } else {
                let mut lc_order: Vec<(usize, usize)> = need_check
                    .iter()
                    .enumerate()
                    .map(|(i, &def)| (i, ast_body_weight(&world, &items, def)))
                    .collect();
                lc_order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
                let need_new_mp = match mono_check_pool.as_ref() {
                    None => true,
                    Some(p) => {
                        p.capacity < lc_workers
                            || !wave_fn_sigs.is_empty()
                            || world.const_values.len() != p.snap_consts_len
                            || world.opaque_concrete.len() != p.seen_opaques.len()
                    }
                };
                if need_new_mp {
                    if let Some(old) = mono_check_pool.take() {
                        old.retire();
                    }
                    let pool_size = lc_cap.max(lc_workers).min(crate::pool::max_workers());
                    mono_check_pool = Some(LazyCheckPool::new(&mut world, pool_size, impls_index.as_ref()));
                }
                let mp = mono_check_pool.as_mut().expect("mono check pool");
                let base_cl = mp.snap_closures;
                let main_const_values = std::sync::Arc::clone(&world.const_values);
                let lc_next = AtomicUsize::new(0);
                let active_lc = lc_workers.min(mp.capacity);
                let mut lc_slots: Vec<(CheckWorkerOut, u32, usize)> = (0..active_lc).map(|_| (CheckWorkerOut::default(), 0, 0)).collect();
                let mut run_slots: Vec<(CheckWorkerState, CheckWorkerOut, u32, usize)> = mp.workers[..active_lc]
                    .iter_mut()
                    .map(|w| (w.take().expect("pre-initialized mono check state"), CheckWorkerOut::default(), 0, 0))
                    .collect();
                crate::pool::run_workers_mut(&mut run_slots, |_, (st, out, cl_before, cl_after)| {
                    *cl_before = st.world.closures.len() as u32;
                    let mut scratch = crate::pool::take_check_scratch();
                    loop {
                        let pos = lc_next.fetch_add(1, Ordering::Relaxed);
                        if pos >= lc_order.len() {
                            break;
                        }
                        let job_idx = lc_order[pos].0;
                        let def = need_check[job_idx];
                        let c0 = st.world.closures.len() as u32;
                        let saved_ext_src = if st.world.def_params[def as usize] > 0 {
                            st.world.load_ext_bounds_meta(def);
                            if let Some(ks) = st.world.param_kinds(def) {
                                std::sync::Arc::make_mut(&mut st.world.def_param_kinds).entry(def).or_insert(ks);
                            }
                            st.world.ext.def_src.remove(&def)
                        } else {
                            None
                        };
                        let mut cx = Cx::new_with_scratch(&mut st.world, &items, def, scratch);
                        let res = cx.check_fn_nonstrict();
                        let (t, s) = cx.into_parts();
                        if let Some(src_entry) = saved_ext_src {
                            st.world.ext.def_src.insert(def, src_entry);
                        }
                        scratch = s;
                        let c1 = st.world.closures.len() as u32;
                        out.jobs.push((job_idx, def, c0, c1, res.map(|()| t)));
                    }
                    crate::pool::put_check_scratch(scratch);
                    *cl_after = st.world.closures.len();
                    let slice = st.world.extract_delta_slice(st.prev_tys, st.prev_defs, st.prev_dyns, st.prev_syms);
                    st.prev_tys = st.world.tys.len() as u32;
                    st.prev_defs = st.world.def_kind.len() as u32;
                    st.prev_dyns = st.world.ext.dyn_hashes.len() as u32;
                    st.prev_syms = st.world.syms.len() as u32;
                    out.delta = Some(slice);
                    out.extern_closure_syms = collect_worker_extern_closure_syms(&st.world, *cl_before);
                    out.closures = st.world.closures[*cl_before as usize..].to_vec();
                    if st.world.ext.adt_loaded.len() > st.prev_adt_loaded_len {
                        st.prev_adt_loaded_len = st.world.ext.adt_loaded.len();
                        let mut adts: Vec<u32> = Vec::new();
                        for (&d, &ok) in &st.world.ext.adt_loaded {
                            if ok && st.reported_adts.insert(d) {
                                adts.push(d);
                            }
                        }
                        adts.sort_unstable();
                        out.loaded_adts = adts;
                    }
                    if !std::sync::Arc::ptr_eq(&st.world.const_values, &main_const_values) {
                        let mut consts: Vec<(u32, crate::world::ConstVal)> = st
                            .world
                            .const_values
                            .iter()
                            .filter(|(d, _)| !main_const_values.contains_key(d))
                            .map(|(&d, v)| (d, v.clone()))
                            .collect();
                        consts.sort_by_key(|(d, _)| *d);
                        out.const_values = consts;
                    }
                });
                drop(_lc_lease);
                for (wi, (st, out, cl_before, cl_after)) in run_slots.into_iter().enumerate() {
                    mp.workers[wi] = Some(st);
                    lc_slots[wi] = (out, cl_before, cl_after);
                }
                for (wi, (out, _, cl_after)) in lc_slots.iter_mut().enumerate() {
                    if let Some(slice) = out.delta.take() {
                        mp.deltas[wi].append(slice);
                    }
                    let dlen = mp.deltas[wi].kind.len();
                    if mp.memos[wi].len() < dlen {
                        mp.memos[wi].resize(dlen, Ty::NONE);
                    }
                    let clen = cl_after.saturating_sub(base_cl as usize);
                    if mp.cmaps[wi].len() < clen {
                        mp.cmaps[wi].resize(clen, NONE);
                    }
                }
                let mut lc_consts: Vec<(u32, crate::world::ConstVal)> = Vec::new();
                for (wi, (out, _, _)) in lc_slots.iter().enumerate() {
                    let delta = &mp.deltas[wi];
                    for (d, val) in &out.const_values {
                        let md = world.translate_def_from_delta(delta, *d);
                        if !world.const_values.contains_key(&md) {
                            let mut v = val.clone();
                            translate_const_val_from_delta(&mut world, delta, &mut v);
                            lc_consts.push((md, v));
                        }
                    }
                }
                lc_consts.sort_by_key(|(d, _)| *d);
                if !lc_consts.is_empty() {
                    let cv = std::sync::Arc::make_mut(&mut world.const_values);
                    for (md, v) in lc_consts {
                        cv.entry(md).or_insert(v);
                    }
                }
                let mut lc_loc: Vec<Option<(usize, usize)>> = vec![None; need_check.len()];
                for (wi, (out, _, _)) in lc_slots.iter().enumerate() {
                    for (ji, &(job_idx, _, _, _, _)) in out.jobs.iter().enumerate() {
                        lc_loc[job_idx] = Some((wi, ji));
                    }
                }
                let mut adt_hashes: Vec<u128> = Vec::new();
                for (wi, (out, _, _)) in lc_slots.iter().enumerate() {
                    let delta = &mp.deltas[wi];
                    for &adt in &out.loaded_adts {
                        let m_adt = world.translate_def_from_delta(delta, adt);
                        if let Some(&h) = world.def_hash.get(&m_adt) {
                            adt_hashes.push(h);
                        } else if let Some(&(rec_id, row)) = world.ext.def_src.get(&m_adt) {
                            adt_hashes.push(world.ext.recs[rec_id as usize].def_hash(row));
                        } else {
                            world.load_adt(m_adt);
                        }
                    }
                }
                adt_hashes.sort_unstable();
                adt_hashes.dedup();
                for h in adt_hashes {
                    if let Some(m_adt) = world.def_for_hash(h) {
                        world.load_adt(m_adt);
                    }
                }
                for (wi, (out, cl_before, _)) in lc_slots.iter().enumerate() {
                    merge_worker_extern_closures(
                        &mut world,
                        &mp.deltas[wi],
                        base_cl,
                        *cl_before,
                        &out.closures,
                        &out.extern_closure_syms,
                        &mut mp.cmaps[wi],
                        &mut mp.memos[wi],
                    );
                }
                for loc in lc_loc {
                    let Some((wi, ji)) = loc else {
                        continue;
                    };
                    let (out, cl_before, _) = &mut lc_slots[wi];
                    let (_, def, c0, c1, outcome) = std::mem::replace(&mut out.jobs[ji], (0, 0, 0, 0, Err(Error::Missing(String::new()))));
                    let delta = &mp.deltas[wi];
                    let memo = &mut mp.memos[wi];
                    let cmap = &mut mp.cmaps[wi];
                    match outcome {
                        Ok(mut tc) => {
                            merge_worker_closure_range(&mut world, delta, base_cl, *cl_before, c0, c1, &out.closures, cmap, memo);
                            translate_typeck_from_delta(&mut world, delta, base_cl, cmap, &mut tc, memo);
                            let in_lazy_scope = lazy_mode && (def < local_defs_end || (whole_workspace_lazy && !world.is_ext_origin(def)));
                            if in_lazy_scope {
                                checked += 1;
                            }
                            populate_lazy_async_meta(&mut world, &items, &tc, in_lazy_scope);
                            ensure_typeck_extern_adts(&mut world, &tc);
                            world.load_ext_bounds_meta(def);
                            if let Some(ks) = world.param_kinds(def) {
                                std::sync::Arc::make_mut(&mut world.def_param_kinds).entry(def).or_insert(ks);
                            }
                            lazy_checked.insert(def, Some(std::sync::Arc::new(tc)));
                        }
                        Err(_) => {
                            let in_lazy_scope = lazy_mode && (def < local_defs_end || (whole_workspace_lazy && !world.is_ext_origin(def)));
                            let saved_ext_src = if !in_lazy_scope && world.def_params[def as usize] > 0 {
                                world.load_ext_bounds_meta(def);
                                if let Some(ks) = world.param_kinds(def) {
                                    std::sync::Arc::make_mut(&mut world.def_param_kinds).entry(def).or_insert(ks);
                                }
                                world.ext.def_src.remove(&def)
                            } else {
                                None
                            };
                            let scratch = crate::pool::take_check_scratch();
                            let mut cx = Cx::new_with_scratch(&mut world, &items, def, scratch);
                            let retry = if in_lazy_scope { cx.check_fn() } else { cx.check_fn_nonstrict() };
                            let (t, s) = cx.into_parts();
                            if let Some(src_entry) = saved_ext_src {
                                world.ext.def_src.insert(def, src_entry);
                            }
                            crate::pool::put_check_scratch(s);
                            match retry {
                                Ok(()) => {
                                    if in_lazy_scope {
                                        checked += 1;
                                    }
                                    populate_lazy_async_meta(&mut world, &items, &t, in_lazy_scope);
                                    ensure_typeck_extern_adts(&mut world, &t);
                                    world.load_ext_bounds_meta(def);
                                    lazy_checked.insert(def, Some(std::sync::Arc::new(t)));
                                }
                                Err(error) if in_lazy_scope => {
                                    if strict {
                                        panic_strict(
                                            &crate_name_for_diag,
                                            "check",
                                            &world.path(def),
                                            &format_error_span(&items, def, &error),
                                            &error,
                                        );
                                    }
                                    refused.push((world.path(def), error));
                                    lazy_checked.insert(def, None);
                                }
                                Err(_) => {
                                    lazy_checked.insert(def, None);
                                }
                            }
                        }
                    }
                }
            }
        }

        let mut specs: Vec<MonoWaveSpec> = Vec::with_capacity(active_items.len());
        for (def, subst, abi, sym, is_lazy) in active_items {
            let override_tc = if is_lazy {
                match lazy_checked.get(&def).and_then(|o| o.as_ref()) {
                    Some(tc) => Some(std::sync::Arc::clone(tc)),
                    None => continue,
                }
            } else {
                None
            };
            let slot_idx = specs.len();
            specs.push(MonoWaveSpec {
                slot_idx,
                def,
                subst,
                symbol: sym,
                sig: abi.sig.clone(),
                args: abi.args.clone(),
                ret: abi.ret,
                can_unwind: abi.can_unwind,
                arg_casts: abi.arg_casts.clone(),
                ret_cast: abi.ret_cast.clone(),
                override_tc,
            });
        }

        if specs.is_empty() {
            continue;
        }
        specs.sort_by(|a, b| {
            ast_body_weight(&world, &items, b.def)
                .cmp(&ast_body_weight(&world, &items, a.def))
                .then_with(|| a.slot_idx.cmp(&b.slot_idx))
        });
        let total_specs = specs.len();
        let cursor = latest_main_delta.get_or_insert_with(|| {
            let initial = world.extract_delta_with_syms(snap_base.0, snap_base.1, snap_base.2, snap_base.3);
            let synced: FastSet<u32> = world.ext.adt_loaded.iter().filter_map(|(&d, &ok)| ok.then_some(d)).collect();
            (
                initial,
                world.tys.len() as u32,
                world.def_kind.len() as u32,
                world.ext.dyn_hashes.len() as u32,
                world.syms.len() as u32,
                synced,
            )
        });
        let cur_tys = world.tys.len() as u32;
        let cur_defs = world.def_kind.len() as u32;
        let cur_dyns = world.ext.dyn_hashes.len() as u32;
        let cur_syms = world.syms.len() as u32;
        if cur_tys > cursor.1 || cur_defs > cursor.2 || cur_dyns > cursor.3 || cur_syms > cursor.4 {
            let slice = world.extract_delta_slice(cursor.1, cursor.2, cursor.3, cursor.4);
            cursor.0.append(slice);
            cursor.1 = cur_tys;
            cursor.2 = cur_defs;
            cursor.3 = cur_dyns;
            cursor.4 = cur_syms;
        }
        if world.ext.adt_loaded.len() > cursor.5.len() {
            let mut new_adts: Vec<u128> = Vec::new();
            for (&d, &ok) in &world.ext.adt_loaded {
                if ok && cursor.5.insert(d) {
                    if let Some(&h) = world.def_hash.get(&d) {
                        new_adts.push(h);
                    } else if let Some(&(rec_id, row)) = world.ext.def_src.get(&d) {
                        new_adts.push(world.ext.recs[rec_id as usize].def_hash(row));
                    }
                }
            }
            if !new_adts.is_empty() {
                new_adts.sort_unstable();
                new_adts.dedup();
                cursor.0.loaded_adts.extend_from_slice(&new_adts);
            }
        }
        let wave_closures = std::mem::take(pending_closures);
        let new_world_closures = if *synced_world_closures < world.closures.len() {
            let out = world.closures[*synced_world_closures..].to_vec();
            *synced_world_closures = world.closures.len();
            out
        } else {
            Vec::new()
        };
        wave_updates.push((wave_closures, new_world_closures, wave_fn_sigs));
        let main_delta_ref = &cursor.0;

        let (wave_cap, _wave_lease) = if let Some(lease) = mono_lease.take() {
            (mono_cap, Some(lease))
        } else {
            acquire_phase_cap(worker_cap, pool_lock, mono_min, false)
        };
        let raw_wave_workers = crate::pool::workers_for_cap(total_specs, crate::pool::MIN_ITEMS_PER_WORKER_MONO, wave_cap);
        let wave_workers = raw_wave_workers.min((*max_touched_workers).max(1)).min(sessions.len()).max(1);
        let next = AtomicUsize::new(0);
        let mut wave_slots: Vec<(LowerWorkerSession, Option<WorkerWaveDelta>)> = sessions[..wave_workers]
            .iter_mut()
            .map(|s| (s.take().expect("lower worker session"), None))
            .collect();
        crate::pool::run_workers_mut(&mut wave_slots, |_, (sess, out)| {
            let mut scratch = crate::pool::take_lower_scratch();
            sync_lower_worker_session(
                sess,
                wave_updates,
                main_delta_ref,
                &world.async_block_meta,
                &world.async_meta,
                &world.async_fns,
                &world.async_opaque,
            );
            let mut ty_memo = std::mem::take(&mut sess.ty_memo);
            let mut results = Vec::new();
            let latest_delta = main_delta_ref;
            loop {
                let pos = next.fetch_add(1, Ordering::Relaxed);
                if pos >= specs.len() {
                    break;
                }
                let spec = &specs[pos];
                let translated_arc: Option<std::sync::Arc<Typeck>> = if let Some(ref otc) = spec.override_tc {
                    if let Some(existing) = sess.translated_tcs.get(&spec.def) {
                        Some(std::sync::Arc::clone(existing))
                    } else {
                        let mut cloned = (**otc).clone();
                        translate_typeck_from_delta(&mut sess.w_world, latest_delta, u32::MAX, &[], &mut cloned, &mut ty_memo);
                        let arc = std::sync::Arc::new(cloned);
                        sess.translated_tcs.insert(spec.def, std::sync::Arc::clone(&arc));
                        Some(arc)
                    }
                } else {
                    None
                };
                let t_ref: &Typeck = if let Some(ref arc) = translated_arc {
                    arc.as_ref()
                } else if let Some(bt) = checked_map.get(spec.def as usize).and_then(|o| o.as_ref()) {
                    bt
                } else {
                    continue;
                };
                let w_def = sess.w_world.translate_def_from_delta(latest_delta, spec.def);
                let mut w_subst = Vec::with_capacity(spec.subst.len());
                for &ty in &spec.subst {
                    w_subst.push(sess.w_world.translate_ty_from_delta(latest_delta, ty, &mut ty_memo));
                }
                let func = sess.w_ctx.get_or_declare_func(
                    &mut sess.w_module,
                    &spec.symbol,
                    spec.sig.clone(),
                    Linkage::Import,
                    Visibility::Default,
                );
                let abi = std::sync::Arc::new(FnAbi {
                    can_unwind: spec.can_unwind,
                    func,
                    args: spec.args.clone(),
                    ret: spec.ret,
                    sig: spec.sig.clone(),
                    arg_casts: spec.arg_casts.clone(),
                    ret_cast: spec.ret_cast.clone(),
                });
                let args_ty = sess.w_world.tys.tuple(&w_subst);
                sess.w_ctx.mono_fns.entry((w_def, args_ty)).or_insert_with(|| abi.clone());
                sess.w_world.load_ext_bounds_meta(w_def);
                let file = items.def_file[&spec.def];
                let src = items.files[file as usize].src();
                let l = Lower::instance_with_scratch(
                    &mut sess.w_world,
                    src,
                    t_ref,
                    &mut sess.w_module,
                    &mut sess.w_ctx,
                    abi.clone(),
                    w_subst,
                    &mut scratch,
                );
                let outcome = l.with_items(&items).lower_fn_with_scratch(&mut scratch);
                results.push(WorkerJobResult {
                    slot_idx: spec.slot_idx,
                    def: spec.def,
                    symbol: spec.symbol.clone(),
                    func,
                    outcome,
                });
            }
            sess.ty_memo = ty_memo;
            let delta = collect_worker_wave_delta(sess, results);
            crate::pool::put_lower_scratch(scratch);
            *out = Some(delta);
        });
        drop(_wave_lease);
        let mut deltas: Vec<WorkerWaveDelta> = Vec::with_capacity(wave_workers);
        for (wi, (sess, d)) in wave_slots.into_iter().enumerate() {
            sessions[wi] = Some(sess);
            deltas.push(d.expect("mono delta"));
        }
        let mut retry_failed: Vec<(usize, FuncId, Error)> = Vec::new();
        merge_wave_deltas(
            deltas,
            total_specs,
            *snap_base,
            worker_maps,
            &mut world,
            &items,
            &mut module,
            &mut ctx,
            &mut merge_state,
            &mut merged_closures,
            pending_closures,
            &mut to_verify,
            &mut refused,
            1,
            local_defs_end,
            strict,
            &crate_name_for_diag,
            "mono",
            Some(&mut retry_failed),
        );
        if !retry_failed.is_empty() {
            let mut retry_scratch = crate::pool::take_lower_scratch();
            for (slot_idx, main_func, worker_err) in retry_failed {
                let Some(spec) = specs.iter().find(|s| s.slot_idx == slot_idx) else {
                    continue;
                };
                let def = spec.def;
                let t_ref_opt: Option<&Typeck> = if let Some(ref otc) = spec.override_tc {
                    Some(otc.as_ref())
                } else {
                    checked_map.get(def as usize).and_then(|o| o.as_ref())
                };
                let Some(t_ref) = t_ref_opt else {
                    if strict {
                        panic_strict(
                            &crate_name_for_diag,
                            "mono",
                            &world.path(def),
                            &format_error_span(&items, def, &worker_err),
                            &worker_err,
                        );
                    }
                    refused.push((world.path(def), worker_err));
                    continue;
                };
                let abi = std::sync::Arc::new(FnAbi {
                    can_unwind: spec.can_unwind,
                    func: main_func,
                    args: spec.args.clone(),
                    ret: spec.ret,
                    sig: spec.sig.clone(),
                    arg_casts: spec.arg_casts.clone(),
                    ret_cast: spec.ret_cast.clone(),
                });
                let file = items.def_file[&def];
                let src = items.files[file as usize].src();
                let l = Lower::instance_with_scratch(
                    &mut world,
                    src,
                    t_ref,
                    &mut module,
                    &mut ctx,
                    abi,
                    spec.subst.clone(),
                    &mut retry_scratch,
                );
                match l.with_items(&items).lower_fn_with_scratch(&mut retry_scratch) {
                    Ok(body) => {
                        module.funcs[main_func].linkage = if def < local_defs_end && !world.is_ext_origin(def) {
                            Linkage::Export
                        } else {
                            Linkage::Local
                        };
                        module.funcs[main_func].body = Some(body);
                        to_verify.push((main_func, def, 1));
                    }
                    Err(error) => {
                        module.funcs[main_func].linkage = Linkage::Import;
                        if strict {
                            panic_strict(
                                &crate_name_for_diag,
                                "mono",
                                &world.path(def),
                                &format_error_span(&items, def, &error),
                                &error,
                            );
                        }
                        refused.push((world.path(def), error));
                    }
                }
            }
            crate::pool::put_lower_scratch(retry_scratch);
        }
    }
    if let Some(mp) = mono_check_pool.take() {
        mp.retire();
    }
    if let Some(ps) = par_state.take() {
        let (decl_tpl, _, mut sessions, worker_maps, pending_cl, lc_empty, _, wave_up, main_cur, _) = ps;
        if sessions.len() >= 2 {
            let chunk_size = if checked_map.len() >= 512 {
                checked_map.len().div_ceil(sessions.len())
            } else {
                0
            };
            let mut cm_chunks: Vec<Vec<Option<Typeck>>> = if chunk_size > 0 {
                let mut chunks = Vec::with_capacity(sessions.len());
                while !checked_map.is_empty() {
                    let take = checked_map.len().saturating_sub(chunk_size);
                    chunks.push(checked_map.split_off(take));
                }
                while chunks.len() < sessions.len() {
                    chunks.push(Vec::new());
                }
                chunks
            } else {
                (0..sessions.len()).map(|_| Vec::new()).collect()
            };
            let mut wm_opt = Some(worker_maps);
            let mut mlc_opt = Some(std::mem::take(&mut mono_lazy_checked));
            let mut mc_opt = main_cur;
            type WorkerIdMapTable = FastMap<u64, WorkerIdMap>;
            type DropSlot = (
                Option<LowerWorkerSession>,
                Vec<Option<Typeck>>,
                Option<WorkerIdMapTable>,
                Option<LazyCheckedMap>,
                Option<MainDeltaCursor>,
            );
            let mut drop_slots: Vec<DropSlot> = sessions
                .drain(..)
                .zip(cm_chunks.drain(..))
                .enumerate()
                .map(|(i, (s, cm))| {
                    (
                        s,
                        cm,
                        if i == 0 { wm_opt.take() } else { None },
                        if i == 1 { mlc_opt.take() } else { None },
                        if i == 0 { mc_opt.take() } else { None },
                    )
                })
                .collect();
            crate::pool::run_workers_mut(&mut drop_slots, |_, (s, cm, wm, mlc, mc)| {
                drop(s.take());
                drop(std::mem::take(cm));
                drop(wm.take());
                drop(mlc.take());
                drop(mc.take());
            });
            drop(decl_tpl);
            drop(pending_cl);
            drop(lc_empty);
            drop(wave_up);
        } else {
            drop(sessions);
            drop(decl_tpl);
            drop(worker_maps);
            drop(pending_cl);
            drop(lc_empty);
            drop(wave_up);
            drop(main_cur);
        }
    }
    drop(mono_lazy_checked);
    drop(checked_map);
    timings.mono_ns = t6.elapsed().as_nanos() as u64;

    if fail_fast && (!refused.is_empty() || ctx.unresolved_extern_calls > 0) {
        return Ok((
            ColdProgram {
                world,
                items,
                module,
                precompiled: ctx.precompiled,
                bodies,
                checked,
                lowered,
                monomorphized,
                unresolved_extern_calls: ctx.unresolved_extern_calls,
                unresolved_extern_counts: ctx.unresolved_extern_counts,
                signature_errors,
                signature_error_indices,
                refused,
                verdict_hits,
                verdict_misses,
            },
            Vec::new(),
            timings,
        ));
    }

    let tv_end = std::time::Instant::now();
    let mut closure_ab: Vec<(u32, FuncId)> = ctx.closure_fns.iter().map(|((id, _), abi)| (*id, abi.func)).collect();
    closure_ab.sort_by_key(|(id, fid)| (*id, fid.index()));
    for (cid, fid) in closure_ab {
        let sym = &module.funcs[fid].name;
        if module.funcs[fid].body.is_some() && !merged_closures.contains_key(sym) {
            to_verify.push((fid, cid, 2));
        }
    }
    let precompiled = std::mem::take(&mut ctx.precompiled);
    let unresolved_extern_calls = ctx.unresolved_extern_calls;
    let unresolved_extern_counts = std::mem::take(&mut ctx.unresolved_extern_counts);
    let mut drop_ctx = Some(ctx);
    let mut drop_ms = Some(merge_state);
    let mut drop_mc = Some(merged_closures);
    if crate::pool::max_workers() >= 2 && to_verify.len() >= 256 {
        let mut drops: [Option<Box<dyn FnOnce() + Send>>; 3] = [
            Some(Box::new(move || drop(drop_ctx.take()))),
            Some(Box::new(move || drop(drop_ms.take()))),
            Some(Box::new(move || drop(drop_mc.take()))),
        ];
        crate::pool::run_workers_mut(&mut drops, |_, f| {
            if let Some(cb) = f.take() {
                cb();
            }
        });
    } else {
        drop(drop_ctx);
        drop(drop_ms);
        drop(drop_mc);
    }

    if !skip_front_verify {
        let verify_min = if to_verify.len() >= 500 { usize::MAX } else { 1 };
        let (verify_cap, _verify_lease) = acquire_phase_cap(worker_cap, pool_lock, verify_min, false);
        let verify_workers = crate::pool::workers_for_cap(to_verify.len(), crate::pool::MIN_ITEMS_PER_WORKER_VERIFY, verify_cap);
        let verify_errors: Vec<(usize, String)> = if verify_workers <= 1 {
            let mut scratch = crate::pool::take_verify_scratch();
            let mut errs = Vec::new();
            for (idx, &(func, _, _)) in to_verify.iter().enumerate() {
                let vr = if strict {
                    nanorust_ir::verify_function_scratch(&module, func, &mut scratch)
                } else {
                    nanorust_ir::verify_function_fast_scratch(&module, func, &mut scratch)
                };
                if let Err(error) = vr {
                    errs.push((idx, format!("ir verify: {error:?}")));
                }
            }
            crate::pool::put_verify_scratch(scratch);
            errs
        } else {
            let mut order: Vec<(usize, usize)> = to_verify
                .iter()
                .enumerate()
                .map(|(idx, &(func, _, _))| (idx, module.funcs[func].body.as_ref().map_or(0, |b| b.insts.len())))
                .collect();
            order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            let next = AtomicUsize::new(0);
            let mut err_slots: Vec<Option<String>> = (0..to_verify.len()).map(|_| None).collect();
            let mut parts: Vec<Vec<(usize, String)>> = (0..verify_workers).map(|_| Vec::new()).collect();
            crate::pool::run_workers_mut(&mut parts, |_, local_errs| {
                let mut scratch = crate::pool::take_verify_scratch();
                loop {
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    if pos >= order.len() {
                        break;
                    }
                    let idx = order[pos].0;
                    let func = to_verify[idx].0;
                    let vr = if strict {
                        nanorust_ir::verify_function_scratch(&module, func, &mut scratch)
                    } else {
                        nanorust_ir::verify_function_fast_scratch(&module, func, &mut scratch)
                    };
                    if let Err(error) = vr {
                        local_errs.push((idx, format!("ir verify: {error:?}")));
                    }
                }
                crate::pool::put_verify_scratch(scratch);
            });
            for part in parts {
                for (idx, msg) in part {
                    err_slots[idx] = Some(msg);
                }
            }
            err_slots
                .into_iter()
                .enumerate()
                .filter_map(|(idx, opt)| opt.map(|msg| (idx, msg)))
                .collect()
        };
        drop(_verify_lease);
        let mut failed_verify = vec![false; to_verify.len()];
        for (idx, msg) in verify_errors {
            failed_verify[idx] = true;
            let (func, id, kind) = to_verify[idx];
            module.funcs[func].body = None;
            module.funcs[func].linkage = Linkage::Import;
            let label = if kind == 2 {
                let parent = world.closures[id as usize].parent_def;
                format!("{}::__closure_{id}", world.path(parent))
            } else {
                world.path(id)
            };
            let err = Error::Missing(msg);
            if strict {
                let span_def = if kind == 2 { world.closures[id as usize].parent_def } else { id };
                panic_strict(
                    &crate_name_for_diag,
                    "verify",
                    &label,
                    &format_error_span(&items, span_def, &err),
                    &err,
                );
            }
            refused.push((label, err));
        }
        for (idx, &(_, _, kind)) in to_verify.iter().enumerate() {
            if !failed_verify[idx] {
                if kind == 0 {
                    lowered += 1;
                } else if kind == 1 {
                    monomorphized += 1;
                }
            }
        }
    } else {
        for &(_, _, kind) in &to_verify {
            if kind == 0 {
                lowered += 1;
            } else if kind == 1 {
                monomorphized += 1;
            }
        }
    }
    for f in &mut module.funcs {
        if f.body.is_some() && precompiled.contains_key(&f.name) {
            f.body = None;
        }
        if f.body.is_none() && f.linkage != Linkage::Import {
            f.linkage = Linkage::Import;
        }
    }
    export_opaque_futures(&mut world, &mut module, &crate_name_for_diag);
    if let Some(fmap) = canonicalize_module_with_map(&mut module)
        && skip_front_verify
    {
        for (func, _, _) in &mut to_verify {
            *func = fmap[func.index()];
        }
    }
    timings.verify_ns = tv_end.elapsed().as_nanos() as u64;

    Ok((
        ColdProgram {
            world,
            items,
            module,
            precompiled,
            bodies,
            checked,
            lowered,
            monomorphized,
            unresolved_extern_calls,
            unresolved_extern_counts,
            signature_errors,
            signature_error_indices,
            refused,
            verdict_hits,
            verdict_misses,
        },
        if skip_front_verify { to_verify } else { Vec::new() },
        timings,
    ))
}

fn select_signature_errors(items: &Items, world: &World, crate_name: &str, strict: bool, in_scope: impl Fn(u32) -> bool) -> Vec<usize> {
    let mut indices = Vec::new();
    for (index, (def, error)) in items.signature_errors.iter().enumerate() {
        if !in_scope(*def) {
            continue;
        }
        if strict {
            panic_strict(
                crate_name,
                "signatures",
                &world.path(*def),
                &format_error_span(items, *def, error),
                error,
            );
        }
        indices.push(index);
    }
    indices.sort_by_key(|&index| items.signature_errors[index].0);
    indices
}

fn format_error_span(items: &Items, def: u32, error: &Error) -> String {
    let Some(&file_idx) = items.def_file.get(&def) else {
        return "<unknown>".to_string();
    };
    let sf = &items.files[file_idx as usize];
    let node = match error {
        Error::Unsupported(_, n) | Error::Type(_, n) if *n != u32::MAX => Some(*n as usize),
        _ => None,
    };
    if let Some(n) = node
        && n < sf.file.ast.lo.len()
    {
        let lo_tok = sf.file.ast.lo[n] as usize;
        if lo_tok < sf.file.tokens.start.len() {
            let byte_off = sf.file.tokens.start[lo_tok] as usize;
            let prefix = &sf.source[..byte_off.min(sf.source.len())];
            let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
            let col = prefix.rfind('\n').map_or(prefix.len(), |p| prefix.len() - p - 1) + 1;
            return format!("{}:{line}:{col}", sf.path);
        }
    }
    sf.path.clone()
}

fn panic_strict(crate_name: &str, phase: &str, item: &str, span: &str, error: &Error) -> ! {
    panic!("nanorust-front strict_no_fallback violation in crate {crate_name} during {phase} on {item} ({span}): {error:?}");
}

struct DeclTemplateEntry {
    def: u32,
    symbol: String,
    abi: std::sync::Arc<FnAbi>,
}

struct ClosureSeed {
    closure_id: u32,
    key_ty: Ty,
    symbol: String,
    sig: Signature,
    args: Vec<Pass>,
    ret: Pass,
    can_unwind: bool,
    arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    ret_cast: Vec<(u64, nanorust_ir::Type)>,
}

struct MonoWaveSpec {
    slot_idx: usize,
    def: u32,
    subst: Vec<Ty>,
    symbol: String,
    sig: Signature,
    args: Vec<Pass>,
    ret: Pass,
    can_unwind: bool,
    arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    ret_cast: Vec<(u64, nanorust_ir::Type)>,
    override_tc: Option<std::sync::Arc<Typeck>>,
}

#[derive(Default)]
struct CheckWorkerOut {
    jobs: Vec<(usize, u32, u32, u32, R<Typeck>)>,
    delta: Option<WorkerWorldDelta>,
    closures: Vec<crate::world::ClosureInfo>,
    extern_closure_syms: FastMap<u32, String>,
    loaded_adts: Vec<u32>,
    const_values: Vec<(u32, crate::world::ConstVal)>,
}

fn collect_worker_extern_closure_syms(world: &World, cl_before: u32) -> FastMap<u32, String> {
    let mut out = FastMap::default();
    for (&id, sym) in world.extern_closure_symbols.iter() {
        if id >= cl_before {
            out.insert(id, sym.clone());
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn merge_worker_extern_closures(
    world: &mut World,
    delta: &WorkerWorldDelta,
    base_closures: u32,
    cl_before: u32,
    closures: &[crate::world::ClosureInfo],
    extern_syms: &FastMap<u32, String>,
    cmap: &mut [u32],
    memo: &mut [Ty],
) {
    if extern_syms.is_empty() {
        return;
    }
    let mut entries: Vec<(u32, &str)> = extern_syms.iter().map(|(&id, s)| (id, s.as_str())).collect();
    entries.sort_by(|a, b| a.1.cmp(b.1).then_with(|| a.0.cmp(&b.0)));
    let mut pending_push: Vec<(u32, u32, &str)> = Vec::new();
    let mut next_id = world.closures.len() as u32;
    for (wc, sym) in entries {
        if wc < cl_before || wc < base_closures {
            continue;
        }
        let rel = (wc - base_closures) as usize;
        if rel >= cmap.len() || cmap[rel] != NONE {
            continue;
        }
        if let Some(&existing) = world.ext.ext_closure_by_sym.get(sym) {
            cmap[rel] = existing;
        } else {
            let new_id = next_id;
            next_id += 1;
            cmap[rel] = new_id;
            world.ext.ext_closure_by_sym.insert(sym.into(), new_id);
            std::sync::Arc::make_mut(&mut world.extern_closure_symbols).insert(new_id, sym.to_string());
            pending_push.push((wc, new_id, sym));
        }
    }
    for (wc, new_id, _) in pending_push {
        let local_idx = (wc - cl_before) as usize;
        if local_idx >= closures.len() {
            continue;
        }
        let raw_info = &closures[local_idx];
        let mut translated_caps = Vec::with_capacity(raw_info.captures.len());
        for cap in &raw_info.captures {
            translated_caps.push(crate::world::ClosureCapture {
                local: cap.local,
                ty: world.translate_ty_from_delta_with_closures(delta, Some((base_closures, cmap)), cap.ty, memo),
                mode: cap.mode,
            });
        }
        let translated_params = raw_info
            .params
            .iter()
            .map(|&pt| world.translate_ty_from_delta_with_closures(delta, Some((base_closures, cmap)), pt, memo))
            .collect();
        let translated_ret = world.translate_ty_from_delta_with_closures(delta, Some((base_closures, cmap)), raw_info.ret, memo);
        debug_assert_eq!(world.closures.len() as u32, new_id);
        world.closures.push(crate::world::ClosureInfo {
            parent_def: NONE,
            node: NONE,
            kind: raw_info.kind,
            is_move: raw_info.is_move,
            captures: translated_caps,
            params: translated_params,
            ret: translated_ret,
            body: NONE,
            param_nodes: Vec::new(),
        });
    }
}

#[allow(clippy::too_many_arguments)]
fn merge_worker_closure_range(
    world: &mut World,
    delta: &WorkerWorldDelta,
    base_closures: u32,
    cl_before: u32,
    c0: u32,
    c1: u32,
    closures: &[crate::world::ClosureInfo],
    cmap: &mut [u32],
    memo: &mut [Ty],
) {
    if c1 <= c0 {
        return;
    }
    let mut to_push: Vec<(u32, u32)> = Vec::new();
    let mut next_id = world.closures.len() as u32;
    for wc in c0..c1 {
        let rel = (wc - base_closures) as usize;
        if cmap[rel] != NONE {
            continue;
        }
        let new_id = next_id;
        next_id += 1;
        cmap[rel] = new_id;
        to_push.push((wc, new_id));
    }
    for (wc, new_id) in to_push {
        let raw_info = &closures[(wc - cl_before) as usize];
        let mut translated_caps = Vec::with_capacity(raw_info.captures.len());
        for cap in &raw_info.captures {
            translated_caps.push(crate::world::ClosureCapture {
                local: cap.local,
                ty: world.translate_ty_from_delta_with_closures(delta, Some((base_closures, cmap)), cap.ty, memo),
                mode: cap.mode,
            });
        }
        let translated_params = raw_info
            .params
            .iter()
            .map(|&pt| world.translate_ty_from_delta_with_closures(delta, Some((base_closures, cmap)), pt, memo))
            .collect();
        let translated_ret = world.translate_ty_from_delta_with_closures(delta, Some((base_closures, cmap)), raw_info.ret, memo);
        let parent_def = raw_info.parent_def;
        debug_assert_eq!(world.closures.len() as u32, new_id);
        world.closures.push(crate::world::ClosureInfo {
            parent_def,
            node: raw_info.node,
            kind: raw_info.kind,
            is_move: raw_info.is_move,
            captures: translated_caps,
            params: translated_params,
            ret: translated_ret,
            body: raw_info.body,
            param_nodes: raw_info.param_nodes.clone(),
        });
        if parent_def != NONE {
            world.closures_by_parent.entry(parent_def).or_default().push(new_id);
        }
    }
}

static NEXT_WORKER_INSTANCE_ID: AtomicU64 = AtomicU64::new(1);

struct LowerWorkerSession {
    instance_id: u64,
    w_world: World,
    w_module: Module,
    w_ctx: Ctx,
    initial_func_map: Option<Vec<FuncId>>,
    prev_sigs: usize,
    prev_funcs: usize,
    prev_datas: usize,
    prev_mono: usize,
    prev_tys: u32,
    prev_defs: u32,
    prev_dyns: u32,
    prev_syms: u32,
    seen_closures: FastMap<String, ()>,
    prev_unresolved: usize,
    synced_waves: usize,
    synced_adts: FastSet<u128>,
    synced_adts_len: usize,
    translated_tcs: FastMap<u32, std::sync::Arc<Typeck>>,
    ty_memo: Vec<Ty>,
}

unsafe impl Send for LowerWorkerSession {}

type LowerWaveUpdate = (Vec<ClosureSeed>, Vec<crate::world::ClosureInfo>, Vec<(u32, Ty, bool)>);

#[allow(clippy::too_many_arguments)]
fn init_lower_worker_session(
    world_ref: &crate::world::WorkerWorldRef<'_>,
    impls_ref: Option<&ImplsBySelfIndex>,
    decl_template: &[DeclTemplateEntry],
    file_paths: &[String],
    file_line_starts: &std::sync::Arc<Vec<Vec<u32>>>,
    crate_name: &str,
    allow_extern_import: bool,
) -> LowerWorkerSession {
    let w_world = world_ref.clone_for_worker(impls_ref);
    let mut w_module = Module::new();
    let (mut w_ctx, initial_func_map) = seed_worker_ctx(&mut w_module, decl_template, file_paths, file_line_starts, crate_name);
    w_ctx.allow_extern_import = allow_extern_import;
    let prev_funcs = w_module.funcs.len();
    let prev_sigs = w_module.sigs.len();
    let prev_tys = w_world.tys.len() as u32;
    let prev_defs = w_world.def_kind.len() as u32;
    let prev_dyns = w_world.ext.dyn_hashes.len() as u32;
    let prev_syms = w_world.syms.len() as u32;
    LowerWorkerSession {
        instance_id: NEXT_WORKER_INSTANCE_ID.fetch_add(1, Ordering::Relaxed),
        w_world,
        w_module,
        w_ctx,
        initial_func_map: Some(initial_func_map),
        prev_sigs,
        prev_funcs,
        prev_datas: 0,
        prev_mono: 0,
        prev_tys,
        prev_defs,
        prev_dyns,
        prev_syms,
        seen_closures: FastMap::default(),
        prev_unresolved: 0,
        synced_waves: 0,
        synced_adts: FastSet::default(),
        synced_adts_len: 0,
        translated_tcs: FastMap::default(),
        ty_memo: Vec::new(),
    }
}

fn sync_lower_worker_session(
    sess: &mut LowerWorkerSession,
    wave_updates: &[LowerWaveUpdate],
    main_delta: &WorkerWorldDelta,
    async_blocks: &FastMap<u32, crate::world::AsyncBodyMeta>,
    async_meta: &FastMap<u32, crate::world::AsyncBodyMeta>,
    async_fns: &FastSet<u32>,
    async_opaque: &FastMap<u32, u32>,
) {
    let mut ty_memo = std::mem::take(&mut sess.ty_memo);
    if ty_memo.len() < main_delta.kind.len() {
        ty_memo.resize(main_delta.kind.len(), Ty::NONE);
    }
    if sess.synced_waves < wave_updates.len() {
        if sess.synced_adts_len < main_delta.loaded_adts.len() {
            for &h in &main_delta.loaded_adts[sess.synced_adts_len..] {
                if sess.synced_adts.insert(h)
                    && let Some(d) = sess.w_world.def_for_hash(h)
                {
                    sess.w_world.load_adt(d);
                }
            }
            sess.synced_adts_len = main_delta.loaded_adts.len();
        }
        for (new_closures, new_world_closures, new_fn_sigs) in &wave_updates[sess.synced_waves..] {
            for &(sdef, sty, has_self) in new_fn_sigs {
                let w_ty = sess.w_world.translate_ty_from_delta(main_delta, sty, &mut ty_memo);
                if (sdef as usize) < sess.w_world.def_ty.len() {
                    sess.w_world.def_ty[sdef as usize] = w_ty;
                    sess.w_world.def_has_self.set(sdef, has_self);
                }
            }
            for raw_info in new_world_closures {
                let new_id = sess.w_world.closures.len() as u32;
                let mut translated_caps = Vec::with_capacity(raw_info.captures.len());
                for cap in &raw_info.captures {
                    translated_caps.push(crate::world::ClosureCapture {
                        local: cap.local,
                        ty: sess.w_world.translate_ty_from_delta(main_delta, cap.ty, &mut ty_memo),
                        mode: cap.mode,
                    });
                }
                let translated_params = raw_info
                    .params
                    .iter()
                    .map(|&pt| sess.w_world.translate_ty_from_delta(main_delta, pt, &mut ty_memo))
                    .collect();
                let translated_ret = sess.w_world.translate_ty_from_delta(main_delta, raw_info.ret, &mut ty_memo);
                let parent_def = sess.w_world.translate_def_from_delta(main_delta, raw_info.parent_def);
                sess.w_world.closures.push(crate::world::ClosureInfo {
                    parent_def,
                    node: raw_info.node,
                    kind: raw_info.kind,
                    is_move: raw_info.is_move,
                    captures: translated_caps,
                    params: translated_params,
                    ret: translated_ret,
                    body: raw_info.body,
                    param_nodes: raw_info.param_nodes.clone(),
                });
                sess.w_world.closures_by_parent.entry(parent_def).or_default().push(new_id);
                if raw_info.kind == crate::world::ClosureKind::Async
                    && let Some(mut meta) = async_blocks.get(&new_id).cloned()
                {
                    meta.owner_def = parent_def;
                    meta.output_ty = translated_ret;
                    let mut translate = |ty: &mut Ty| *ty = sess.w_world.translate_ty_from_delta(main_delta, *ty, &mut ty_memo);
                    for ty in &mut meta.local_tys {
                        translate(ty);
                    }
                    for (_, ty) in &mut meta.extra_slots {
                        translate(ty);
                    }
                    for site in &mut meta.awaits {
                        translate(&mut site.fut_ty);
                        translate(&mut site.out_ty);
                        for (_, ty) in &mut site.borrowed {
                            translate(ty);
                        }
                    }
                    std::sync::Arc::make_mut(&mut sess.w_world.async_block_meta).insert(new_id, meta);
                }
            }
            for seed in new_closures {
                let w_key = sess.w_world.translate_ty_from_delta(main_delta, seed.key_ty, &mut ty_memo);
                let func = sess.w_ctx.get_or_declare_func(
                    &mut sess.w_module,
                    &seed.symbol,
                    seed.sig.clone(),
                    Linkage::Import,
                    Visibility::Default,
                );
                sess.seen_closures.insert(seed.symbol.clone(), ());
                sess.w_ctx.closure_fns.insert(
                    (seed.closure_id, w_key),
                    std::sync::Arc::new(FnAbi {
                        can_unwind: seed.can_unwind,
                        func,
                        args: seed.args.clone(),
                        ret: seed.ret,
                        sig: seed.sig.clone(),
                        arg_casts: seed.arg_casts.clone(),
                        ret_cast: seed.ret_cast.clone(),
                    }),
                );
            }
        }
        for &afn in async_fns {
            let w_afn = sess.w_world.translate_def_from_delta(main_delta, afn);
            if !sess.w_world.async_fns.contains(&w_afn) {
                std::sync::Arc::make_mut(&mut sess.w_world.async_fns).insert(w_afn);
            }
            if let Some(&opq) = async_opaque.get(&afn) {
                let w_opq = sess.w_world.translate_def_from_delta(main_delta, opq);
                if !sess.w_world.async_opaque.contains_key(&w_afn) {
                    std::sync::Arc::make_mut(&mut sess.w_world.async_opaque).insert(w_afn, w_opq);
                }
                if !sess.w_world.opaque_owner.contains_key(&w_opq) {
                    std::sync::Arc::make_mut(&mut sess.w_world.opaque_owner).insert(w_opq, w_afn);
                }
            }
        }
        for (&opq, raw_meta) in async_meta {
            let w_opq = sess.w_world.translate_def_from_delta(main_delta, opq);
            let needs_update = match sess.w_world.async_meta.get(&w_opq) {
                None => true,
                Some(existing) => existing.body_node == 0 && raw_meta.body_node != 0,
            };
            if needs_update {
                let mut meta = raw_meta.clone();
                meta.owner_def = sess.w_world.translate_def_from_delta(main_delta, meta.owner_def);
                meta.output_ty = sess.w_world.translate_ty_from_delta(main_delta, meta.output_ty, &mut ty_memo);
                let mut translate = |ty: &mut Ty| *ty = sess.w_world.translate_ty_from_delta(main_delta, *ty, &mut ty_memo);
                for ty in &mut meta.local_tys {
                    translate(ty);
                }
                for (_, ty) in &mut meta.extra_slots {
                    translate(ty);
                }
                for site in &mut meta.awaits {
                    translate(&mut site.fut_ty);
                    translate(&mut site.out_ty);
                    for (_, ty) in &mut site.borrowed {
                        translate(ty);
                    }
                }
                std::sync::Arc::make_mut(&mut sess.w_world.async_meta).insert(w_opq, meta);
            }
        }
        sess.synced_waves = wave_updates.len();
    }
    sess.ty_memo = ty_memo;
}

fn export_opaque_futures(world: &mut World, module: &mut Module, crate_name: &str) {
    let mut providers = FastMap::default();
    for (&opaque, &concrete) in world.opaque_concrete.iter() {
        if world.tys.kind(concrete) != K::Closure || world.def_params[opaque as usize] != 0 {
            continue;
        }
        let id = world.tys.a(concrete);
        let info = &world.closures[id as usize];
        let owner = info.parent_def;
        if info.kind != crate::world::ClosureKind::Async || owner == NONE || world.opaque_owner.get(&opaque) != Some(&owner) {
            continue;
        }
        let ord = world.closure_local_ord(id);
        let name = format!("{}::__async_block_{ord}_poll", cold_fn_symbol(crate_name, world, owner, &[]));
        providers.insert(format!("{name}_drop"), (opaque, true));
        providers.insert(name, (opaque, false));
    }
    let mut async_defs: Vec<(u32, u32)> = world.async_opaque.iter().map(|(&d, &o)| (d, o)).collect();
    async_defs.sort_unstable();
    for (fn_def, opaque) in async_defs {
        if world.def_params[fn_def as usize] != 0
            || world.opaque_concrete.contains_key(&opaque)
            || world.opaque_owner.get(&opaque) != Some(&fn_def)
        {
            continue;
        }
        let name = format!("{}::__async_poll", cold_fn_symbol(crate_name, world, fn_def, &[]));
        providers.insert(format!("{name}_drop"), (opaque, true));
        providers.insert(name, (opaque, false));
    }
    if providers.is_empty() {
        return;
    }
    for f in &mut module.funcs {
        let Some(&(opaque, is_drop)) = providers.get(&f.name) else {
            continue;
        };
        if f.body.is_none() {
            continue;
        }
        let (def, args, arity) = if is_drop {
            let Some(drop_def) = world.lang_def("drop_glue").or_else(|| world.lang_def("drop_in_place")) else {
                continue;
            };
            let ty = world.tys.adt(opaque, &[]);
            (drop_def, world.tys.tuple(&[ty]), 1)
        } else {
            (opaque, Tys::UNIT, 2)
        };
        let ret = match (f.sig.params.as_slice(), f.sig.returns.len()) {
            ([_], 0) if is_drop => Pass::Ignore,
            ([out, _, _], 0) if out.kind == nanorust_ir::ParamKind::Sret => Pass::Indirect,
            ([_, _], 0) => Pass::Ignore,
            ([_, _], 1) => Pass::Direct,
            ([_, _], 2) => Pass::Pair,
            _ => continue,
        };
        f.linkage = Linkage::Export;
        world.add_mono(
            def,
            args,
            crate::world::Mono {
                symbol: f.name.clone(),
                sig: f.sig.clone(),
                args: vec![Pass::Direct; arity],
                ret,
                local: true,
                arg_casts: Vec::new(),
                ret_cast: Vec::new(),
                can_unwind: true,
            },
        );
    }
}

fn has_opaque_return(world: &World, def: u32) -> bool {
    let sig = world.def_ty[def as usize];
    if sig.is_none() {
        return false;
    }
    let output = if world.async_fns.contains(&def) {
        world.async_output.get(&def)
    } else {
        world.tys.args_of(sig).last()
    };
    output.is_some_and(|&ret| world.tys.has_alias_or_opaque(ret) && ty_contains_owned_opaque(world, ret, def))
}

fn ty_contains_owned_opaque(world: &World, ty: Ty, owner: u32) -> bool {
    let kind = world.tys.kind(ty);
    if kind.is_ref() || kind.is_ptr() || matches!(kind, K::Array | K::ArrayConst | K::Slice) {
        return ty_contains_owned_opaque(world, world.tys.inner(ty), owner);
    }
    if kind == K::Adt {
        let d = world.tys.a(ty);
        if world.kind(d) == DefKind::Opaque && (world.opaque_owner.get(&d).copied() == Some(owner) || world.def_parent[d as usize] == owner)
        {
            return true;
        }
    }
    world.tys.args_of(ty).iter().any(|&a| ty_contains_owned_opaque(world, a, owner))
}

pub(crate) fn subtree_has_await(src: &Src<'_>, node: u32) -> bool {
    use nanorust_syntax::N;
    match src.kind(node) {
        N::ExprAwait => true,
        N::ExprClosure | N::ExprAsync | N::ItemFn | N::ItemStruct | N::ItemEnum | N::ItemImpl | N::ItemTrait => false,
        _ => src.children(node).into_iter().any(|c| subtree_has_await(src, c)),
    }
}

pub(crate) fn pinned_let_temp(world: &World, src: &Src<'_>, t: &Typeck, stmt: u32) -> Option<u32> {
    use nanorust_syntax::N;
    let ty = t.ty(stmt);
    if ty.is_none() || world.tys.kind(ty) != K::Adt || !world.path_eq(world.tys.a(ty), "core::pin::Pin") {
        return None;
    }
    let mut init = src.last_child(stmt)?;
    while matches!(src.kind(init), N::ExprParen | N::ExprBlock | N::Block | N::StmtExpr) {
        init = src.last_child(init)?;
    }
    if src.kind(init) != N::ExprCall
        || t.ty(init).is_none()
        || world.tys.kind(t.ty(init)) != K::Adt
        || world.tys.a(t.ty(init)) != world.tys.a(ty)
    {
        return None;
    }
    let Res::Def(def) = t.res(init) else {
        return None;
    };
    let arg = src.last_child(init)?;
    if world.name(def) != "new_unchecked"
        || !world.path_small(def).starts_with("core::pin::")
        || src.kind(arg) != N::ExprRef
        || t.ty(arg).is_none()
        || world.tys.kind(t.ty(arg)) != K::RefMut
    {
        return None;
    }
    let temp = src.first_child(arg)?;
    (src.kind(temp) == N::ExprBlock && t.adj(temp).coerce == Coerce::None && !t.ty(temp).is_none()).then_some(temp)
}

fn collect_await_borrows(src: &Src<'_>, t: &Typeck, node: u32, borrowed: &mut Vec<(u32, Ty)>) {
    use nanorust_syntax::N;
    let kind = src.kind(node);
    if matches!(
        kind,
        N::ExprClosure | N::ExprAsync | N::ItemFn | N::ItemStruct | N::ItemEnum | N::ItemImpl | N::ItemTrait
    ) {
        return;
    }
    let referent = if kind == N::ExprRef {
        src.first_child(node)
    } else {
        (t.adj(node).autoref != 0).then_some(node)
    };
    if let Some(mut temp) = referent {
        while matches!(src.kind(temp), N::ExprParen | N::ExprField | N::ExprIndex) {
            let Some(base) = src.first_child(temp) else {
                break;
            };
            temp = base;
        }
        if matches!(
            src.kind(temp),
            N::ExprCall
                | N::ExprMethod
                | N::ExprStruct
                | N::ExprTuple
                | N::ExprArray
                | N::ExprMac
                | N::ExprBlock
                | N::ExprAwait
                | N::ExprMatch
                | N::ExprIf
        ) && t.adj(temp).coerce == Coerce::None
            && !t.ty(temp).is_none()
            && !borrowed.iter().any(|&(n, _)| n == temp)
        {
            borrowed.push((temp, t.ty(temp)));
        }
    }
    if kind != N::ExprAwait {
        for child in src.children(node) {
            collect_await_borrows(src, t, child, borrowed);
        }
    }
}

fn collect_async_body_nodes(
    world: &mut World,
    src: &Src<'_>,
    t: &Typeck,
    node: u32,
    awaits: &mut Vec<crate::world::AsyncAwaitMeta>,
    extra_slots: &mut Vec<(u32, Ty)>,
) {
    use nanorust_syntax::N;
    let kind = src.kind(node);
    if matches!(
        kind,
        N::ExprClosure | N::ExprAsync | N::ItemFn | N::ItemStruct | N::ItemEnum | N::ItemImpl | N::ItemTrait
    ) {
        return;
    }
    if kind == N::ExprAwait {
        if let Some(&inner) = src.children(node).first() {
            collect_async_body_nodes(world, src, t, inner, awaits, extra_slots);
            let args = t.args(node);
            let fut_ty = if args.is_none() { t.ty(inner) } else { world.tys.arg(args, 0) };
            let out_ty = t.ty(node);
            if !fut_ty.is_none() && !out_ty.is_none() {
                let mut borrowed = Vec::new();
                collect_await_borrows(src, t, inner, &mut borrowed);
                awaits.push(crate::world::AsyncAwaitMeta {
                    borrowed,
                    expr: node,
                    inner,
                    fut_ty,
                    out_ty,
                });
            }
        }
        return;
    }
    let children = src.children(node);
    if kind == N::StmtLet
        && let Some(temp) = pinned_let_temp(world, src, t, node)
    {
        extra_slots.push((node, t.ty(temp)));
    }
    if kind == N::Block {
        let mut later_await = false;
        for &stmt in children.iter().rev() {
            if later_await
                && src.kind(stmt) == N::StmtLet
                && !t.ty(stmt).is_none()
                && src.children(stmt).iter().any(|&part| src.kind(part) == N::LetElse)
            {
                extra_slots.push((stmt, t.ty(stmt)));
            }
            later_await |= subtree_has_await(src, stmt);
        }
    }
    if kind == N::ExprMatch
        && let Some((&scrutinee, arms)) = children.split_first()
        && !t.ty(scrutinee).is_none()
        && arms.iter().any(|&arm| subtree_has_await(src, arm))
    {
        extra_slots.push((scrutinee, t.ty(scrutinee)));
    }
    if matches!(kind, N::ExprIf | N::ExprWhile) {
        let mut parts = children.iter().copied().filter(|&c| src.kind(c) != N::Label);
        if let (Some(cond), Some(body)) = (parts.next(), parts.next())
            && subtree_has_await(src, body)
        {
            collect_cond_let_slots(src, t, cond, extra_slots);
        }
    }
    if kind == N::ExprFor {
        let rest: Vec<u32> = children.iter().copied().filter(|c| src.kind(*c) != N::Label).collect();
        if rest.len() >= 3 && subtree_has_await(src, rest[2]) {
            let iter_ty = t.ty(rest[1]);
            if !iter_ty.is_none()
                && !world.tys.has_param(iter_ty)
                && let Some((into_iter_ty, _)) = world.for_types(iter_ty)
            {
                extra_slots.push((node, into_iter_ty));
            } else if !iter_ty.is_none() {
                extra_slots.push((node, iter_ty));
            }
        }
    }
    if matches!(
        kind,
        N::ExprCall | N::ExprMethod | N::ExprBinary | N::ExprTuple | N::ExprArray | N::ExprStruct | N::ExprAssign
    ) && let Some(last) = children.iter().rposition(|&child| subtree_has_await(src, child))
    {
        for &child in &children[..last] {
            let value = if src.kind(child) == N::FieldInit {
                let Some(&value) = src.children(child).last() else { continue };
                value
            } else if src.kind(child).category() == nanorust_syntax::Category::Expr {
                child
            } else {
                continue;
            };
            if kind == N::ExprBinary && src.kind(value) == N::ExprField {
                let mut base = value;
                while matches!(src.kind(base), N::ExprField | N::ExprParen) {
                    let Some(inner) = src.first_child(base) else { break };
                    base = inner;
                }
                if matches!(src.kind(base), N::ExprAwait | N::ExprTry | N::ExprCall | N::ExprMethod)
                    && !t.ty(base).is_none()
                    && t.adj(base).coerce == Coerce::None
                {
                    extra_slots.push((base, t.ty(base)));
                }
            }
            let mut ty = t.ty(value);
            if !ty.is_none() {
                let adj = t.adj(value);
                if matches!(kind, N::ExprCall | N::ExprMethod) && adj.autoref > 0 {
                    for _ in 0..adj.derefs {
                        let Some((inner, _)) = world.deref_target(ty) else {
                            ty = Ty::NONE;
                            break;
                        };
                        ty = world.normalize_deep(inner);
                    }
                    if ty.is_none() {
                        continue;
                    }
                    ty = world.tys.reference(ty, adj.autoref == 2);
                }
                extra_slots.push((value, ty));
            }
        }
    }
    for ch in children {
        collect_async_body_nodes(world, src, t, ch, awaits, extra_slots);
    }
}

fn collect_cond_let_slots(src: &Src<'_>, t: &Typeck, node: u32, extra_slots: &mut Vec<(u32, Ty)>) {
    use nanorust_syntax::N;
    match src.kind(node) {
        N::ExprLet => {
            if let Some(&init) = src.children(node).get(1)
                && !t.ty(init).is_none()
            {
                extra_slots.push((node, t.ty(init)));
            }
        }
        N::ExprParen => {
            if let Some(&inner) = src.children(node).first() {
                collect_cond_let_slots(src, t, inner, extra_slots);
            }
        }
        N::ExprBinary => {
            for ch in src.children(node) {
                collect_cond_let_slots(src, t, ch, extra_slots);
            }
        }
        _ => {}
    }
}

fn collect_opaque_owners_in_ty(world: &World, ty: Ty, out: &mut Vec<u32>, seen_tys: &mut FastSet<Ty>, depth: u8) {
    if depth > 24 || ty.is_none() || !seen_tys.insert(ty) {
        return;
    }
    match world.tys.kind(ty) {
        K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
            collect_opaque_owners_in_ty(world, world.tys.inner(ty), out, seen_tys, depth + 1);
        }
        K::ArrayConst => {
            collect_opaque_owners_in_ty(world, world.tys.inner(ty), out, seen_tys, depth + 1);
            collect_opaque_owners_in_ty(world, Ty(world.tys.b(ty)), out, seen_tys, depth + 1);
        }
        K::Adt => {
            let def = world.tys.a(ty);
            if world.kind(def) == DefKind::Opaque
                && !world.async_meta.contains_key(&def)
                && !world.opaque_concrete.contains_key(&def)
                && let Some(&owner) = world.opaque_owner.get(&def)
            {
                out.push(owner);
            }
            for &arg in world.tys.args_of(ty) {
                collect_opaque_owners_in_ty(world, arg, out, seen_tys, depth + 1);
            }
        }
        K::Tuple | K::FnPtr | K::FnDef | K::Alias | K::Closure => {
            for &arg in world.tys.args_of(ty) {
                collect_opaque_owners_in_ty(world, arg, out, seen_tys, depth + 1);
            }
        }
        K::Dyn => {
            if let Some(preds) = world.dyn_preds_of(world.tys.a(ty)) {
                let preds = preds.to_vec();
                for (_, _, pargs, term) in preds {
                    for arg in pargs {
                        collect_opaque_owners_in_ty(world, arg, out, seen_tys, depth + 1);
                    }
                    if let Some(tty) = term {
                        collect_opaque_owners_in_ty(world, tty, out, seen_tys, depth + 1);
                    }
                }
            }
        }
        _ => {}
    }
}

fn owner_needs_async_or_opaque_meta(
    world: &mut World,
    items: &Items,
    checked_map: &[Option<Typeck>],
    opaque_by_owner: &FastMap<u32, Vec<u32>>,
    owner: u32,
) -> bool {
    if checked_map.get(owner as usize).and_then(|o| o.as_ref()).is_some()
        || !items.def_file.contains_key(&owner)
        || world.def_ty[owner as usize].is_none()
        || world.def_ty[owner as usize] == Tys::ERROR
    {
        return false;
    }
    if let Some(&opq) = world.async_opaque.get(&owner) {
        if world.ext.def_src.contains_key(&opq) {
            let _ = world.load_adt(opq);
            if world.ext_mono(opq, Tys::UNIT).is_some() {
                return false;
            }
        }
        if !world.async_meta.contains_key(&opq) {
            return true;
        }
    }
    if let Some(opqs) = opaque_by_owner.get(&owner) {
        for &opq in opqs {
            if world.ext.def_src.contains_key(&opq) {
                let _ = world.load_adt(opq);
                if world.ext_mono(opq, Tys::UNIT).is_some() {
                    continue;
                }
            }
            if !world.async_meta.contains_key(&opq) && !world.opaque_concrete.contains_key(&opq) {
                return true;
            }
        }
    }
    false
}

fn populate_async_meta(world: &mut World, items: &Items, checked_map: &[Option<Typeck>]) {
    let mut async_defs: Vec<(u32, u32)> = world.async_opaque.iter().map(|(&d, &o)| (d, o)).collect();
    async_defs.sort_unstable();
    for (def, opaque_def) in async_defs {
        let Some(t) = checked_map.get(def as usize).and_then(|o| o.as_ref()) else {
            continue;
        };
        let Some(&file_idx) = items.def_file.get(&def) else {
            continue;
        };
        let src = items.files[file_idx as usize].src();
        let mut awaits = Vec::new();
        let mut extra_slots = Vec::new();
        collect_async_body_nodes(world, &src, t, t.body, &mut awaits, &mut extra_slots);
        let local_tys: Vec<Ty> = t.locals.iter().map(|l| l.ty).collect();
        let local_ids: Vec<u32> = (0..t.locals.len() as u32).collect();
        let output_ty = world.async_output.get(&def).copied().unwrap_or(t.ret);
        let meta = crate::world::AsyncBodyMeta {
            block_ord: None,
            owner_def: def,
            body_node: t.body,
            param_count: t.locals.iter().take_while(|l| l.node < src.first(t.body)).count(),
            local_tys,
            local_ids,
            awaits,
            extra_slots,
            output_ty,
        };
        std::sync::Arc::make_mut(&mut world.async_meta).insert(opaque_def, meta);
    }
    for cid in 0..world.closures.len() {
        let info = &world.closures[cid];
        if info.kind == crate::world::ClosureKind::Async
            && let Some(t) = checked_map.get(info.parent_def as usize).and_then(|o| o.as_ref())
        {
            populate_async_block_meta(world, items, t, cid as u32);
        }
    }
    let mut opaque_by_owner: FastMap<u32, Vec<u32>> = FastMap::default();
    for (&opq, &owner) in world.opaque_owner.iter() {
        opaque_by_owner.entry(owner).or_default().push(opq);
    }
    for v in opaque_by_owner.values_mut() {
        v.sort_unstable();
    }
    let mut seed_owners: Vec<u32> = Vec::new();
    let mut seen_tys: FastSet<Ty> = FastSet::default();
    for t in checked_map.iter().flatten() {
        for r in &t.res {
            if let Res::Def(callee) = *r
                && owner_needs_async_or_opaque_meta(world, items, checked_map, &opaque_by_owner, callee)
            {
                seed_owners.push(callee);
            }
        }
        collect_opaque_owners_in_ty(world, t.ret, &mut seed_owners, &mut seen_tys, 0);
        for loc in &t.locals {
            collect_opaque_owners_in_ty(world, loc.ty, &mut seed_owners, &mut seen_tys, 0);
        }
        if let Some(&opq) = world.async_opaque.get(&t.def)
            && let Some(meta) = world.async_meta.get(&opq).cloned()
        {
            for &lt in &meta.local_tys {
                collect_opaque_owners_in_ty(world, lt, &mut seed_owners, &mut seen_tys, 0);
            }
            for aw in &meta.awaits {
                collect_opaque_owners_in_ty(world, aw.fut_ty, &mut seed_owners, &mut seen_tys, 0);
            }
            for &(_, et) in &meta.extra_slots {
                collect_opaque_owners_in_ty(world, et, &mut seed_owners, &mut seen_tys, 0);
            }
        }
    }
    seed_owners.sort_unstable();
    seed_owners.dedup();
    let mut pending: Vec<u32> = Vec::new();
    let mut seen: FastSet<u32> = FastSet::default();
    for owner in seed_owners {
        if owner_needs_async_or_opaque_meta(world, items, checked_map, &opaque_by_owner, owner) && seen.insert(owner) {
            pending.push(owner);
        }
    }
    if !pending.is_empty() {
        let mut scratch = crate::pool::take_check_scratch();
        let mut cursor = 0usize;
        let max_dep_checks = 2048usize;
        while cursor < pending.len() && cursor < max_dep_checks {
            let callee = pending[cursor];
            cursor += 1;
            if !owner_needs_async_or_opaque_meta(world, items, checked_map, &opaque_by_owner, callee) {
                continue;
            }
            let saved_ext_src = if world.ext.def_src.contains_key(&callee) {
                world.load_ext_bounds_meta(callee);
                if let Some(ks) = world.param_kinds(callee) {
                    std::sync::Arc::make_mut(&mut world.def_param_kinds).entry(callee).or_insert(ks);
                }
                world.ext.def_src.remove(&callee)
            } else {
                None
            };
            let mut cx = Cx::new_with_scratch(world, items, callee, scratch);
            let res = cx.check_fn_nonstrict();
            let (ct, s) = cx.into_parts();
            if let Some(src_entry) = saved_ext_src {
                world.ext.def_src.insert(callee, src_entry);
            }
            scratch = s;
            if res.is_ok() {
                populate_async_meta_for_def(world, items, callee, &ct);
                if let Some(ids) = world.closures_by_parent.get(&callee).cloned() {
                    for cid in ids {
                        let info = &world.closures[cid as usize];
                        if info.kind == crate::world::ClosureKind::Async && ct.res(info.node) == Res::Closure(cid) {
                            populate_async_block_meta(world, items, &ct, cid);
                        }
                    }
                }
                let mut next_owners: Vec<u32> = Vec::new();
                for r in &ct.res {
                    if let Res::Def(sub) = *r {
                        next_owners.push(sub);
                    }
                }
                if let Some(opqs) = opaque_by_owner.get(&callee) {
                    for &opq in opqs {
                        if let Some(&cty) = world.opaque_concrete.get(&opq) {
                            collect_opaque_owners_in_ty(world, cty, &mut next_owners, &mut seen_tys, 0);
                        }
                        if let Some(meta) = world.async_meta.get(&opq).cloned() {
                            for &lt in &meta.local_tys {
                                collect_opaque_owners_in_ty(world, lt, &mut next_owners, &mut seen_tys, 0);
                            }
                            for aw in &meta.awaits {
                                collect_opaque_owners_in_ty(world, aw.fut_ty, &mut next_owners, &mut seen_tys, 0);
                            }
                            for &(_, et) in &meta.extra_slots {
                                collect_opaque_owners_in_ty(world, et, &mut next_owners, &mut seen_tys, 0);
                            }
                        }
                    }
                }
                next_owners.sort_unstable();
                next_owners.dedup();
                for sub in next_owners {
                    if owner_needs_async_or_opaque_meta(world, items, checked_map, &opaque_by_owner, sub) && seen.insert(sub) {
                        pending.push(sub);
                    }
                }
            }
        }
        crate::pool::put_check_scratch(scratch);
    }
}

fn populate_lazy_async_meta(world: &mut World, items: &Items, t: &Typeck, _in_lazy_scope: bool) {
    populate_async_meta_for_def(world, items, t.def, t);
    if let Some(ids) = world.closures_by_parent.get(&t.def).cloned() {
        for cid in ids {
            let info = &world.closures[cid as usize];
            if info.kind == crate::world::ClosureKind::Async && t.res(info.node) == Res::Closure(cid) {
                populate_async_block_meta(world, items, t, cid);
            }
        }
    }
    let mut pending: Vec<u32> = Vec::new();
    let mut seen: FastSet<u32> = FastSet::default();
    seen.insert(t.def);
    for res in &t.res {
        if let Res::Def(callee) = *res
            && let Some(&opq) = world.async_opaque.get(&callee)
            && !world.async_meta.get(&opq).is_some_and(|m| m.body_node != 0)
            && items.def_file.contains_key(&callee)
            && !world.def_ty[callee as usize].is_none()
            && seen.insert(callee)
        {
            pending.push(callee);
        }
    }
    if !pending.is_empty() {
        let mut scratch = crate::pool::take_check_scratch();
        let mut cursor = 0usize;
        while cursor < pending.len() {
            let callee = pending[cursor];
            cursor += 1;
            let saved_ext_src = if world.ext.def_src.contains_key(&callee) && world.def_params[callee as usize] > 0 {
                world.load_ext_bounds_meta(callee);
                if let Some(ks) = world.param_kinds(callee) {
                    std::sync::Arc::make_mut(&mut world.def_param_kinds).entry(callee).or_insert(ks);
                }
                world.ext.def_src.remove(&callee)
            } else {
                None
            };
            let mut cx = Cx::new_with_scratch(world, items, callee, scratch);
            let res = cx.check_fn_nonstrict();
            let (ct, s) = cx.into_parts();
            if let Some(src_entry) = saved_ext_src {
                world.ext.def_src.insert(callee, src_entry);
            }
            scratch = s;
            if res.is_ok() {
                populate_async_meta_for_def(world, items, callee, &ct);
                if let Some(ids) = world.closures_by_parent.get(&callee).cloned() {
                    for cid in ids {
                        let info = &world.closures[cid as usize];
                        if info.kind == crate::world::ClosureKind::Async && ct.res(info.node) == Res::Closure(cid) {
                            populate_async_block_meta(world, items, &ct, cid);
                        }
                    }
                }
                for r in &ct.res {
                    if let Res::Def(sub) = *r
                        && let Some(&opq) = world.async_opaque.get(&sub)
                        && !world.async_meta.get(&opq).is_some_and(|m| m.body_node != 0)
                        && items.def_file.contains_key(&sub)
                        && !world.def_ty[sub as usize].is_none()
                        && seen.insert(sub)
                    {
                        pending.push(sub);
                    }
                }
            }
        }
        crate::pool::put_check_scratch(scratch);
    }
}

fn populate_async_block_meta(world: &mut World, items: &Items, t: &Typeck, cid: u32) {
    let info = world.closures[cid as usize].clone();
    let src = items.files[t.file as usize].src();
    let mut awaits = Vec::new();
    let mut extra_slots = Vec::new();
    collect_async_body_nodes(world, &src, t, info.body, &mut awaits, &mut extra_slots);
    let body_first = src.first(info.body);
    let mut local_tys: Vec<Ty> = info.captures.iter().map(|c| c.ty).collect();
    let mut local_ids: Vec<u32> = info.captures.iter().map(|c| c.local).collect();
    let cap_count = local_tys.len();
    for (idx, loc) in t.locals.iter().enumerate() {
        if loc.node >= body_first && loc.node <= info.body && !local_ids.contains(&(idx as u32)) {
            local_tys.push(loc.ty);
            local_ids.push(idx as u32);
        }
    }
    let meta = crate::world::AsyncBodyMeta {
        block_ord: Some(world.closure_local_ord(cid)),
        owner_def: t.def,
        body_node: info.body,
        param_count: cap_count,
        local_tys,
        local_ids,
        awaits,
        extra_slots,
        output_ty: info.ret,
    };
    std::sync::Arc::make_mut(&mut world.async_block_meta).insert(cid, meta);
}

fn translate_const_val_from_delta(world: &mut World, delta: &WorkerWorldDelta, val: &mut crate::world::ConstVal) {
    match val {
        crate::world::ConstVal::Array(items) | crate::world::ConstVal::Tuple(items) => {
            for item in items {
                translate_const_val_from_delta(world, delta, item);
            }
        }
        crate::world::ConstVal::Repeat(inner, _) | crate::world::ConstVal::Ref(inner) => {
            translate_const_val_from_delta(world, delta, inner);
        }
        crate::world::ConstVal::Function(ty) if ty.0 >= delta.base_tys => {
            let mut memo = vec![Ty::NONE; delta.kind.len()];
            let mapped = world.translate_ty_from_delta(delta, *ty, &mut memo);
            ty.0 = mapped.0;
        }
        crate::world::ConstVal::Struct(def, fields) => {
            *def = world.translate_def_from_delta(delta, *def);
            for field in fields {
                translate_const_val_from_delta(world, delta, field);
            }
        }
        _ => {}
    }
}

fn translate_typeck_from_delta(
    world: &mut World,
    delta: &WorkerWorldDelta,
    base_closures: u32,
    cmap: &[u32],
    tc: &mut Typeck,
    memo: &mut [Ty],
) {
    let cl = if cmap.is_empty() { None } else { Some((base_closures, cmap)) };
    let has_tys = !delta.kind.is_empty();
    let has_defs = !delta.new_def_hashes.is_empty();
    let has_syms = !delta.new_syms.is_empty();
    let has_closures = !cmap.is_empty();
    let base_tys = delta.base_tys;
    let base_defs = delta.base_defs;
    let base_syms = delta.base_syms;
    if has_tys {
        for ty in &mut tc.ty {
            if !ty.is_none() && ty.0 >= base_tys {
                *ty = world.translate_ty_from_delta_with_closures(delta, cl, *ty, memo);
            }
        }
        for ty in &mut tc.args {
            if !ty.is_none() && ty.0 >= base_tys {
                *ty = world.translate_ty_from_delta_with_closures(delta, cl, *ty, memo);
            }
        }
        if !tc.ret.is_none() && tc.ret.0 >= base_tys {
            tc.ret = world.translate_ty_from_delta_with_closures(delta, cl, tc.ret, memo);
        }
        for adj in &mut tc.adj {
            if let Coerce::UnsizeDyn(ty) = &mut adj.coerce
                && !ty.is_none()
                && ty.0 >= base_tys
            {
                *ty = world.translate_ty_from_delta_with_closures(delta, cl, *ty, memo);
            }
        }
    }
    if has_defs || has_syms || has_closures {
        for res in &mut tc.res {
            match res {
                Res::Def(def) if has_defs && *def >= base_defs => *def = world.translate_def_from_delta(delta, *def),
                Res::Closure(cid) if has_closures && *cid >= base_closures => {
                    *cid = cmap[(*cid - base_closures) as usize];
                }
                Res::PrimConst(_, sym) if has_syms && *sym >= base_syms => *sym = world.translate_sym_from_delta(delta, *sym),
                _ => {}
            }
        }
    }
    if has_tys || has_syms {
        for local in &mut tc.locals {
            if has_syms && local.name >= base_syms {
                local.name = world.translate_sym_from_delta(delta, local.name);
            }
            if has_tys && !local.ty.is_none() && local.ty.0 >= base_tys {
                local.ty = world.translate_ty_from_delta_with_closures(delta, cl, local.ty, memo);
            }
        }
    }
    if (has_tys || has_defs) && !tc.iter_chains.is_empty() {
        for chain in tc.iter_chains.values_mut() {
            chain.base_iter_ty = world.translate_ty_from_delta_with_closures(delta, cl, chain.base_iter_ty, memo);
            chain.base_item_ty = world.translate_ty_from_delta_with_closures(delta, cl, chain.base_item_ty, memo);
            chain.out_item_ty = world.translate_ty_from_delta_with_closures(delta, cl, chain.out_item_ty, memo);
            chain.into_iter_def = world.translate_def_from_delta(delta, chain.into_iter_def);
            for stage in &mut chain.stages {
                match stage {
                    IterStage::Map(_, ty) | IterStage::Copied(ty) => {
                        *ty = world.translate_ty_from_delta_with_closures(delta, cl, *ty, memo);
                    }
                    IterStage::FilterMap(_, ty_a, ty_b) => {
                        *ty_a = world.translate_ty_from_delta_with_closures(delta, cl, *ty_a, memo);
                        *ty_b = world.translate_ty_from_delta_with_closures(delta, cl, *ty_b, memo);
                    }
                    IterStage::Cloned(ty, def) => {
                        *ty = world.translate_ty_from_delta_with_closures(delta, cl, *ty, memo);
                        *def = world.translate_def_from_delta(delta, *def);
                    }
                    _ => {}
                }
            }
        }
    }
    if (has_tys || has_defs) && !tc.body_consts.is_empty() {
        for (ty, cval) in tc.body_consts.values_mut() {
            *ty = world.translate_ty_from_delta_with_closures(delta, cl, *ty, memo);
            translate_const_val_from_delta(world, delta, cval);
        }
    }
    if has_defs && !tc.read_defs.is_empty() {
        for d in &mut tc.read_defs {
            if *d >= base_defs {
                *d = world.translate_def_from_delta(delta, *d);
            }
        }
    }
    ensure_typeck_extern_adts(world, tc);
}

fn translate_const_val_readonly(base_defs: u32, def_map: &[u32], base_tys: u32, ty_map: &[Ty], val: &mut crate::world::ConstVal) {
    use crate::world::ConstVal;
    match val {
        ConstVal::Struct(adt, fields) => {
            if *adt != NONE && *adt >= base_defs {
                let rel = (*adt - base_defs) as usize;
                if rel < def_map.len() {
                    *adt = def_map[rel];
                }
            }
            for f in fields {
                translate_const_val_readonly(base_defs, def_map, base_tys, ty_map, f);
            }
        }
        ConstVal::Array(elems) | ConstVal::Tuple(elems) => {
            for e in elems {
                translate_const_val_readonly(base_defs, def_map, base_tys, ty_map, e);
            }
        }
        ConstVal::Repeat(inner, _) | ConstVal::Ref(inner) => {
            translate_const_val_readonly(base_defs, def_map, base_tys, ty_map, inner);
        }
        ConstVal::Function(ty) if ty.0 >= base_tys => {
            if let Some(mapped) = ty_map.get((ty.0 - base_tys) as usize) {
                ty.0 = mapped.0;
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn translate_typeck_readonly(
    base_tys: u32,
    base_defs: u32,
    base_syms: u32,
    base_closures: u32,
    ty_map: &[Ty],
    def_map: &[u32],
    sym_map: &[u32],
    cmap: &[u32],
    tc: &mut Typeck,
) {
    let has_tys = !ty_map.is_empty();
    let has_defs = !def_map.is_empty();
    let has_syms = !sym_map.is_empty();
    let has_closures = !cmap.is_empty();
    #[inline]
    fn map_ty(ty: Ty, base_tys: u32, ty_map: &[Ty]) -> Ty {
        if !ty.is_none() && !ty.is_scratch() && ty.0 >= base_tys {
            let rel = (ty.0 - base_tys) as usize;
            if rel < ty_map.len() {
                return ty_map[rel];
            }
        }
        ty
    }
    #[inline]
    fn map_def(def: u32, base_defs: u32, def_map: &[u32]) -> u32 {
        if def != NONE && def >= base_defs {
            let rel = (def - base_defs) as usize;
            if rel < def_map.len() {
                return def_map[rel];
            }
        }
        def
    }
    #[inline]
    fn map_sym(sym: u32, base_syms: u32, sym_map: &[u32]) -> u32 {
        if sym != NONE && sym >= base_syms {
            let rel = (sym - base_syms) as usize;
            if rel < sym_map.len() {
                return sym_map[rel];
            }
        }
        sym
    }
    if has_tys {
        for ty in &mut tc.ty {
            *ty = map_ty(*ty, base_tys, ty_map);
        }
        for ty in &mut tc.args {
            *ty = map_ty(*ty, base_tys, ty_map);
        }
        tc.ret = map_ty(tc.ret, base_tys, ty_map);
        for adj in &mut tc.adj {
            if let Coerce::UnsizeDyn(ty) = &mut adj.coerce {
                *ty = map_ty(*ty, base_tys, ty_map);
            }
        }
    }
    if has_defs || has_syms || has_closures {
        for res in &mut tc.res {
            match res {
                Res::Def(def) if has_defs && *def >= base_defs => *def = map_def(*def, base_defs, def_map),
                Res::Closure(cid) if has_closures && *cid >= base_closures => {
                    *cid = cmap[(*cid - base_closures) as usize];
                }
                Res::PrimConst(_, sym) if has_syms && *sym >= base_syms => *sym = map_sym(*sym, base_syms, sym_map),
                _ => {}
            }
        }
    }
    if has_tys || has_syms {
        for local in &mut tc.locals {
            if has_syms && local.name >= base_syms {
                local.name = map_sym(local.name, base_syms, sym_map);
            }
            if has_tys {
                local.ty = map_ty(local.ty, base_tys, ty_map);
            }
        }
    }
    if (has_tys || has_defs) && !tc.iter_chains.is_empty() {
        for chain in tc.iter_chains.values_mut() {
            if has_tys {
                chain.base_iter_ty = map_ty(chain.base_iter_ty, base_tys, ty_map);
                chain.base_item_ty = map_ty(chain.base_item_ty, base_tys, ty_map);
                chain.out_item_ty = map_ty(chain.out_item_ty, base_tys, ty_map);
            }
            if has_defs {
                chain.into_iter_def = map_def(chain.into_iter_def, base_defs, def_map);
            }
            for stage in &mut chain.stages {
                match stage {
                    IterStage::Map(_, ty) | IterStage::Copied(ty) if has_tys => {
                        *ty = map_ty(*ty, base_tys, ty_map);
                    }
                    IterStage::FilterMap(_, ty_a, ty_b) if has_tys => {
                        *ty_a = map_ty(*ty_a, base_tys, ty_map);
                        *ty_b = map_ty(*ty_b, base_tys, ty_map);
                    }
                    IterStage::Cloned(ty, def) => {
                        if has_tys {
                            *ty = map_ty(*ty, base_tys, ty_map);
                        }
                        if has_defs {
                            *def = map_def(*def, base_defs, def_map);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    if (has_tys || has_defs) && !tc.body_consts.is_empty() {
        for (ty, cval) in tc.body_consts.values_mut() {
            if has_tys {
                *ty = map_ty(*ty, base_tys, ty_map);
            }
            translate_const_val_readonly(base_defs, def_map, base_tys, ty_map, cval);
        }
    }
    if has_defs && !tc.read_defs.is_empty() {
        for d in &mut tc.read_defs {
            *d = map_def(*d, base_defs, def_map);
        }
    }
}

fn ensure_typeck_extern_adts(world: &mut World, tc: &Typeck) {
    for res in &tc.res {
        if let Res::Def(def) = *res {
            if (def as usize) >= world.def_kind.len() {
                continue;
            }
            match world.kind(def) {
                DefKind::Struct | DefKind::Enum | DefKind::Union => {
                    if world.ext.def_src.contains_key(&def) && !world.ext.adt_loaded.contains_key(&def) {
                        world.load_adt(def);
                    }
                }
                DefKind::Variant => {
                    let parent = world.def_parent[def as usize];
                    if parent != NONE && world.ext.def_src.contains_key(&parent) && !world.ext.adt_loaded.contains_key(&parent) {
                        world.load_adt(parent);
                    }
                }
                _ => {}
            }
        }
    }
}

fn parse_adt_repr_attr(src: &Src<'_>, node: u32) -> Option<AdtRepr> {
    use nanorust_syntax::{N, T};
    let mut repr = AdtRepr::default();
    let mut found = false;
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
        let mut depth = 0u32;
        let mut close = hi;
        for t in (at + 1)..hi {
            if src.tok(t) == T::OpenParen {
                depth += 1;
            } else if src.tok(t) == T::CloseParen {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close = t;
                    break;
                }
            }
        }
        let mut t = at + 2;
        while t < close {
            if src.tok(t) == T::Ident {
                match src.text(t) {
                    "C" => {
                        repr.is_c = true;
                        found = true;
                    }
                    "transparent" => {
                        repr.is_transparent = true;
                        found = true;
                    }
                    "packed" => {
                        let mut val = 1u32;
                        if t + 2 < close && src.tok(t + 1) == T::OpenParen {
                            if let Ok(parsed) = src.text(t + 2).replace('_', "").parse::<u32>()
                                && parsed > 0
                            {
                                val = parsed;
                            }
                            while t < close && src.tok(t) != T::CloseParen {
                                t += 1;
                            }
                        }
                        repr.packed = Some(repr.packed.map_or(val, |prev| prev.min(val)));
                        found = true;
                    }
                    "align" if t + 2 < close && src.tok(t + 1) == T::OpenParen => {
                        if let Ok(parsed) = src.text(t + 2).replace('_', "").parse::<u32>()
                            && parsed > 0
                        {
                            repr.align = Some(repr.align.map_or(parsed, |prev| prev.max(parsed)));
                            found = true;
                        }
                        while t < close && src.tok(t) != T::CloseParen {
                            t += 1;
                        }
                    }
                    _ => {}
                }
            }
            t += 1;
        }
    }
    found.then_some(repr)
}

fn collect_adt_reprs(world: &mut World, items: &Items) {
    for def in 0..world.def_kind.len() as u32 {
        if !matches!(world.kind(def), DefKind::Struct | DefKind::Union | DefKind::Enum) {
            continue;
        }
        if world.def_adt_repr.contains_key(&def) {
            continue;
        }
        let node = world.def_node[def as usize];
        if node == NONE {
            continue;
        }
        let Some(&file) = items.def_file.get(&def) else {
            continue;
        };
        let src = items.files[file as usize].src();
        if let Some(repr) = parse_adt_repr_attr(&src, node) {
            std::sync::Arc::make_mut(&mut world.def_adt_repr).insert(def, repr);
        }
    }
}

fn write_front_data_name(dst: &mut String, id: usize) {
    dst.clear();
    dst.push_str("__front_d_");
    let mut buf = [0u8; 20];
    let mut pos = buf.len();
    let mut v = id;
    if v == 0 {
        pos -= 1;
        buf[pos] = b'0';
    } else {
        while v > 0 {
            pos -= 1;
            buf[pos] = b'0' + (v % 10) as u8;
            v /= 10;
        }
    }
    dst.push_str(std::str::from_utf8(&buf[pos..]).expect("ascii"));
}

fn fast_bytes_hash(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64 ^ (bytes.len() as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
    let mut i = 0usize;
    let len = bytes.len();
    while i + 8 <= len {
        let w = u64::from_le_bytes([
            bytes[i],
            bytes[i + 1],
            bytes[i + 2],
            bytes[i + 3],
            bytes[i + 4],
            bytes[i + 5],
            bytes[i + 6],
            bytes[i + 7],
        ]);
        h = (h ^ w).wrapping_mul(0x517c_c1b7_2722_0a95);
        i += 8;
    }
    while i < len {
        h = (h ^ (bytes[i] as u64)).wrapping_mul(0x0000_0100_0000_01b3);
        i += 1;
    }
    h ^ (h >> 33)
}

fn const_data_hash(align: u32, bytes: &[u8], relocs: &[nanorust_ir::Reloc]) -> u64 {
    let mut h = fast_bytes_hash(bytes) ^ ((align as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    h = (h ^ (relocs.len() as u64)).wrapping_mul(0x1000_0000_01b3);
    for reloc in relocs {
        let tgt = match reloc.target {
            SymbolRef::Func(f) => (f.index() as u64) << 1,
            SymbolRef::Data(d) => ((d.index() as u64) << 1) | 1,
        };
        h = (h ^ (reloc.offset as u64)).wrapping_mul(0x1000_0000_01b3);
        h = (h ^ tgt).wrapping_mul(0x1000_0000_01b3);
        h = (h ^ (reloc.addend as u64)).wrapping_mul(0x1000_0000_01b3);
    }
    h
}

fn canonicalize_module_with_map(module: &mut Module) -> Option<Vec<FuncId>> {
    let func_count = module.funcs.len();
    let mut ref_pool: Vec<u32> = Vec::new();
    let mut fn_ref_pool: Vec<u32> = Vec::new();
    let mut func_ref_ranges: Vec<(u32, u32)> = Vec::new();
    let mut fn_ref_ranges: Vec<(u32, u32)> = Vec::new();
    let func_map: Option<Vec<FuncId>> = if func_count > 0 {
        let mut used_func = vec![false; func_count];
        let mut raw_ranges: Vec<(u32, u32)> = vec![(0, 0); func_count];
        let mut raw_fn_ranges: Vec<(u32, u32)> = vec![(0, 0); func_count];
        let scan_workers = crate::pool::workers_for(func_count, 64);
        if scan_workers <= 1 {
            ref_pool.reserve(func_count * 6);
            fn_ref_pool.reserve(func_count * 10);
            for (idx, func) in module.funcs.iter().enumerate() {
                if let Some(body) = &func.body {
                    used_func[idx] = true;
                    let start = ref_pool.len() as u32;
                    let fstart = fn_ref_pool.len() as u32;
                    for (ii, inst) in body.insts.iter().enumerate() {
                        match inst {
                            InstData::FuncAddr { func } => {
                                used_func[func.index()] = true;
                                fn_ref_pool.push(ii as u32);
                            }
                            InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => {
                                match callee {
                                    Callee::Direct(func) => {
                                        used_func[func.index()] = true;
                                        fn_ref_pool.push(ii as u32);
                                    }
                                    Callee::Indirect(_) => {
                                        ref_pool.push(ii as u32);
                                    }
                                }
                            }
                            InstData::DataAddr { .. } | InstData::TlsAddr { .. } => {
                                ref_pool.push(ii as u32);
                            }
                            _ => {}
                        }
                    }
                    raw_ranges[idx] = (start, ref_pool.len() as u32);
                    raw_fn_ranges[idx] = (fstart, fn_ref_pool.len() as u32);
                }
            }
        } else {
            let funcs_ref = &module.funcs;
            let next = AtomicUsize::new(0);
            type ScanPart = (Vec<u8>, Vec<u32>, Vec<(usize, u32, u32)>, Vec<u32>, Vec<(usize, u32, u32)>);
            let mut parts: Vec<ScanPart> = (0..scan_workers)
                .map(|_| {
                    (
                        vec![0u8; func_count],
                        Vec::with_capacity(2048),
                        Vec::new(),
                        Vec::with_capacity(4096),
                        Vec::new(),
                    )
                })
                .collect();
            crate::pool::run_workers_mut(
                &mut parts,
                |_, (local_used, local_pool, local_ranges, local_fpool, local_franges)| {
                    loop {
                        let idx = next.fetch_add(1, Ordering::Relaxed);
                        if idx >= func_count {
                            break;
                        }
                        if let Some(body) = &funcs_ref.raw[idx].body {
                            local_used[idx] = 1;
                            let start = local_pool.len() as u32;
                            let fstart = local_fpool.len() as u32;
                            for (ii, inst) in body.insts.iter().enumerate() {
                                match inst {
                                    InstData::FuncAddr { func } => {
                                        local_used[func.index()] = 1;
                                        local_fpool.push(ii as u32);
                                    }
                                    InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => {
                                        match callee {
                                            Callee::Direct(func) => {
                                                local_used[func.index()] = 1;
                                                local_fpool.push(ii as u32);
                                            }
                                            Callee::Indirect(_) => {
                                                local_pool.push(ii as u32);
                                            }
                                        }
                                    }
                                    InstData::DataAddr { .. } | InstData::TlsAddr { .. } => {
                                        local_pool.push(ii as u32);
                                    }
                                    _ => {}
                                }
                            }
                            let end = local_pool.len() as u32;
                            if end > start {
                                local_ranges.push((idx, start, end));
                            }
                            let fend = local_fpool.len() as u32;
                            if fend > fstart {
                                local_franges.push((idx, fstart, fend));
                            }
                        }
                    }
                },
            );
            let total_refs: usize = parts.iter().map(|(_, p, _, _, _)| p.len()).sum();
            let total_frefs: usize = parts.iter().map(|(_, _, _, fp, _)| fp.len()).sum();
            ref_pool.reserve(total_refs);
            fn_ref_pool.reserve(total_frefs);
            for (local_used, local_pool, local_ranges, local_fpool, local_franges) in parts {
                for (i, &u) in local_used.iter().enumerate() {
                    if u != 0 {
                        used_func[i] = true;
                    }
                }
                let base = ref_pool.len() as u32;
                ref_pool.extend_from_slice(&local_pool);
                for (idx, s, e) in local_ranges {
                    raw_ranges[idx] = (base + s, base + e);
                }
                let fbase = fn_ref_pool.len() as u32;
                fn_ref_pool.extend_from_slice(&local_fpool);
                for (idx, s, e) in local_franges {
                    raw_fn_ranges[idx] = (fbase + s, fbase + e);
                }
            }
        }
        for data in &module.datas {
            if let Some(DataInit::Bytes { relocs, .. }) = &data.init {
                for reloc in relocs {
                    if let SymbolRef::Func(func) = reloc.target {
                        used_func[func.index()] = true;
                    }
                }
            }
        }
        let mut func_order: Vec<usize> = (0..func_count).filter(|&i| used_func[i]).collect();
        func_order.sort_by(|&a, &b| {
            module.funcs[FuncId::new(a)]
                .name
                .cmp(&module.funcs[FuncId::new(b)].name)
                .then_with(|| a.cmp(&b))
        });
        let mut fmap = vec![FuncId::new(0); func_count];
        for (new_idx, &old_idx) in func_order.iter().enumerate() {
            fmap[old_idx] = FuncId::new(new_idx);
        }
        let mut old_funcs: Vec<Option<nanorust_ir::Function>> = std::mem::take(&mut module.funcs).into_iter().map(Some).collect();
        func_ref_ranges.reserve(func_order.len());
        fn_ref_ranges.reserve(func_order.len());
        module.funcs = func_order
            .into_iter()
            .map(|old_idx| {
                func_ref_ranges.push(raw_ranges[old_idx]);
                fn_ref_ranges.push(raw_fn_ranges[old_idx]);
                old_funcs[old_idx].take().expect("canonical func")
            })
            .collect();
        let remap_workers = crate::pool::workers_for(module.funcs.len(), 64);
        if remap_workers >= 2 {
            let chunk = module.funcs.len().div_ceil(remap_workers);
            let mut chunks: Vec<(usize, &mut [nanorust_ir::Function])> = module
                .funcs
                .raw
                .chunks_mut(chunk)
                .enumerate()
                .map(|(ci, slice)| (ci * chunk, slice))
                .collect();
            let fmap_ref: &[FuncId] = &fmap;
            let fn_pool_ref: &[u32] = &fn_ref_pool;
            let fn_ranges_ref: &[(u32, u32)] = &fn_ref_ranges;
            crate::pool::run_workers_mut(&mut chunks, |_, (base, slice)| {
                for (off, func) in slice.iter_mut().enumerate() {
                    let (rs, re) = fn_ranges_ref[*base + off];
                    if rs == re {
                        continue;
                    }
                    if let Some(body) = &mut func.body {
                        for &ii in &fn_pool_ref[rs as usize..re as usize] {
                            match &mut body.insts.raw[ii as usize] {
                                InstData::FuncAddr { func } => *func = fmap_ref[func.index()],
                                InstData::Call {
                                    callee: Callee::Direct(func),
                                    ..
                                }
                                | InstData::TailCall {
                                    callee: Callee::Direct(func),
                                    ..
                                }
                                | InstData::Invoke {
                                    callee: Callee::Direct(func),
                                    ..
                                } => *func = fmap_ref[func.index()],
                                _ => {}
                            }
                        }
                    }
                }
            });
        } else {
            for (fidx, func) in module.funcs.iter_mut().enumerate() {
                let (rs, re) = fn_ref_ranges[fidx];
                if rs == re {
                    continue;
                }
                if let Some(body) = &mut func.body {
                    for &ii in &fn_ref_pool[rs as usize..re as usize] {
                        match &mut body.insts.raw[ii as usize] {
                            InstData::FuncAddr { func } => *func = fmap[func.index()],
                            InstData::Call {
                                callee: Callee::Direct(func),
                                ..
                            }
                            | InstData::TailCall {
                                callee: Callee::Direct(func),
                                ..
                            }
                            | InstData::Invoke {
                                callee: Callee::Direct(func),
                                ..
                            } => *func = fmap[func.index()],
                            _ => {}
                        }
                    }
                }
            }
        }
        for data in &mut module.datas {
            if let Some(DataInit::Bytes { relocs, .. }) = &mut data.init {
                for reloc in relocs {
                    if let SymbolRef::Func(func) = &mut reloc.target {
                        *func = fmap[func.index()];
                    }
                }
            }
        }
        Some(fmap)
    } else {
        None
    };

    let old_sigs = std::mem::take(&mut module.sigs);
    let mut old_datas: Vec<Option<nanorust_ir::Data>> = std::mem::take(&mut module.datas).into_iter().map(Some).collect();
    let mut sig_map: Vec<Option<SigId>> = vec![None; old_sigs.len()];
    let mut sig_dedup: FastMap<Signature, SigId> = FastMap::with_capacity_and_hasher(old_sigs.len(), Default::default());
    let mut new_sigs: Vec<Signature> = Vec::with_capacity(old_sigs.len());

    let mut data_map: Vec<Option<DataId>> = vec![None; old_datas.len()];
    let mut data_visiting: Vec<bool> = vec![false; old_datas.len()];
    let mut new_datas: Vec<nanorust_ir::Data> = Vec::with_capacity(old_datas.len());
    let mut const_dedup_first: FastMap<u64, DataId> = FastMap::with_capacity_and_hasher(old_datas.len(), Default::default());
    let mut const_dedup_extra: FastMap<u64, Vec<DataId>> = FastMap::default();

    #[allow(clippy::too_many_arguments)]
    fn visit_data(
        old_idx: usize,
        old_datas: &mut [Option<nanorust_ir::Data>],
        data_map: &mut [Option<DataId>],
        data_visiting: &mut [bool],
        new_datas: &mut Vec<nanorust_ir::Data>,
        const_dedup_first: &mut FastMap<u64, DataId>,
        const_dedup_extra: &mut FastMap<u64, Vec<DataId>>,
    ) -> DataId {
        if let Some(mapped) = data_map[old_idx] {
            return mapped;
        }
        let (is_anon_const, d_align, n_relocs) = {
            let d = old_datas[old_idx].as_ref().expect("old data");
            let is_anon_name = (d.name.starts_with("__front_") && !d.name.starts_with("__front_tls_static_"))
                || (d.name.starts_with("nanorust.front.") && !d.name.starts_with("nanorust.front.static."));
            let anon = is_anon_name
                && d.linkage == Linkage::Local
                && !d.mutable
                && !d.tls
                && d.section.is_none()
                && matches!(d.init, Some(DataInit::Bytes { .. }));
            let n = if anon && let Some(DataInit::Bytes { relocs, .. }) = &d.init {
                relocs.len()
            } else {
                0
            };
            (anon, d.align, n)
        };
        if !data_visiting[old_idx] && is_anon_const {
            data_visiting[old_idx] = true;
            let mut has_cycle = false;
            let mut inline_relocs = [nanorust_ir::Reloc {
                offset: 0,
                target: SymbolRef::Data(DataId::new(0)),
                addend: 0,
            }; 4];
            let mut heap_relocs: Vec<nanorust_ir::Reloc> = Vec::new();
            if n_relocs > 0 && n_relocs <= 4 {
                if let Some(DataInit::Bytes { relocs, .. }) = &old_datas[old_idx].as_ref().expect("old data").init {
                    for (ri, r) in relocs.iter().enumerate() {
                        inline_relocs[ri] = *r;
                    }
                }
                for reloc in &mut inline_relocs[..n_relocs] {
                    if let SymbolRef::Data(dep) = reloc.target {
                        if data_visiting[dep.index()] && data_map[dep.index()].is_none() {
                            has_cycle = true;
                            break;
                        }
                        reloc.target = SymbolRef::Data(visit_data(
                            dep.index(),
                            old_datas,
                            data_map,
                            data_visiting,
                            new_datas,
                            const_dedup_first,
                            const_dedup_extra,
                        ));
                    }
                }
            } else if n_relocs > 4 {
                let raw_relocs = match &old_datas[old_idx].as_ref().expect("old data").init {
                    Some(DataInit::Bytes { relocs, .. }) => relocs.clone(),
                    _ => Vec::new(),
                };
                heap_relocs.reserve(raw_relocs.len());
                for reloc in &raw_relocs {
                    let target = match reloc.target {
                        SymbolRef::Func(f) => SymbolRef::Func(f),
                        SymbolRef::Data(dep) => {
                            if data_visiting[dep.index()] && data_map[dep.index()].is_none() {
                                has_cycle = true;
                                break;
                            }
                            SymbolRef::Data(visit_data(
                                dep.index(),
                                old_datas,
                                data_map,
                                data_visiting,
                                new_datas,
                                const_dedup_first,
                                const_dedup_extra,
                            ))
                        }
                    };
                    heap_relocs.push(nanorust_ir::Reloc {
                        offset: reloc.offset,
                        target,
                        addend: reloc.addend,
                    });
                }
            }
            data_visiting[old_idx] = false;
            if !has_cycle {
                let mapped_slice: &[nanorust_ir::Reloc] = if n_relocs <= 4 { &inline_relocs[..n_relocs] } else { &heap_relocs };
                let d_ref = old_datas[old_idx].as_ref().expect("old data");
                if let Some(DataInit::Bytes { bytes, .. }) = &d_ref.init {
                    let h = const_data_hash(d_align, bytes, mapped_slice);
                    if let Some(&first_cand) = const_dedup_first.get(&h) {
                        let existing = &new_datas[first_cand.index()];
                        if existing.align == d_align
                            && let Some(DataInit::Bytes { bytes: eb, relocs: er }) = &existing.init
                            && eb == bytes
                            && er.as_slice() == mapped_slice
                        {
                            data_map[old_idx] = Some(first_cand);
                            return first_cand;
                        }
                        if let Some(bucket) = const_dedup_extra.get(&h) {
                            for &cand in bucket {
                                let existing = &new_datas[cand.index()];
                                if existing.align == d_align
                                    && let Some(DataInit::Bytes { bytes: eb, relocs: er }) = &existing.init
                                    && eb == bytes
                                    && er.as_slice() == mapped_slice
                                {
                                    data_map[old_idx] = Some(cand);
                                    return cand;
                                }
                            }
                        }
                    }
                    let new_id = DataId::new(new_datas.len());
                    let mut moved = old_datas[old_idx].take().expect("old data");
                    write_front_data_name(&mut moved.name, new_id.index());
                    if let Some(DataInit::Bytes { relocs: dst, .. }) = &mut moved.init {
                        if n_relocs == 0 {
                            dst.clear();
                        } else if n_relocs <= 4 {
                            dst.copy_from_slice(&inline_relocs[..n_relocs]);
                        } else {
                            *dst = heap_relocs;
                        }
                    }
                    new_datas.push(moved);
                    if let std::collections::hash_map::Entry::Vacant(e) = const_dedup_first.entry(h) {
                        e.insert(new_id);
                    } else {
                        const_dedup_extra.entry(h).or_default().push(new_id);
                    }
                    data_map[old_idx] = Some(new_id);
                    return new_id;
                }
            }
        }
        let new_id = DataId::new(new_datas.len());
        data_map[old_idx] = Some(new_id);
        let mut moved = old_datas[old_idx].take().expect("old data");
        if moved.linkage == Linkage::Local
            && ((moved.name.starts_with("__front_") && !moved.name.starts_with("__front_tls_static_"))
                || (moved.name.starts_with("nanorust.front.") && !moved.name.starts_with("nanorust.front.static.")))
        {
            write_front_data_name(&mut moved.name, new_id.index());
        }
        let pending_relocs = match &mut moved.init {
            Some(DataInit::Bytes { relocs, .. }) if !relocs.is_empty() => Some(std::mem::take(relocs)),
            _ => None,
        };
        let pending_alias = match moved.init {
            Some(DataInit::Alias(dep)) => Some(dep),
            _ => None,
        };
        new_datas.push(moved);
        if let Some(relocs) = pending_relocs {
            let mut mapped_relocs = Vec::with_capacity(relocs.len());
            for reloc in relocs {
                let target = match reloc.target {
                    SymbolRef::Func(f) => SymbolRef::Func(f),
                    SymbolRef::Data(dep) => SymbolRef::Data(visit_data(
                        dep.index(),
                        old_datas,
                        data_map,
                        data_visiting,
                        new_datas,
                        const_dedup_first,
                        const_dedup_extra,
                    )),
                };
                mapped_relocs.push(nanorust_ir::Reloc {
                    offset: reloc.offset,
                    target,
                    addend: reloc.addend,
                });
            }
            if let Some(DataInit::Bytes { relocs: dst, .. }) = &mut new_datas[new_id.index()].init {
                *dst = mapped_relocs;
            }
        } else if let Some(dep) = pending_alias {
            let mapped = visit_data(
                dep.index(),
                old_datas,
                data_map,
                data_visiting,
                new_datas,
                const_dedup_first,
                const_dedup_extra,
            );
            new_datas[new_id.index()].init = Some(DataInit::Alias(mapped));
        }
        new_id
    }

    for (fidx, func) in module.funcs.iter_mut().enumerate() {
        let (rs, re) = func_ref_ranges[fidx];
        if rs == re {
            continue;
        }
        if let Some(body) = &mut func.body {
            for &ii in &ref_pool[rs as usize..re as usize] {
                match &mut body.insts.raw[ii as usize] {
                    InstData::Call {
                        callee: Callee::Indirect(sig),
                        ..
                    }
                    | InstData::TailCall {
                        callee: Callee::Indirect(sig),
                        ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Indirect(sig),
                        ..
                    } => {
                        let old_idx = sig.index();
                        let new_sig = if let Some(mapped) = sig_map[old_idx] {
                            mapped
                        } else {
                            let id = if let Some(&existing) = sig_dedup.get(&old_sigs.raw[old_idx]) {
                                existing
                            } else {
                                let s = old_sigs[SigId::new(old_idx)].clone();
                                let id = SigId::new(new_sigs.len());
                                new_sigs.push(s.clone());
                                sig_dedup.insert(s, id);
                                id
                            };
                            sig_map[old_idx] = Some(id);
                            id
                        };
                        *sig = new_sig;
                    }
                    InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                        *data = visit_data(
                            data.index(),
                            &mut old_datas,
                            &mut data_map,
                            &mut data_visiting,
                            &mut new_datas,
                            &mut const_dedup_first,
                            &mut const_dedup_extra,
                        );
                    }
                    _ => {}
                }
            }
        }
    }

    let mut remaining_named: Vec<usize> = (0..old_datas.len())
        .filter(|&i| {
            data_map[i].is_none()
                && old_datas[i].as_ref().is_some_and(|d| {
                    !(d.linkage == Linkage::Local
                        && ((d.name.starts_with("__front_") && !d.name.starts_with("__front_tls_static_"))
                            || (d.name.starts_with("nanorust.front.") && !d.name.starts_with("nanorust.front.static."))))
                })
        })
        .collect();
    remaining_named.sort_by(|&a, &b| {
        old_datas[a]
            .as_ref()
            .expect("old data")
            .name
            .cmp(&old_datas[b].as_ref().expect("old data").name)
            .then_with(|| a.cmp(&b))
    });
    for old_idx in remaining_named {
        visit_data(
            old_idx,
            &mut old_datas,
            &mut data_map,
            &mut data_visiting,
            &mut new_datas,
            &mut const_dedup_first,
            &mut const_dedup_extra,
        );
    }

    module.sigs = IndexVec::from_raw(new_sigs);
    module.datas = IndexVec::from_raw(new_datas);
    func_map
}

struct WorkerJobResult {
    slot_idx: usize,
    def: u32,
    symbol: String,
    func: FuncId,
    outcome: Result<Body, Error>,
}

struct WorkerClosureEmission {
    closure_id: u32,
    key_ty: Ty,
    symbol: String,
    func: FuncId,
    linkage: Linkage,
    sig: Signature,
    args: Vec<Pass>,
    ret: Pass,
    can_unwind: bool,
    arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    ret_cast: Vec<(u64, nanorust_ir::Type)>,
    body: Body,
}

struct WorkerMonoReq {
    def: u32,
    subst: Vec<Ty>,
    symbol: String,
    sig: Signature,
    args: Vec<Pass>,
    ret: Pass,
    can_unwind: bool,
    arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    ret_cast: Vec<(u64, nanorust_ir::Type)>,
}

struct WorkerWaveDelta {
    instance_id: u64,
    initial_func_map: Option<Vec<FuncId>>,
    new_sigs: Vec<Signature>,
    new_funcs: Vec<(String, Signature, Visibility)>,
    new_datas: Vec<nanorust_ir::Data>,
    precompiled: BTreeMap<String, nanorust_backend::Precompiled>,
    results: Vec<WorkerJobResult>,
    closures: Vec<WorkerClosureEmission>,
    helpers: Vec<(String, FuncId, Linkage, Body)>,
    mono_reqs: Vec<WorkerMonoReq>,
    delta_slice: Option<WorkerWorldDelta>,
    unresolved_extern_calls: usize,
    unresolved_extern_counts: BTreeMap<String, usize>,
}

struct WorkerIdMap {
    func_map: IndexVec<FuncId, FuncId>,
    data_map: IndexVec<DataId, DataId>,
    sig_map: IndexVec<SigId, SigId>,
    world_delta: WorkerWorldDelta,
    ty_memo: Vec<Ty>,
}

impl WorkerIdMap {
    fn new(base_tys: u32, base_defs: u32, base_dyns: u32, base_syms: u32) -> Self {
        Self {
            func_map: IndexVec::new(),
            data_map: IndexVec::new(),
            sig_map: IndexVec::new(),
            world_delta: WorkerWorldDelta::empty(base_tys, base_defs, base_dyns, base_syms),
            ty_memo: Vec::new(),
        }
    }
}

struct ModuleMergeState {
    func_by_name: FastMap<String, FuncId>,
    data_by_name: FastMap<String, DataId>,
    const_data: FastMap<u64, Vec<DataId>>,
}

impl ModuleMergeState {
    fn from_module(module: &Module) -> ModuleMergeState {
        let mut func_by_name = FastMap::default();
        for (i, f) in module.funcs.iter_enumerated() {
            func_by_name.insert(f.name.clone(), i);
        }
        let mut data_by_name = FastMap::default();
        let mut const_data: FastMap<u64, Vec<DataId>> = FastMap::default();
        for (i, d) in module.datas.iter().enumerate() {
            let id = DataId::new(i);
            data_by_name.insert(d.name.clone(), id);
            if !d.mutable
                && !d.tls
                && d.section.is_none()
                && let Some(DataInit::Bytes { bytes, relocs }) = &d.init
                && relocs.is_empty()
            {
                let h = const_data_hash(d.align, bytes, &[]);
                const_data.entry(h).or_default().push(id);
            }
        }
        ModuleMergeState {
            func_by_name,
            data_by_name,
            const_data,
        }
    }

    #[inline]
    fn find_const_data(&self, module: &Module, align: u32, bytes: &[u8], hash: u64) -> Option<DataId> {
        let bucket = self.const_data.get(&hash)?;
        for &id in bucket {
            let existing = &module.datas[id];
            if existing.align == align
                && let Some(DataInit::Bytes { bytes: eb, relocs }) = &existing.init
                && relocs.is_empty()
                && eb.as_slice() == bytes
            {
                return Some(id);
            }
        }
        None
    }
}

fn build_decl_template(ctx: &Ctx, module: &Module) -> Vec<DeclTemplateEntry> {
    let mut entries: Vec<DeclTemplateEntry> = ctx
        .fns
        .iter()
        .map(|(&def, abi)| DeclTemplateEntry {
            def,
            symbol: module.func(abi.func).name.clone(),
            abi: std::sync::Arc::clone(abi),
        })
        .collect();
    entries.sort_by_key(|e| (e.abi.func.index(), e.def));
    entries
}

fn seed_worker_ctx(
    module: &mut Module,
    decls: &[DeclTemplateEntry],
    paths: &[String],
    file_line_starts: &std::sync::Arc<Vec<Vec<u32>>>,
    crate_name: &str,
) -> (Ctx, Vec<FuncId>) {
    let mut ctx = Ctx::new(paths.to_vec());
    ctx.file_line_starts = std::sync::Arc::clone(file_line_starts);
    ctx.allow_cold_mono = true;
    ctx.allow_extern_import = true;
    ctx.crate_name = crate_name.to_string();
    module.funcs.reserve(decls.len());
    ctx.fns.reserve(decls.len());
    ctx.fn_by_name.reserve(decls.len());
    let mut func_map = Vec::with_capacity(decls.len());
    for entry in decls {
        let before = module.funcs.len();
        let func = ctx.get_or_declare_func(module, &entry.symbol, entry.abi.sig.clone(), Linkage::Import, Visibility::Default);
        if module.funcs.len() > before {
            func_map.push(entry.abi.func);
        }
        let abi = if func == entry.abi.func {
            std::sync::Arc::clone(&entry.abi)
        } else {
            std::sync::Arc::new(FnAbi {
                can_unwind: entry.abi.can_unwind,
                func,
                args: entry.abi.args.clone(),
                ret: entry.abi.ret,
                sig: entry.abi.sig.clone(),
                arg_casts: entry.abi.arg_casts.clone(),
                ret_cast: entry.abi.ret_cast.clone(),
            })
        };
        ctx.fns.insert(entry.def, abi);
    }
    (ctx, func_map)
}

fn collect_worker_wave_delta(sess: &mut LowerWorkerSession, results: Vec<WorkerJobResult>) -> WorkerWaveDelta {
    let instance_id = sess.instance_id;
    let initial_func_map = sess.initial_func_map.take();
    let world = &sess.w_world;
    let module = &mut sess.w_module;
    let ctx = &mut sess.w_ctx;
    let prev_sigs = &mut sess.prev_sigs;
    let prev_funcs = &mut sess.prev_funcs;
    let prev_datas = &mut sess.prev_datas;
    let prev_mono = &mut sess.prev_mono;
    let seen_closures = &mut sess.seen_closures;
    let prev_unresolved = &mut sess.prev_unresolved;
    let new_sigs = module.sigs.raw[*prev_sigs..].to_vec();
    *prev_sigs = module.sigs.len();
    let new_funcs: Vec<(String, Signature, Visibility)> = module.funcs.raw[*prev_funcs..]
        .iter()
        .map(|f| (f.name.clone(), f.sig.clone(), f.visibility))
        .collect();
    *prev_funcs = module.funcs.len();
    let mut new_datas = Vec::with_capacity(module.datas.len() - *prev_datas);
    for d in &mut module.datas.raw[*prev_datas..] {
        new_datas.push(nanorust_ir::Data {
            name: d.name.clone(),
            linkage: d.linkage,
            visibility: d.visibility,
            mutable: d.mutable,
            tls: d.tls,
            align: d.align,
            section: d.section.clone(),
            init: d.init.take(),
        });
    }
    *prev_datas = module.datas.len();

    let mut closures: Vec<WorkerClosureEmission> = Vec::new();
    if ctx.closure_fns.len() > seen_closures.len() {
        let mut cl_entries: Vec<(u32, Ty, std::sync::Arc<FnAbi>)> = ctx
            .closure_fns
            .iter()
            .map(|(&(id, key_ty), abi)| (id, key_ty, std::sync::Arc::clone(abi)))
            .collect();
        cl_entries.sort_by_key(|(id, _, abi)| (*id, abi.func.index()));
        for (cid, key_ty, abi) in cl_entries {
            let sym = module.funcs[abi.func].name.clone();
            if seen_closures.contains_key(&sym) {
                continue;
            }
            let linkage = module.funcs[abi.func].linkage;
            if let Some(body) = module.funcs[abi.func].body.take() {
                seen_closures.insert(sym.clone(), ());
                closures.push(WorkerClosureEmission {
                    closure_id: cid,
                    key_ty,
                    symbol: sym,
                    func: abi.func,
                    linkage,
                    sig: abi.sig.clone(),
                    args: abi.args.clone(),
                    ret: abi.ret,
                    can_unwind: abi.can_unwind,
                    arg_casts: abi.arg_casts.clone(),
                    ret_cast: abi.ret_cast.clone(),
                    body,
                });
            }
        }
    }

    let mut helpers: Vec<(String, FuncId, Linkage, Body)> = Vec::new();
    for (idx, f) in module.funcs.iter_mut().enumerate() {
        if matches!(f.linkage, Linkage::Local | Linkage::Export)
            && let Some(body) = f.body.take()
        {
            helpers.push((f.name.clone(), FuncId::new(idx), f.linkage, body));
        }
    }

    let mut mono_reqs: Vec<WorkerMonoReq> = Vec::with_capacity(ctx.mono_queue.len() - *prev_mono);
    for (def, subst, abi) in &ctx.mono_queue[*prev_mono..] {
        let symbol = module.func(abi.func).name.clone();
        mono_reqs.push(WorkerMonoReq {
            def: *def,
            subst: subst.clone(),
            symbol,
            sig: abi.sig.clone(),
            args: abi.args.clone(),
            ret: abi.ret,
            can_unwind: abi.can_unwind,
            arg_casts: abi.arg_casts.clone(),
            ret_cast: abi.ret_cast.clone(),
        });
    }
    *prev_mono = ctx.mono_queue.len();
    let cur_tys = world.tys.len() as u32;
    let cur_defs = world.def_kind.len() as u32;
    let cur_dyns = world.ext.dyn_hashes.len() as u32;
    let cur_syms = world.syms.len() as u32;
    let delta_slice = if cur_tys > sess.prev_tys || cur_defs > sess.prev_defs || cur_dyns > sess.prev_dyns || cur_syms > sess.prev_syms {
        let s = world.extract_delta_slice(sess.prev_tys, sess.prev_defs, sess.prev_dyns, sess.prev_syms);
        sess.prev_tys = cur_tys;
        sess.prev_defs = cur_defs;
        sess.prev_dyns = cur_dyns;
        sess.prev_syms = cur_syms;
        Some(s)
    } else {
        None
    };
    let unresolved_extern_calls = ctx.unresolved_extern_calls - *prev_unresolved;
    *prev_unresolved = ctx.unresolved_extern_calls;
    let unresolved_extern_counts = std::mem::take(&mut ctx.unresolved_extern_counts);
    WorkerWaveDelta {
        instance_id,
        initial_func_map,
        new_sigs,
        new_funcs,
        new_datas,
        precompiled: std::mem::take(&mut ctx.precompiled),
        results,
        closures,
        helpers,
        mono_reqs,
        delta_slice,
        unresolved_extern_calls,
        unresolved_extern_counts,
    }
}

fn remap_body_ids(
    body: &mut Body,
    func_map: &IndexSlice<FuncId, FuncId>,
    data_map: &IndexSlice<DataId, DataId>,
    sig_map: &IndexSlice<SigId, SigId>,
) {
    for inst in &mut body.insts {
        match inst {
            InstData::FuncAddr { func } => *func = func_map[*func],
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = data_map[*data],
            InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                Callee::Direct(func) => *func = func_map[*func],
                Callee::Indirect(sig) => *sig = sig_map[*sig],
            },
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn merge_wave_deltas(
    mut deltas: Vec<WorkerWaveDelta>,
    total_jobs: usize,
    snap_base: (u32, u32, u32, u32),
    worker_maps: &mut FastMap<u64, WorkerIdMap>,
    world: &mut World,
    items: &Items,
    module: &mut Module,
    ctx: &mut Ctx,
    merge_state: &mut ModuleMergeState,
    merged_closures: &mut FastMap<String, FuncId>,
    pending_closures: &mut Vec<ClosureSeed>,
    to_verify: &mut Vec<(FuncId, u32, u8)>,
    refused: &mut Vec<(String, Error)>,
    verify_kind: u8,
    local_defs_end: u32,
    strict: bool,
    crate_name: &str,
    phase: &str,
    mut retry_failed: Option<&mut Vec<(usize, FuncId, Error)>>,
) {
    for wd in &mut deltas {
        ctx.unresolved_extern_calls += wd.unresolved_extern_calls;
        for (path, count) in std::mem::take(&mut wd.unresolved_extern_counts) {
            *ctx.unresolved_extern_counts.entry(path).or_default() += count;
        }
        for (sym, pc) in std::mem::take(&mut wd.precompiled) {
            ctx.precompiled.entry(sym).or_insert(pc);
        }
        let maps = worker_maps
            .entry(wd.instance_id)
            .or_insert_with(|| WorkerIdMap::new(snap_base.0, snap_base.1, snap_base.2, snap_base.3));
        if let Some(init_fmap) = wd.initial_func_map.take() {
            maps.func_map = IndexVec::from_raw(init_fmap);
        }
        if let Some(slice) = wd.delta_slice.take() {
            maps.world_delta.append(slice);
            let dlen = maps.world_delta.kind.len();
            if maps.ty_memo.len() < dlen {
                maps.ty_memo.resize(dlen, Ty::NONE);
            }
        }
        for sig in wd.new_sigs.drain(..) {
            maps.sig_map.push(module.add_sig(sig));
        }
        for (name, sig, vis) in wd.new_funcs.drain(..) {
            let id = if let Some(&existing) = merge_state.func_by_name.get(&name) {
                existing
            } else {
                let fid = ctx.get_or_declare_func(module, &name, sig, Linkage::Import, vis);
                merge_state.func_by_name.insert(name, fid);
                fid
            };
            maps.func_map.push(id);
        }
        let mut new_datas: Vec<DataId> = Vec::new();
        for mut d in wd.new_datas.drain(..) {
            let is_named_static =
                d.name.starts_with("nanorust.front.static.") || d.name.starts_with("__front_tls_static_") || d.linkage != Linkage::Local;
            if is_named_static && let Some(&existing) = merge_state.data_by_name.get(&d.name) {
                maps.data_map.push(existing);
                continue;
            }
            let const_hash = if !is_named_static
                && !d.mutable
                && !d.tls
                && d.section.is_none()
                && let Some(DataInit::Bytes { bytes, relocs }) = &d.init
                && relocs.is_empty()
            {
                let h = const_data_hash(d.align, bytes, &[]);
                if let Some(existing) = merge_state.find_const_data(module, d.align, bytes, h) {
                    maps.data_map.push(existing);
                    continue;
                }
                Some(h)
            } else {
                None
            };
            let named_key = if is_named_static { Some(d.name.clone()) } else { None };
            if !is_named_static {
                write_front_data_name(&mut d.name, module.datas.len());
            }
            let did = module.declare_data(d);
            if let Some(key) = named_key {
                merge_state.data_by_name.insert(key, did);
            }
            if let Some(h) = const_hash {
                merge_state.const_data.entry(h).or_default().push(did);
            }
            maps.data_map.push(did);
            new_datas.push(did);
        }
        for did in new_datas {
            match &mut module.datas[did].init {
                Some(DataInit::Bytes { relocs, .. }) => {
                    for reloc in relocs {
                        reloc.target = match reloc.target {
                            SymbolRef::Func(fid) => SymbolRef::Func(maps.func_map[fid]),
                            SymbolRef::Data(d) => SymbolRef::Data(maps.data_map[d]),
                        };
                    }
                }
                Some(DataInit::Alias(d)) => {
                    *d = maps.data_map[*d];
                }
                _ => {}
            }
        }
    }

    if deltas.len() >= 2 && total_jobs >= 8 {
        let maps_ref: &FastMap<u64, WorkerIdMap> = worker_maps;
        crate::pool::run_workers_mut(&mut deltas, |_, wd| {
            let maps = &maps_ref[&wd.instance_id];
            for job in &mut wd.results {
                if let Ok(body) = &mut job.outcome {
                    remap_body_ids(body, &maps.func_map, &maps.data_map, &maps.sig_map);
                }
            }
            for cl in &mut wd.closures {
                remap_body_ids(&mut cl.body, &maps.func_map, &maps.data_map, &maps.sig_map);
            }
            for (_, _, _, body) in &mut wd.helpers {
                remap_body_ids(body, &maps.func_map, &maps.data_map, &maps.sig_map);
            }
        });
    } else {
        for wd in &mut deltas {
            let maps = &worker_maps[&wd.instance_id];
            for job in &mut wd.results {
                if let Ok(body) = &mut job.outcome {
                    remap_body_ids(body, &maps.func_map, &maps.data_map, &maps.sig_map);
                }
            }
            for cl in &mut wd.closures {
                remap_body_ids(&mut cl.body, &maps.func_map, &maps.data_map, &maps.sig_map);
            }
            for (_, _, _, body) in &mut wd.helpers {
                remap_body_ids(body, &maps.func_map, &maps.data_map, &maps.sig_map);
            }
        }
    }

    let mut slots: Vec<Option<(usize, usize)>> = (0..total_jobs).map(|_| None).collect();
    for (wi, wd) in deltas.iter().enumerate() {
        for (ji, job) in wd.results.iter().enumerate() {
            if job.slot_idx < slots.len() {
                slots[job.slot_idx] = Some((wi, ji));
            }
        }
    }
    for (wi, ji) in slots.into_iter().flatten() {
        let maps = &worker_maps[&deltas[wi].instance_id];
        let job = &mut deltas[wi].results[ji];
        let def = job.def;
        let _ = &job.symbol;
        let main_func = maps.func_map[job.func];
        match std::mem::replace(&mut job.outcome, Err(Error::Missing(String::new()))) {
            Ok(body) => {
                module.funcs[main_func].linkage =
                    if (def < local_defs_end && !world.is_ext_origin(def)) || world.extern_symbols.contains_key(&def) {
                        Linkage::Export
                    } else {
                        Linkage::Local
                    };
                module.funcs[main_func].body = Some(body);
                to_verify.push((main_func, def, verify_kind));
            }
            Err(error) => {
                module.funcs[main_func].linkage = Linkage::Import;
                if let Some(retries) = retry_failed.as_deref_mut() {
                    retries.push((job.slot_idx, main_func, error));
                } else {
                    if strict {
                        panic_strict(crate_name, phase, &world.path(def), &format_error_span(items, def, &error), &error);
                    }
                    refused.push((world.path(def), error));
                }
            }
        }
    }

    let mut flat_closures: Vec<(u32, String, usize, usize)> = Vec::new();
    for (wi, wd) in deltas.iter().enumerate() {
        for (ci, cl) in wd.closures.iter().enumerate() {
            flat_closures.push((cl.closure_id, cl.symbol.clone(), wi, ci));
        }
    }
    flat_closures.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    for (cid, sym, wi, ci) in flat_closures {
        if merged_closures.contains_key(&sym) {
            continue;
        }
        let maps = worker_maps.get_mut(&deltas[wi].instance_id).expect("worker maps");
        let raw_key_ty = deltas[wi].closures[ci].key_ty;
        let key_ty = world.translate_ty_from_delta(&maps.world_delta, raw_key_ty, &mut maps.ty_memo);
        let cl = &mut deltas[wi].closures[ci];
        let main_func = maps.func_map[cl.func];
        let body = std::mem::take(&mut cl.body);
        module.funcs[main_func].linkage = if cl.linkage == Linkage::Export {
            Linkage::Export
        } else {
            Linkage::Local
        };
        module.funcs[main_func].body = Some(body);
        merged_closures.insert(sym.clone(), main_func);
        ctx.closure_fns.insert(
            (cid, key_ty),
            std::sync::Arc::new(FnAbi {
                can_unwind: cl.can_unwind,
                func: main_func,
                args: cl.args.clone(),
                ret: cl.ret,
                sig: cl.sig.clone(),
                arg_casts: cl.arg_casts.clone(),
                ret_cast: cl.ret_cast.clone(),
            }),
        );
        pending_closures.push(ClosureSeed {
            closure_id: cid,
            key_ty,
            symbol: sym,
            sig: cl.sig.clone(),
            args: cl.args.clone(),
            ret: cl.ret,
            can_unwind: cl.can_unwind,
            arg_casts: cl.arg_casts.clone(),
            ret_cast: cl.ret_cast.clone(),
        });
        to_verify.push((main_func, cid, 2));
    }

    let mut flat_helpers: Vec<(String, usize, usize)> = Vec::new();
    for (wi, wd) in deltas.iter().enumerate() {
        for (hi, (sym, _, _, _)) in wd.helpers.iter().enumerate() {
            flat_helpers.push((sym.clone(), wi, hi));
        }
    }
    flat_helpers.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    for (_, wi, hi) in flat_helpers {
        let maps = &worker_maps[&deltas[wi].instance_id];
        let (_, fid, linkage, body) = &mut deltas[wi].helpers[hi];
        let main_func = maps.func_map[*fid];
        if module.funcs[main_func].body.is_none() {
            let body = std::mem::take(body);
            module.funcs[main_func].linkage = *linkage;
            module.funcs[main_func].body = Some(body);
        }
    }

    let mut translated_monos: Vec<(u32, String, Vec<Ty>, WorkerMonoReq)> = Vec::new();
    for wd in deltas {
        let maps = worker_maps.get_mut(&wd.instance_id).expect("worker maps");
        let wdelta = &maps.world_delta;
        let memo = &mut maps.ty_memo;
        for req in wd.mono_reqs {
            let mut subst = Vec::with_capacity(req.subst.len());
            for &ty in &req.subst {
                subst.push(world.translate_ty_from_delta(wdelta, ty, memo));
            }
            let def = if req.def >= wdelta.base_defs
                && let Some(&hash) = wdelta.new_def_hashes.get(&req.def)
            {
                world.def_for_hash(hash).unwrap_or(req.def)
            } else {
                req.def
            };
            let sym = req.symbol.clone();
            translated_monos.push((def, sym, subst, req));
        }
    }
    translated_monos.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    for (def, sym, subst, req) in translated_monos {
        let args_ty = world.tys.tuple(&subst);
        if ctx.mono_fns.contains_key(&(def, args_ty)) {
            continue;
        }
        let func = if let Some(&existing) = merge_state.func_by_name.get(&sym) {
            existing
        } else {
            let fid = ctx.get_or_declare_func(module, &sym, req.sig.clone(), Linkage::Import, Visibility::Default);
            merge_state.func_by_name.insert(sym, fid);
            fid
        };
        let abi = std::sync::Arc::new(FnAbi {
            can_unwind: req.can_unwind,
            func,
            args: req.args,
            ret: req.ret,
            sig: req.sig,
            arg_casts: req.arg_casts,
            ret_cast: req.ret_cast,
        });
        ctx.mono_fns.insert((def, args_ty), abi.clone());
        ctx.mono_queue.push((def, subst, abi));
    }
}

impl ColdProgram {
    pub fn signature_diagnostics(&self) -> impl Iterator<Item = String> + '_ {
        self.signature_error_indices.iter().map(move |&index| {
            let (def, error) = &self.items.signature_errors[index];
            let path = self.world.path(*def);
            let span = format_error_span(&self.items, *def, error);
            let mut diagnostic = format!("{path} ({span}): {error:?}");
            if let Some(source) = self.signature_error_source(*def, error.node()) {
                const MAX_SNIPPET_CHARS: usize = 80;
                let mut snippet: String = source.chars().take(MAX_SNIPPET_CHARS).collect();
                if snippet.len() < source.len() {
                    snippet.push('…');
                }
                diagnostic.push_str(&format!(" [{snippet:?}]"));
            }
            diagnostic
        })
    }

    fn signature_error_source(&self, def: u32, node: u32) -> Option<&str> {
        let file = *self.items.def_file.get(&def)?;
        let src = self.items.files.get(file as usize)?.src();
        let lo = *src.ast.lo.get(node as usize)?;
        let hi = *src.ast.hi.get(node as usize)?;
        if lo >= hi {
            return None;
        }
        let start = *src.tokens.start.get(lo as usize)? as usize;
        let end = *src.tokens.end.get((hi - 1) as usize)? as usize;
        src.source.get(start..end)
    }

    pub fn emit_nrx(&mut self, crate_name: &str) -> Vec<u8> {
        emit_nrx_record(self, crate_name)
    }
}

pub fn emit_nrx_record(program: &mut ColdProgram, crate_name: &str) -> Vec<u8> {
    let mut out = Vec::new();
    emit_nrx_record_into(program, crate_name, &mut out);
    out
}

pub fn emit_sysroot_nrx(program: &mut ColdProgram, crate_name: &str, rlib_bytes: &[u8], extra_rlib_bytes: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    emit_nrx_record_with_rlib_into(program, crate_name, rlib_bytes, extra_rlib_bytes, &mut out);
    out
}

pub fn emit_nrx_record_into(program: &mut ColdProgram, crate_name: &str, out: &mut Vec<u8>) {
    emit_nrx_record_with_rlib_into(program, crate_name, &[], &[], out);
}

fn emit_nrx_record_with_rlib_into(
    program: &mut ColdProgram,
    crate_name: &str,
    rlib_bytes: &[u8],
    extra_rlib_bytes: &[&[u8]],
    out: &mut Vec<u8>,
) {
    program.world.skip_nrx_meta = false;
    program.world.sync_nrx_meta();
    let local_defs_end = program.world.def_kind.len() as u32;
    crate::collect::materialize_pub_reexports(&mut program.world, &program.items, local_defs_end);

    let mut param_defaults: BTreeMap<(u32, u32), Ty> = BTreeMap::new();
    {
        let n_defs = program.world.def_kind.len();
        for def in 0..n_defs {
            let def_u32 = def as u32;
            if program.world.ext.def_src.contains_key(&def_u32) {
                continue;
            }
            if !matches!(
                program.world.kind(def_u32),
                DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Trait | DefKind::TyAlias
            ) {
                continue;
            }
            let n_params = program.world.def_params[def];
            if n_params == 0 || !program.items.def_file.contains_key(&def_u32) {
                continue;
            }
            for pi in 0..n_params {
                if let Some(dty) = crate::collect::local_param_default(&mut program.world, &program.items, def_u32, pi as usize)
                    && !dty.is_none()
                    && program.world.tys.kind(dty) != K::Region
                {
                    param_defaults.insert((def_u32, pi), dty);
                }
            }
        }
    }

    if !rlib_bytes.is_empty() {
        reorder_sysroot_raw_vec_inner(&mut program.world, crate_name);
    }

    let rlib_monos: Vec<RlibMono> = if !rlib_bytes.is_empty() || !extra_rlib_bytes.is_empty() {
        match_rlib_v0_monos(&mut program.world, crate_name, rlib_bytes, extra_rlib_bytes)
    } else {
        Vec::new()
    };
    let runtime_shim_syms: Vec<String> = if !rlib_bytes.is_empty() || !extra_rlib_bytes.is_empty() {
        collect_sysroot_runtime_shims(rlib_bytes, extra_rlib_bytes)
    } else {
        Vec::new()
    };

    let stable_crate_id = fnv1a_64(crate_name.as_bytes());
    let mut builder = ExportBuilder::new();
    let world = &mut program.world;
    let fn_def_opt = world.lang_def("fn");
    let fn_mut_def_opt = world.lang_def("fn_mut");
    let fn_once_def_opt = world.lang_def("fn_once");
    let fn_once_out_opt = fn_once_def_opt.and_then(|d| world.trait_assoc_ty(d, "Output"));

    let mut failed_trait_impls: FastSet<u32> = FastSet::default();
    let pre_defs_n = world.def_kind.len();
    for def in 0..pre_defs_n {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != DefKind::Impl {
            continue;
        }
        let has_trait = world.impl_trait.contains_key(&def_u32);
        let node = world.def_node[def];
        if node != NONE
            && let Some(&file_idx) = program.items.def_file.get(&def_u32)
            && let Some(file) = program.items.files.get(file_idx as usize)
        {
            let src = file.src();
            let mut has_for = false;
            let mut has_neg = false;
            let mut depth = 0u32;
            let mut angle = 0u32;
            for t in src.lo(node)..src.hi(node) {
                let tk = src.tok(t);
                match tk {
                    nanorust_syntax::T::OpenBrace if depth == 0 && angle == 0 => break,
                    nanorust_syntax::T::OpenParen | nanorust_syntax::T::OpenBracket | nanorust_syntax::T::OpenBrace => {
                        depth += 1;
                    }
                    nanorust_syntax::T::CloseParen | nanorust_syntax::T::CloseBracket | nanorust_syntax::T::CloseBrace => {
                        depth = depth.saturating_sub(1);
                    }
                    nanorust_syntax::T::Lt if depth == 0 => angle += 1,
                    nanorust_syntax::T::Gt if depth == 0 => angle = angle.saturating_sub(1),
                    nanorust_syntax::T::Bang if depth == 0 && angle == 0 => {
                        has_neg = true;
                    }
                    nanorust_syntax::T::KwFor
                        if depth == 0 && angle == 0 && (t + 1 >= src.hi(node) || src.tok(t + 1) != nanorust_syntax::T::Lt) =>
                    {
                        has_for = true;
                        break;
                    }
                    _ => {}
                }
            }
            if has_for && (!has_trait || has_neg) {
                failed_trait_impls.insert(def_u32);
            }
        }
    }

    let mut assoc_trait_item_map: FastMap<u32, u32> = FastMap::default();
    for def in 0..pre_defs_n {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let dk = world.kind(def_u32);
        if !matches!(dk, DefKind::AssocFn | DefKind::AssocTy | DefKind::AssocConst) {
            continue;
        }
        let parent = world.def_parent[def];
        if parent == NONE || (parent as usize) >= pre_defs_n {
            continue;
        }
        let Some(&(tdef, _)) = world.impl_trait.get(&parent) else {
            continue;
        };
        let name_sym = world.def_name[def];
        let resolved = if let Some(&ti) = world.trait_items.get(&(tdef, name_sym)) {
            Some(ti)
        } else {
            let nm = world.syms.str(name_sym).to_string();
            match dk {
                DefKind::AssocFn => world.trait_method_sym(tdef, name_sym).or_else(|| world.trait_assoc_def(tdef, &nm)),
                DefKind::AssocTy => world.trait_assoc_ty(tdef, &nm).or_else(|| world.trait_assoc_def(tdef, &nm)),
                DefKind::AssocConst => world.trait_assoc_const(tdef, &nm).or_else(|| world.trait_assoc_def(tdef, &nm)),
                _ => None,
            }
        };
        if let Some(ti) = resolved {
            assoc_trait_item_map.insert(def_u32, ti);
        }
    }

    let mut proj_assoc_map: FastMap<(u32, u32), u32> = FastMap::default();
    let proj_keys: Vec<(u32, u32)> = {
        let mut s = std::collections::BTreeSet::new();
        for (&def_u32, projs) in world.proj_bounds.iter() {
            if (def_u32 as usize) < pre_defs_n && !world.ext.def_src.contains_key(&def_u32) {
                for &(_, tdef, assoc_sym, _) in projs {
                    s.insert((tdef, assoc_sym));
                }
            }
        }
        s.into_iter().collect()
    };
    for (tdef, assoc_sym) in proj_keys {
        let resolved = if let Some(&ti) = world.trait_items.get(&(tdef, assoc_sym)) {
            Some(ti)
        } else {
            let nm = world.syms.str(assoc_sym).to_string();
            world.trait_assoc_ty(tdef, &nm).or_else(|| world.trait_assoc_def(tdef, &nm))
        };
        if let Some(ti) = resolved {
            proj_assoc_map.insert((tdef, assoc_sym), ti);
        }
    }

    let extra_sysroot_tys: Vec<Ty> = if !rlib_bytes.is_empty() {
        collect_sysroot_abi_tys(world, crate_name, &rlib_monos)
    } else {
        Vec::new()
    };
    let total_defs = world.def_kind.len();
    let mut def_map: Vec<u32> = vec![NONE; total_defs];
    let mut def_hashes: Vec<u128> = vec![0; total_defs];

    let mut symbol_to_func_pre: FastMap<&str, usize> = FastMap::default();
    for (fi, f) in program.module.funcs.iter().enumerate() {
        if f.body.is_some() && f.linkage == Linkage::Export {
            symbol_to_func_pre.insert(f.name.as_str(), fi);
        }
    }

    let mut export_layout_tys: Vec<Ty> = Vec::new();
    let mut seen_layout_tys: FastSet<Ty> = FastSet::default();
    let mut push_lay_ty = |w: &World, ty: Ty| {
        if !ty.is_none() && !w.tys.has_param(ty) && !w.tys.has_infer(ty) && seen_layout_tys.insert(ty) {
            export_layout_tys.push(ty);
        }
    };
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        if matches!(world.kind(def_u32), DefKind::Struct | DefKind::Enum | DefKind::Union) && world.def_params[def] == 0 {
            let adt_ty = world.tys.adt(def_u32, &[]);
            push_lay_ty(world, adt_ty);
        }
        let dty = world.def_ty[def];
        if !dty.is_none() && !matches!(world.kind(def_u32), DefKind::Fn | DefKind::AssocFn) {
            push_lay_ty(world, dty);
        }
        for field in &world.def_fields[def] {
            push_lay_ty(world, field.ty);
        }
        if matches!(world.kind(def_u32), DefKind::Fn | DefKind::AssocFn) && world.def_params[def] == 0 && !dty.is_none() {
            let symbol = if world.name(def_u32) == "main" && world.def_parent[def] == 0 {
                "main".to_string()
            } else {
                cold_fn_symbol(crate_name, world, def_u32, &[])
            };
            if symbol_to_func_pre.contains_key(symbol.as_str()) {
                let parts: Vec<Ty> = world.tys.args_of(dty).to_vec();
                for pty in parts {
                    push_lay_ty(world, pty);
                }
            }
        }
    }
    let mut impl_defs_pre: Vec<u32> = world.impl_self.keys().copied().collect();
    impl_defs_pre.sort_unstable();
    for idef in &impl_defs_pre {
        if (*idef as usize) < total_defs && !world.ext.def_src.contains_key(idef) {
            push_lay_ty(world, world.impl_self[idef]);
        }
    }
    for &ty in &extra_sysroot_tys {
        push_lay_ty(world, ty);
    }

    let mut foreign_needed: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let mut seen_walk_tys: FastSet<Ty> = FastSet::default();
    fn collect_foreign_defs_in_ty(
        world: &World,
        ty: Ty,
        total_defs: usize,
        seen_tys: &mut FastSet<Ty>,
        out: &mut std::collections::BTreeSet<u32>,
    ) {
        if ty.is_none() || !seen_tys.insert(ty) {
            return;
        }
        let kind = world.tys.kind(ty);
        match kind {
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Array | K::Slice => {
                collect_foreign_defs_in_ty(world, world.tys.inner(ty), total_defs, seen_tys, out);
            }
            K::ArrayConst => {
                collect_foreign_defs_in_ty(world, world.tys.inner(ty), total_defs, seen_tys, out);
                collect_foreign_defs_in_ty(world, Ty(world.tys.b(ty)), total_defs, seen_tys, out);
            }
            K::ConstExpr => {
                if world.tys.a(ty) == crate::ty::CONST_OP_ASSOC {
                    let d = world.tys.b(ty);
                    if (d as usize) < total_defs && world.ext.def_src.contains_key(&d) {
                        out.insert(d);
                    }
                }
            }
            K::Adt | K::Alias | K::FnDef | K::Foreign => {
                let d = world.tys.a(ty);
                if (d as usize) < total_defs && world.ext.def_src.contains_key(&d) {
                    out.insert(d);
                }
            }
            K::Dyn => {
                let dyn_id = world.tys.a(ty);
                if let Some(preds) = world.dyn_preds_of(dyn_id).map(|p| p.to_vec()) {
                    for (_, pdef_hash, pargs, pty) in preds {
                        if let Some(&d) = world.ext.def_of_hash.get(&pdef_hash)
                            && (d as usize) < total_defs
                            && world.ext.def_src.contains_key(&d)
                        {
                            out.insert(d);
                        }
                        for a in pargs {
                            collect_foreign_defs_in_ty(world, a, total_defs, seen_tys, out);
                        }
                        if let Some(t) = pty {
                            collect_foreign_defs_in_ty(world, t, total_defs, seen_tys, out);
                        }
                    }
                }
            }
            _ => {}
        }
        let args: Vec<Ty> = world.tys.args_of(ty).to_vec();
        for a in args {
            collect_foreign_defs_in_ty(world, a, total_defs, seen_tys, out);
        }
    }
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let dty = world.def_ty[def];
        collect_foreign_defs_in_ty(world, dty, total_defs, &mut seen_walk_tys, &mut foreign_needed);
        for field in &world.def_fields[def] {
            if field.def != NONE && (field.def as usize) < total_defs && world.ext.def_src.contains_key(&field.def) {
                foreign_needed.insert(field.def);
            }
            collect_foreign_defs_in_ty(world, field.ty, total_defs, &mut seen_walk_tys, &mut foreign_needed);
        }
        let parent = world.def_parent[def];
        if parent != NONE && (parent as usize) < total_defs && world.ext.def_src.contains_key(&parent) {
            foreign_needed.insert(parent);
        }
    }
    for idef in &impl_defs_pre {
        if (*idef as usize) < total_defs && !world.ext.def_src.contains_key(idef) {
            collect_foreign_defs_in_ty(world, world.impl_self[idef], total_defs, &mut seen_walk_tys, &mut foreign_needed);
            if let Some((tdef, targs)) = world.impl_trait.get(idef) {
                if (*tdef as usize) < total_defs && world.ext.def_src.contains_key(tdef) {
                    foreign_needed.insert(*tdef);
                }
                for &ta in targs {
                    collect_foreign_defs_in_ty(world, ta, total_defs, &mut seen_walk_tys, &mut foreign_needed);
                }
            }
        }
    }
    for (&(mod_def, _), &target_def) in world.types_ns.iter() {
        if (mod_def as usize) < total_defs
            && (target_def as usize) < total_defs
            && !world.ext.def_src.contains_key(&mod_def)
            && world.ext.def_src.contains_key(&target_def)
        {
            foreign_needed.insert(target_def);
        }
    }
    for (&(mod_def, _), &target_def) in world.values_ns.iter() {
        if (mod_def as usize) < total_defs
            && (target_def as usize) < total_defs
            && !world.ext.def_src.contains_key(&mod_def)
            && world.ext.def_src.contains_key(&target_def)
        {
            foreign_needed.insert(target_def);
        }
    }
    for &ty in param_defaults.values() {
        collect_foreign_defs_in_ty(world, ty, total_defs, &mut seen_walk_tys, &mut foreign_needed);
    }
    for (&def_u32, bounds) in world.bounds.iter() {
        if (def_u32 as usize) < total_defs && !world.ext.def_src.contains_key(&def_u32) {
            for &(bty, tdef, ref bargs) in bounds {
                collect_foreign_defs_in_ty(world, bty, total_defs, &mut seen_walk_tys, &mut foreign_needed);
                if (tdef as usize) < total_defs && world.ext.def_src.contains_key(&tdef) {
                    foreign_needed.insert(tdef);
                }
                for &ba in bargs {
                    collect_foreign_defs_in_ty(world, ba, total_defs, &mut seen_walk_tys, &mut foreign_needed);
                }
            }
        }
    }
    for (&def_u32, projs) in world.proj_bounds.iter() {
        if (def_u32 as usize) < total_defs && !world.ext.def_src.contains_key(&def_u32) {
            for &(bty, tdef, assoc_sym, rhs) in projs {
                collect_foreign_defs_in_ty(world, bty, total_defs, &mut seen_walk_tys, &mut foreign_needed);
                if (tdef as usize) < total_defs && world.ext.def_src.contains_key(&tdef) {
                    foreign_needed.insert(tdef);
                }
                if let Some(&assoc_def) = proj_assoc_map.get(&(tdef, assoc_sym))
                    && (assoc_def as usize) < total_defs
                    && world.ext.def_src.contains_key(&assoc_def)
                {
                    foreign_needed.insert(assoc_def);
                }
                collect_foreign_defs_in_ty(world, rhs, total_defs, &mut seen_walk_tys, &mut foreign_needed);
            }
        }
    }
    for &ti in assoc_trait_item_map.values() {
        if (ti as usize) < total_defs && world.ext.def_src.contains_key(&ti) {
            foreign_needed.insert(ti);
        }
    }
    if let Some(d) = fn_once_out_opt
        && (d as usize) < total_defs
        && world.ext.def_src.contains_key(&d)
    {
        foreign_needed.insert(d);
    }
    for &(mdef, ref margs, _, _, _, _) in &rlib_monos {
        if (mdef as usize) < total_defs && world.ext.def_src.contains_key(&mdef) {
            foreign_needed.insert(mdef);
        }
        for &ma in margs {
            collect_foreign_defs_in_ty(world, ma, total_defs, &mut seen_walk_tys, &mut foreign_needed);
        }
    }
    for &ty in &export_layout_tys {
        collect_foreign_defs_in_ty(world, ty, total_defs, &mut seen_walk_tys, &mut foreign_needed);
    }
    let mut parent_stack: Vec<u32> = foreign_needed.iter().copied().collect();
    while let Some(d) = parent_stack.pop() {
        let p = world.def_parent[d as usize];
        if p != NONE && (p as usize) < total_defs && world.ext.def_src.contains_key(&p) && foreign_needed.insert(p) {
            parent_stack.push(p);
        }
    }

    let mut ordered_defs: Vec<u32> = Vec::with_capacity(total_defs);
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if !world.is_ext_origin(def_u32) {
            ordered_defs.push(def_u32);
        }
    }
    let mut foreign_sorted: Vec<(u128, String, u32)> = foreign_needed
        .into_iter()
        .map(|d| {
            let path = world.path(d);
            let hash = world
                .def_hash
                .get(&d)
                .copied()
                .or_else(|| world.ext.def_src.get(&d).map(|&(r, row)| world.ext.recs[r as usize].def_hash(row)))
                .unwrap_or_else(|| stable_def_hash(crate_name, &path, world.kind(d) as u8, d));
            (hash, path, d)
        })
        .collect();
    foreign_sorted.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    for (_, _, d) in foreign_sorted {
        ordered_defs.push(d);
    }

    for def_u32 in ordered_defs {
        let def = def_u32 as usize;
        let is_foreign = world.ext.def_src.contains_key(&def_u32);
        let path = if def == 0 {
            crate_name.to_string()
        } else {
            let raw = world.path(def_u32);
            if let Some(rest) = raw.strip_prefix("crate::") {
                format!("{crate_name}::{rest}")
            } else if raw == "crate" {
                crate_name.to_string()
            } else {
                raw
            }
        };
        let name = if def == 0 { crate_name } else { world.name(def_u32) };
        let hash = world
            .def_hash
            .get(&def_u32)
            .copied()
            .or_else(|| {
                world
                    .ext
                    .def_src
                    .get(&def_u32)
                    .map(|&(r, row)| world.ext.recs[r as usize].def_hash(row))
            })
            .unwrap_or_else(|| stable_def_hash(crate_name, &path, world.kind(def_u32) as u8, def_u32));
        def_hashes[def] = hash;
        let kind = map_export_def_kind(world.kind(def_u32));
        let krate = if is_foreign {
            path.split("::").next().unwrap_or(crate_name)
        } else {
            crate_name
        };
        let segment = if is_foreign {
            world
                .ext
                .def_src
                .get(&def_u32)
                .map(|&(r, rrow)| world.ext.recs[r as usize].def_segment(rrow))
                .unwrap_or(name)
        } else if def == 0 || world.kind(def_u32) == DefKind::Impl {
            ""
        } else {
            world.name(def_u32)
        };
        let export_name = if !is_foreign && world.kind(def_u32) == DefKind::Impl {
            ""
        } else {
            name
        };
        let mut flags = if is_foreign { schema::DEF_FOREIGN } else { schema::DEF_PUBLIC };
        if !is_foreign && world.track_caller_defs.contains(&def_u32) {
            flags |= schema::DEF_TRACK_CALLER;
        }
        let row = builder.def(hash, segment, export_name, kind, krate, flags);
        if !is_foreign && world.kind(def_u32) == DefKind::Static {
            export_static_symbol(&mut builder, &program.module, world, crate_name, def_u32, row);
        }
        if let Some(kernel) = world.kernel_defs.get(&def_u32) {
            builder.set(ExportSection::DefKernel, row, kernel.export_code() as u128);
        }
        def_map[def] = row;
    }

    for def in 0..total_defs {
        let row = def_map[def];
        if row == NONE {
            continue;
        }
        let parent = world.def_parent[def];
        let parent_row = if parent != NONE && (parent as usize) < total_defs && parent as usize != def {
            def_map[parent as usize]
        } else {
            NONE
        };
        builder.set(ExportSection::DefParent, row, parent_row as u128);
    }
    if let Some(&root_row) = def_map.first()
        && root_row != NONE
        && let Some(root_file) = program.items.files.first()
        && !root_file.path.is_empty()
        && !root_file.path.starts_with('<')
        && !root_file.path.contains("/lib/rustlib/src/rust/library/")
        && !matches!(
            crate_name,
            "core"
                | "alloc"
                | "std"
                | "proc_macro"
                | "test"
                | "panic_unwind"
                | "panic_abort"
                | "unwind"
                | "compiler_builtins"
                | "rustc_std_workspace_core"
                | "rustc_std_workspace_alloc"
                | "rustc_std_workspace_std"
        )
    {
        let root_file_id = builder.str(&root_file.path);
        builder.set(ExportSection::DefSpanFile, root_row, root_file_id as u128);
    }

    let mut ty_memo: FastMap<Ty, u32> = FastMap::default();
    let erased_region = builder.region(schema::Region::Erased, 0, 0);

    for def in 0..total_defs {
        let def_u32 = def as u32;
        let row = def_map[def];
        if row == NONE || world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let dty = world.def_ty[def];
        if !dty.is_none() {
            let ety = export_ty(world, &mut builder, &def_map, erased_region, dty, &mut ty_memo);
            builder.set(ExportSection::DefType, row, ety as u128);
        }
        let param_count = world.def_params[def];
        let has_bounds =
            world.bounds.get(&def_u32).is_some_and(|v| !v.is_empty()) || world.proj_bounds.get(&def_u32).is_some_and(|v| !v.is_empty());
        if param_count > 0 || has_bounds {
            let gen_row = builder.rows(ExportSection::GenParent);
            builder.push_u32(ExportSection::GenParent, NONE);
            builder.push_u8(ExportSection::GenFlags, u8::from(world.kind(def_u32) == DefKind::Trait));
            builder.open(ExportSection::GenParamStart);
            let pnames = program.items.params.get(&def_u32);
            let pkinds = world.def_param_kinds.get(&def_u32).cloned();
            for pi in 0..param_count {
                let raw_name = pnames
                    .and_then(|v| v.get(pi as usize))
                    .map(|&s| world.syms.str(s))
                    .filter(|s| !s.is_empty());
                let pkind = pkinds.as_ref().and_then(|v| v.get(pi as usize).copied()).unwrap_or_else(|| {
                    if raw_name.is_some_and(|s| s.starts_with('\'')) {
                        schema::PARAM_LIFETIME
                    } else {
                        schema::PARAM_TYPE
                    }
                });
                let pname = match raw_name {
                    Some(s) => builder.str(s),
                    None => builder.str(&format!("T{pi}")),
                };
                let pdefault = if let Some(&def_ty) = param_defaults.get(&(def_u32, pi)) {
                    export_generic_arg(world, &mut builder, &def_map, erased_region, def_ty, &mut ty_memo)
                } else {
                    NONE
                };
                builder.push_u32(ExportSection::ParamName, pname);
                builder.push_u8(ExportSection::ParamKind, pkind);
                builder.push_u32(ExportSection::ParamIndex, pi);
                builder.push_u32(ExportSection::ParamDef, NONE);
                builder.push_u32(ExportSection::ParamDefault, pdefault);
            }
            let mut pred_items: Vec<u32> = Vec::new();
            if let Some(bounds) = world.bounds.get(&def_u32).cloned() {
                for (bty, tdef, bargs) in bounds {
                    if (tdef as usize) >= def_map.len() || def_map[tdef as usize] == NONE {
                        continue;
                    }
                    let is_fn_trait = Some(tdef) == fn_def_opt || Some(tdef) == fn_mut_def_opt || Some(tdef) == fn_once_def_opt;
                    if is_fn_trait && bargs.len() == 2 {
                        let self_e = export_ty(world, &mut builder, &def_map, erased_region, bty, &mut ty_memo);
                        let args_e = export_ty(world, &mut builder, &def_map, erased_region, bargs[0], &mut ty_memo);
                        let ret_e = export_ty(world, &mut builder, &def_map, erased_region, bargs[1], &mut ty_memo);
                        let plist = builder.list(&[schema::tagged(schema::TAG_TY, self_e), schema::tagged(schema::TAG_TY, args_e)]);
                        let pid = builder.pred(schema::Pred::Trait, def_map[tdef as usize], plist, schema::POLARITY_POSITIVE, 0);
                        pred_items.push(schema::tagged(schema::TAG_PRED, pid));
                        if let Some(out_def) = fn_once_out_opt
                            && (out_def as usize) < def_map.len()
                            && def_map[out_def as usize] != NONE
                        {
                            let proj_pid = builder.pred(
                                schema::Pred::Projection,
                                def_map[out_def as usize],
                                plist,
                                schema::tagged(schema::TAG_TY, ret_e),
                                0,
                            );
                            pred_items.push(schema::tagged(schema::TAG_PRED, proj_pid));
                        }
                        continue;
                    }
                    let mut pargs = Vec::with_capacity(bargs.len() + 1);
                    let self_e = export_ty(world, &mut builder, &def_map, erased_region, bty, &mut ty_memo);
                    pargs.push(schema::tagged(schema::TAG_TY, self_e));
                    for ba in bargs {
                        pargs.push(export_generic_arg(world, &mut builder, &def_map, erased_region, ba, &mut ty_memo));
                    }
                    let plist = builder.list(&pargs);
                    let pid = builder.pred(schema::Pred::Trait, def_map[tdef as usize], plist, schema::POLARITY_POSITIVE, 0);
                    pred_items.push(schema::tagged(schema::TAG_PRED, pid));
                }
            }
            if let Some(projs) = world.proj_bounds.get(&def_u32).cloned() {
                for (bty, tdef, assoc_sym, rhs) in projs {
                    let Some(&assoc_def) = proj_assoc_map.get(&(tdef, assoc_sym)) else {
                        continue;
                    };
                    if (assoc_def as usize) >= def_map.len() || def_map[assoc_def as usize] == NONE {
                        continue;
                    }
                    let self_e = export_ty(world, &mut builder, &def_map, erased_region, bty, &mut ty_memo);
                    let plist = builder.list(&[schema::tagged(schema::TAG_TY, self_e)]);
                    let rhs_e = export_ty(world, &mut builder, &def_map, erased_region, rhs, &mut ty_memo);
                    let pid = builder.pred(
                        schema::Pred::Projection,
                        def_map[assoc_def as usize],
                        plist,
                        schema::tagged(schema::TAG_TY, rhs_e),
                        0,
                    );
                    pred_items.push(schema::tagged(schema::TAG_PRED, pid));
                }
            }
            let preds_list = builder.list(&pred_items);
            builder.push_u32(ExportSection::GenPreds, preds_list);
            builder.set(ExportSection::DefGenerics, row, gen_row as u128);
        }
    }

    for def in 0..total_defs {
        let def_u32 = def as u32;
        let row = def_map[def];
        if row == NONE || world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let adt_kind = match world.kind(def_u32) {
            DefKind::Struct => schema::ADT_STRUCT,
            DefKind::Enum => schema::ADT_ENUM,
            DefKind::Union => schema::ADT_UNION,
            _ => continue,
        };
        let mut repr_bits = 0u32;
        if let Some(repr) = world.def_adt_repr.get(&def_u32) {
            if repr.is_c {
                repr_bits |= schema::REPR_C;
            }
            if repr.is_transparent {
                repr_bits |= schema::REPR_TRANSPARENT;
            }
            if let Some(p) = repr.packed
                && p > 0
            {
                let shift = (p.trailing_zeros() + 1).min(31);
                repr_bits |= schema::REPR_PACKED | (shift << schema::REPR_PACK_SHIFT);
            }
            if let Some(a) = repr.align
                && a > 0
            {
                let shift = (a.trailing_zeros() + 1).min(31);
                repr_bits |= schema::REPR_ALIGN | (shift << schema::REPR_ALIGN_SHIFT);
            }
        }
        if let Some(&(prim, signed)) = world.def_repr.get(&def_u32) {
            let code = match prim {
                Prim::I8 => 0u32,
                Prim::I16 => 1,
                Prim::I32 => 2,
                Prim::I64 => 3,
                Prim::I128 => 4,
                _ => 0,
            } | if signed { 0x80 } else { 0 };
            repr_bits |= schema::REPR_INT | (code << schema::REPR_INT_SHIFT);
        }
        if world.lang_items.get("owned_box").copied() == Some(def_u32) {
            repr_bits |= schema::REPR_BOX | schema::REPR_TRANSPARENT;
        }
        let adt_row = builder.rows(ExportSection::AdtDef);
        builder.push_u32(ExportSection::AdtDef, row);
        builder.push_u8(ExportSection::AdtKind, adt_kind);
        builder.push_u32(ExportSection::AdtRepr, repr_bits);
        builder.open(ExportSection::AdtVariantStart);
        let variants: Vec<u32> = if adt_kind == schema::ADT_ENUM {
            world.def_variants[def].clone()
        } else {
            vec![def_u32]
        };
        for vdef in variants {
            let vrow = if (vdef as usize) < total_defs {
                def_map[vdef as usize]
            } else {
                row
            };
            let vname = builder.str(world.name(vdef));
            let discr = world.def_discr[vdef as usize];
            let ctor = if world.def_ctor_fn.contains(vdef) {
                schema::CTOR_FN
            } else if world.def_fields[vdef as usize].is_empty() {
                schema::CTOR_CONST
            } else {
                schema::CTOR_NONE
            };
            builder.push_u32(ExportSection::VarDef, vrow);
            builder.push_u32(ExportSection::VarName, vname);
            builder.push_u128(ExportSection::VarDiscr, discr);
            builder.push_u8(ExportSection::VarCtor, ctor);
            builder.open(ExportSection::VarFieldStart);
            let fields = world.def_fields[vdef as usize].clone();
            for field in fields {
                let frow = if field.def != NONE && (field.def as usize) < total_defs {
                    def_map[field.def as usize]
                } else {
                    NONE
                };
                let fname = builder.str(world.syms.str(field.name));
                let fty = export_ty(world, &mut builder, &def_map, erased_region, field.ty, &mut ty_memo);
                builder.push_u32(ExportSection::FieldDef, frow);
                builder.push_u32(ExportSection::FieldName, fname);
                builder.push_u32(ExportSection::FieldTy, fty);
                builder.push_u8(ExportSection::FieldVis, 1);
            }
        }
        builder.set(ExportSection::DefExtra, row, adt_row as u128);
    }

    let mut assoc_by_container: FastMap<u32, Vec<u32>> = FastMap::default();
    let mut trait_vtable_defs: FastMap<u32, Vec<u32>> = FastMap::default();
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let kind = match world.kind(def_u32) {
            DefKind::AssocFn => schema::ASSOC_FN,
            DefKind::AssocTy => schema::ASSOC_TYPE,
            DefKind::AssocConst => schema::ASSOC_CONST,
            _ => continue,
        };
        let parent = world.def_parent[def];
        if parent == NONE || (parent as usize) >= total_defs || failed_trait_impls.contains(&parent) {
            continue;
        }
        if kind == schema::ASSOC_FN && world.def_ty[def].is_none() {
            continue;
        }
        let trait_item_row = assoc_trait_item_map
            .get(&def_u32)
            .copied()
            .and_then(|ti| def_map.get(ti as usize).copied())
            .unwrap_or(NONE);
        let arow = builder.rows(ExportSection::AssocDef);
        let name = builder.str(world.name(def_u32));
        let mut aflags = schema::ASSOC_HAS_VALUE;
        if world.def_has_self.contains(def_u32) {
            aflags |= schema::ASSOC_HAS_SELF;
            if world.kind(parent) == DefKind::Trait && kind == schema::ASSOC_FN {
                trait_vtable_defs.entry(parent).or_default().push(def_map[def]);
            }
        }
        builder.push_u32(ExportSection::AssocDef, def_map[def]);
        builder.push_u8(ExportSection::AssocKind, kind);
        builder.push_u32(ExportSection::AssocName, name);
        builder.push_u32(ExportSection::AssocContainer, def_map[parent as usize]);
        builder.push_u32(ExportSection::AssocTraitItem, trait_item_row);
        builder.push_u8(ExportSection::AssocFlags, aflags);
        assoc_by_container.entry(parent).or_default().push(arow);
    }

    for (def, &row) in def_map.iter().enumerate().take(total_defs) {
        let def_u32 = def as u32;
        if row == NONE || world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != DefKind::Trait {
            continue;
        }
        let items_list = assoc_by_container.get(&def_u32).map(|v| v.as_slice()).unwrap_or(&[]);
        let list_id = builder.list(items_list);
        let vtable_items = trait_vtable_defs.get(&def_u32).map(|v| v.as_slice()).unwrap_or(&[]);
        let vtable_list = builder.list(vtable_items);
        let trow = builder.rows(ExportSection::TraitDef);
        builder.push_u32(ExportSection::TraitDef, row);
        builder.push_u32(ExportSection::TraitFlags, 0);
        builder.push_u32(ExportSection::TraitAssoc, list_id);
        builder.push_u32(ExportSection::TraitVtable, vtable_list);
        builder.set(ExportSection::DefExtra, row, trow as u128);
    }

    let mut impl_defs: Vec<u32> = world.impl_self.keys().copied().collect();
    impl_defs.sort_unstable();
    let fn_ptr_trait_opt = world.path_def("core::ops::function::FnPtr");
    let fmt_debug_trait_opt = world.path_def("core::fmt::Debug");
    for idef in impl_defs {
        if (idef as usize) >= total_defs || world.ext.def_src.contains_key(&idef) || failed_trait_impls.contains(&idef) {
            continue;
        }
        if let Some(fpt) = fn_ptr_trait_opt
            && world.tys.kind((*world.impl_self)[&idef]) == K::Param
            && world.bounds.get(&idef).is_some_and(|bs| bs.iter().any(|&(_, td, _)| td == fpt))
            && world.impl_trait.get(&idef).map(|(td, _)| *td) != fmt_debug_trait_opt
        {
            continue;
        }
        let self_ty = (*world.impl_self)[&idef];
        let self_ety = export_ty(world, &mut builder, &def_map, erased_region, self_ty, &mut ty_memo);
        let (trait_row, list_id) = if let Some((tdef, targs)) = world.impl_trait.get(&idef).cloned() {
            let tr = if (tdef as usize) < total_defs {
                def_map[tdef as usize]
            } else {
                NONE
            };
            let mut full_targs: Vec<Ty> = Vec::with_capacity(targs.len() + 2);
            full_targs.push(self_ty);
            full_targs.extend(targs);
            let trait_total = world.def_params.get(tdef as usize).copied().unwrap_or(0) as usize;
            while full_targs.len() < trait_total {
                let idx = full_targs.len();
                let def_ty = param_defaults
                    .get(&(tdef, idx as u32))
                    .copied()
                    .or_else(|| world.param_default(tdef, idx));
                let Some(dt) = def_ty else {
                    break;
                };
                let sub = world.subst_ty(dt, &full_targs);
                full_targs.push(sub);
            }
            let mut tagged_args = Vec::with_capacity(full_targs.len());
            for ta in full_targs {
                tagged_args.push(export_generic_arg(world, &mut builder, &def_map, erased_region, ta, &mut ty_memo));
            }
            (tr, builder.list(&tagged_args))
        } else {
            (NONE, builder.list(&[]))
        };
        let simple_hash = export_simple_key(world, self_ty, &def_hashes);
        let assoc_items = assoc_by_container.get(&idef).map(|v| v.as_slice()).unwrap_or(&[]);
        let assoc_list = builder.list(assoc_items);
        let irow = builder.rows(ExportSection::ImplDef);
        builder.push_u32(ExportSection::ImplDef, def_map[idef as usize]);
        builder.push_u32(ExportSection::ImplTrait, trait_row);
        builder.push_u32(ExportSection::ImplList, list_id);
        builder.push_u32(ExportSection::ImplSelf, self_ety);
        builder.push_u32(ExportSection::ImplFlags, 0);
        builder.push_u128(ExportSection::ImplSimple, simple_hash);
        builder.push_u32(ExportSection::ImplAssoc, assoc_list);
        builder.set(ExportSection::DefExtra, def_map[idef as usize], irow as u128);
    }

    populate_sysroot_known_consts(world, crate_name);
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if def_map[def] == NONE
            || world.ext.def_src.contains_key(&def_u32)
            || !matches!(world.kind(def_u32), DefKind::Const | DefKind::AssocConst)
        {
            continue;
        }
        let Some(cval) = world.const_values.get(&def_u32).cloned() else {
            continue;
        };
        let cty = world.def_ty[def];
        if cty.is_none() || world.tys.has_param(cty) || world.tys.has_infer(cty) {
            continue;
        }
        let ety = export_ty(world, &mut builder, &def_map, erased_region, cty, &mut ty_memo);
        if let Some(mc_row) = export_const_val(world, &mut builder, ety, cty, &cval) {
            builder.set(ExportSection::DefExtra, def_map[def], mc_row as u128);
        }
    }

    let mut child_rows: Vec<(u32, String, u32, u8)> = Vec::new();
    let mut combined_children: BTreeMap<(u32, String, u32), u8> = BTreeMap::new();
    for (&(mod_def, name_sym), &target_def) in world.types_ns.iter() {
        if (mod_def as usize) < total_defs
            && (target_def as usize) < total_defs
            && !world.ext.def_src.contains_key(&mod_def)
            && def_map[mod_def as usize] != NONE
            && def_map[target_def as usize] != NONE
        {
            let key = (
                def_map[mod_def as usize],
                world.syms.str(name_sym).to_string(),
                def_map[target_def as usize],
            );
            *combined_children.entry(key).or_insert(schema::CHILD_PUBLIC) |= schema::CHILD_NS_TYPE;
        }
    }
    for (&(mod_def, name_sym), &target_def) in world.values_ns.iter() {
        if (mod_def as usize) < total_defs
            && (target_def as usize) < total_defs
            && !world.ext.def_src.contains_key(&mod_def)
            && def_map[mod_def as usize] != NONE
            && def_map[target_def as usize] != NONE
        {
            let key = (
                def_map[mod_def as usize],
                world.syms.str(name_sym).to_string(),
                def_map[target_def as usize],
            );
            *combined_children.entry(key).or_insert(schema::CHILD_PUBLIC) |= schema::CHILD_NS_VALUE;
        }
    }
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != DefKind::Enum || def_map[def] == NONE {
            continue;
        }
        for &vdef in &world.def_variants[def] {
            if (vdef as usize) < total_defs && def_map[vdef as usize] != NONE {
                let key = (def_map[def], world.name(vdef).to_string(), def_map[vdef as usize]);
                *combined_children.entry(key).or_insert(schema::CHILD_PUBLIC) |= schema::CHILD_NS_TYPE | schema::CHILD_NS_VALUE;
            }
        }
    }
    for (&(tdef, sym), &mdef) in world.trait_items.iter() {
        if (tdef as usize) < total_defs
            && (mdef as usize) < total_defs
            && !world.is_ext_origin(tdef)
            && world.kind(tdef) == DefKind::Trait
            && def_map[tdef as usize] != NONE
            && def_map[mdef as usize] != NONE
        {
            let ns = match world.kind(mdef) {
                DefKind::AssocTy => schema::CHILD_NS_TYPE,
                DefKind::AssocFn | DefKind::AssocConst => schema::CHILD_NS_VALUE,
                _ => schema::CHILD_NS_TYPE | schema::CHILD_NS_VALUE,
            };
            let key = (def_map[tdef as usize], world.syms.str(sym).to_string(), def_map[mdef as usize]);
            *combined_children.entry(key).or_insert(schema::CHILD_PUBLIC) |= ns;
        }
    }
    for ((m, name, target), flags) in combined_children {
        child_rows.push((m, name, target, flags));
    }
    child_rows.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));
    for (m, name, target, flags) in child_rows {
        let name_id = builder.str(&name);
        builder.push_u32(ExportSection::ChildModule, m);
        builder.push_u32(ExportSection::ChildName, name_id);
        builder.push_u32(ExportSection::ChildRes, target);
        builder.push_u8(ExportSection::ChildPrim, 0);
        builder.push_u8(ExportSection::ChildFlags, flags);
    }

    let mut exported_layouts: FastMap<u32, u32> = FastMap::default();
    let mut ty_to_lay_row: FastMap<Ty, u32> = FastMap::default();
    let is_sysroot_export = !rlib_bytes.is_empty();
    let mut extra_sysroot_layouts: Vec<Ty> = Vec::new();
    if is_sysroot_export && crate_name == "std" {
        for p in ["std::sys::fs::unix::DirEntry", "std::sys::fs::unix::InnerReadDir"] {
            if let Some(d) = world.path_def(p) {
                extra_sysroot_layouts.push(world.tys.adt(d, &[]));
            }
        }
    }
    if is_sysroot_export
        && crate_name == "core"
        && let Some(opt_def) = world.lang_def("Option")
    {
        let p_mut_u8 = world.tys.ptr(Tys::U8, true);
        let p_const_u8 = world.tys.ptr(Tys::U8, false);
        let p_mut_unit = world.tys.ptr(Tys::UNIT, true);
        let p_const_unit = world.tys.ptr(Tys::UNIT, false);
        for fty in [
            world.tys.fn_ptr(&[Tys::UNIT], 0),
            world.tys.fn_ptr(&[p_mut_u8, Tys::UNIT], 0),
            world.tys.fn_ptr(&[p_const_u8, Tys::UNIT], 0),
            world.tys.fn_ptr(&[p_mut_unit, Tys::UNIT], 0),
            world.tys.fn_ptr(&[p_const_unit, Tys::UNIT], 0),
        ] {
            extra_sysroot_layouts.push(world.tys.adt(opt_def, &[fty]));
        }
    }
    for ty in export_layout_tys.into_iter().chain(extra_sysroot_layouts) {
        let lay_id = if is_sysroot_export {
            let Some(id) = ensure_sysroot_rustc_layout(world, ty) else {
                continue;
            };
            id
        } else {
            let Ok(id) = crate::layout::layout(world, ty) else {
                continue;
            };
            id
        };
        if lay_id == NONE || (lay_id as usize) >= world.layouts.len() {
            continue;
        }
        let ety = export_ty(world, &mut builder, &def_map, erased_region, ty, &mut ty_memo);
        let lay = (*world.layouts[lay_id as usize]).clone();
        let lrow = emit_export_layout(world, &mut builder, &mut exported_layouts, ety, lay_id, &lay);
        ty_to_lay_row.insert(ty, lrow);
    }

    let mut symbol_to_func: FastMap<&str, FuncId> = FastMap::default();
    for (fi, f) in program.module.funcs.iter_enumerated() {
        if f.body.is_some() && f.linkage == Linkage::Export {
            symbol_to_func.insert(f.name.as_str(), fi);
        }
    }
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32)
            || !matches!(world.kind(def_u32), DefKind::Fn | DefKind::AssocFn)
            || world.def_params[def] != 0
            || world.def_ty[def].is_none()
        {
            continue;
        }
        let symbol = if world.name(def_u32) == "main" && world.def_parent[def] == 0 {
            "main".to_string()
        } else {
            cold_fn_symbol(crate_name, world, def_u32, &[])
        };
        let Some(&fi) = symbol_to_func.get(symbol.as_str()) else {
            continue;
        };
        let sig_ty = world.def_ty[def];
        let Ok((_, arg_passes, ret_pass)) = fn_abi(world, sig_ty) else {
            continue;
        };
        let ir_sig = &program.module.funcs[fi].sig;
        let abi_row = builder.rows(ExportSection::AbiConv);
        builder.push_u8(ExportSection::AbiConv, 0);
        builder.push_u8(ExportSection::AbiFlags, schema::ABI_CAN_UNWIND);
        builder.open(ExportSection::AbiArgStart);
        let fn_parts: Vec<Ty> = world.tys.args_of(sig_ty).to_vec();
        let ret_ty = fn_parts.last().copied().unwrap_or(Tys::UNIT);
        let arg_tys = if fn_parts.len() > 1 { &fn_parts[..fn_parts.len() - 1] } else { &[] };
        let mut all_passes = Vec::with_capacity(arg_passes.len() + 1);
        all_passes.push((ret_pass, ret_ty));
        for (i, &pass) in arg_passes.iter().enumerate() {
            all_passes.push((pass, arg_tys.get(i).copied().unwrap_or(Tys::UNIT)));
        }
        for (pass, pty) in all_passes {
            let lrow = ty_to_lay_row.get(&pty).copied().unwrap_or(NONE);
            builder.push_u8(ExportSection::ArgMode, export_pass_mode(pass));
            builder.push_u32(ExportSection::ArgLayout, lrow);
            builder.push_u32(ExportSection::ArgAttrs, 0);
            builder.open(ExportSection::ArgCastStart);
        }
        let empty_list = builder.list(&[]);
        let sym_id = builder.str(&symbol);
        let sig_str = format_nrx_sig(ir_sig);
        let sig_id = builder.str(&sig_str);
        builder.push_u32(ExportSection::MonoDef, def_map[def]);
        builder.push_u32(ExportSection::MonoList, empty_list);
        builder.push_u8(ExportSection::MonoKind, schema::MONO_ITEM);
        builder.push_u32(ExportSection::MonoSymbol, sym_id);
        builder.push_u32(ExportSection::MonoAbi, abi_row);
        builder.push_u32(ExportSection::MonoSig, sig_id);
        builder.push_u8(ExportSection::MonoShim, 0);
    }

    let partial_eq_def = world.lang_items.get("partial_eq").copied();
    for (lang_name, &raw_ldef) in world.lang_items.iter() {
        let ldef = if lang_name == "eq"
            && let Some(peq) = partial_eq_def
        {
            peq
        } else if lang_name == "into_future"
            && (raw_ldef as usize) < world.def_kind.len()
            && world.kind(raw_ldef) == DefKind::AssocFn
            && world.def_parent[raw_ldef as usize] != NONE
        {
            world.def_parent[raw_ldef as usize]
        } else {
            raw_ldef
        };
        if (ldef as usize) < def_map.len() && def_map[ldef as usize] != NONE {
            let name_id = builder.str(lang_name);
            builder.push_u32(ExportSection::LangName, name_id);
            builder.push_u32(ExportSection::LangDef, def_map[ldef as usize]);
        }
    }
    if let Some(peq) = partial_eq_def
        && !world.lang_items.contains_key("eq")
        && (peq as usize) < def_map.len()
        && def_map[peq as usize] != NONE
    {
        let name_id = builder.str("eq");
        builder.push_u32(ExportSection::LangName, name_id);
        builder.push_u32(ExportSection::LangDef, def_map[peq as usize]);
    }

    let mut emitted_rlib_syms: FastSet<String> = FastSet::default();
    for (mdef, margs, sym, ir_sig, arg_passes, ret_pass) in rlib_monos {
        if (mdef as usize) >= def_map.len() || def_map[mdef as usize] == NONE {
            continue;
        }
        if !emitted_rlib_syms.insert(sym.clone()) {
            continue;
        }
        let mono_list = if margs.is_empty() {
            builder.list(&[])
        } else {
            let mut tagged = Vec::with_capacity(margs.len());
            for ma in margs {
                tagged.push(export_generic_arg(world, &mut builder, &def_map, erased_region, ma, &mut ty_memo));
            }
            builder.list(&tagged)
        };
        let abi_row = builder.rows(ExportSection::AbiConv);
        builder.push_u8(ExportSection::AbiConv, 0);
        builder.push_u8(ExportSection::AbiFlags, schema::ABI_CAN_UNWIND);
        builder.open(ExportSection::AbiArgStart);
        builder.push_u8(ExportSection::ArgMode, export_pass_mode(ret_pass));
        builder.push_u32(ExportSection::ArgLayout, NONE);
        builder.push_u32(ExportSection::ArgAttrs, 0);
        builder.open(ExportSection::ArgCastStart);
        for pass in arg_passes {
            builder.push_u8(ExportSection::ArgMode, export_pass_mode(pass));
            builder.push_u32(ExportSection::ArgLayout, NONE);
            builder.push_u32(ExportSection::ArgAttrs, 0);
            builder.open(ExportSection::ArgCastStart);
        }
        let sym_id = builder.str(&sym);
        let sig_str = format_nrx_sig(&ir_sig);
        let sig_id = builder.str(&sig_str);
        builder.push_u32(ExportSection::MonoDef, def_map[mdef as usize]);
        builder.push_u32(ExportSection::MonoList, mono_list);
        builder.push_u8(ExportSection::MonoKind, schema::MONO_ITEM);
        builder.push_u32(ExportSection::MonoSymbol, sym_id);
        builder.push_u32(ExportSection::MonoAbi, abi_row);
        builder.push_u32(ExportSection::MonoSig, sig_id);
        builder.push_u8(ExportSection::MonoShim, 0);
    }

    if !runtime_shim_syms.is_empty() && !def_map.is_empty() && def_map[0] != NONE {
        let empty_list = builder.list(&[]);
        let dummy_sig = builder.str("C () -> ()");
        for sym in runtime_shim_syms {
            if !emitted_rlib_syms.insert(sym.clone()) {
                continue;
            }
            let abi_row = builder.rows(ExportSection::AbiConv);
            builder.push_u8(ExportSection::AbiConv, 0);
            builder.push_u8(ExportSection::AbiFlags, 0);
            builder.open(ExportSection::AbiArgStart);
            builder.push_u8(ExportSection::ArgMode, schema::PASS_IGNORE);
            builder.push_u32(ExportSection::ArgLayout, NONE);
            builder.push_u32(ExportSection::ArgAttrs, 0);
            builder.open(ExportSection::ArgCastStart);
            let sym_id = builder.str(&sym);
            builder.push_u32(ExportSection::MonoDef, def_map[0]);
            builder.push_u32(ExportSection::MonoList, empty_list);
            builder.push_u8(ExportSection::MonoKind, schema::MONO_SHIM);
            builder.push_u32(ExportSection::MonoSymbol, sym_id);
            builder.push_u32(ExportSection::MonoAbi, abi_row);
            builder.push_u32(ExportSection::MonoSig, dummy_sig);
            builder.push_u8(ExportSection::MonoShim, 0);
        }
    }

    if is_sysroot_export && crate_name == "std" {
        emit_sysroot_decode_error_kind_mir(
            world,
            &mut builder,
            &def_map,
            erased_region,
            &mut ty_memo,
            program.items.cfg.as_deref(),
        );
    }

    if let Some(cfg) = &program.items.cfg {
        builder.crate_cfg(cfg);
    }
    builder.finish(crate_name, stable_crate_id, out);
}

fn emit_sysroot_decode_error_kind_mir(
    world: &mut World,
    builder: &mut ExportBuilder,
    def_map: &[u32],
    erased_region: u32,
    ty_memo: &mut FastMap<Ty, u32>,
    cfg: Option<&[(String, Option<String>)]>,
) {
    let mut decode_def = NONE;
    for d in 0..def_map.len() as u32 {
        if def_map[d as usize] == NONE || world.ext.def_src.contains_key(&d) {
            continue;
        }
        if world.name(d) == "decode_error_kind" {
            let p = world.path(d);
            if p.starts_with("crate::sys::io::error::") || p.starts_with("std::sys::io::error::") {
                decode_def = d;
                break;
            }
        }
    }
    if decode_def == NONE {
        return;
    }
    let Some(kind_def) = world
        .path_def("core::io::error::ErrorKind")
        .or_else(|| world.path_def("std::io::error::ErrorKind"))
    else {
        return;
    };
    world.load_adt(kind_def);
    let variants = world.def_variants[kind_def as usize].clone();
    if variants.is_empty() {
        return;
    }
    let mut variant_discr: BTreeMap<String, u128> = BTreeMap::new();
    for (idx, &vdef) in variants.iter().enumerate() {
        let name = world.name(vdef).to_string();
        variant_discr.insert(name, idx as u128);
    }
    let Some(&uncat_discr) = variant_discr.get("Uncategorized") else {
        return;
    };
    let is_macos = cfg.is_some_and(|list| list.iter().any(|(k, v)| k == "target_os" && v.as_deref() == Some("macos")));
    let table: &[(i32, &str)] = if is_macos {
        &[
            (1, "PermissionDenied"),
            (2, "NotFound"),
            (4, "Interrupted"),
            (5, "InputOutputError"),
            (7, "ArgumentListTooLong"),
            (11, "Deadlock"),
            (12, "OutOfMemory"),
            (13, "PermissionDenied"),
            (16, "ResourceBusy"),
            (17, "AlreadyExists"),
            (18, "CrossesDevices"),
            (20, "NotADirectory"),
            (21, "IsADirectory"),
            (22, "InvalidInput"),
            (23, "TooManyOpenFiles"),
            (24, "TooManyOpenFiles"),
            (26, "ExecutableFileBusy"),
            (27, "FileTooLarge"),
            (28, "StorageFull"),
            (29, "NotSeekable"),
            (30, "ReadOnlyFilesystem"),
            (31, "TooManyLinks"),
            (32, "BrokenPipe"),
            (35, "WouldBlock"),
            (36, "InProgress"),
            (42, "Unsupported"),
            (45, "Unsupported"),
            (48, "AddrInUse"),
            (49, "AddrNotAvailable"),
            (50, "NetworkDown"),
            (51, "NetworkUnreachable"),
            (53, "ConnectionAborted"),
            (54, "ConnectionReset"),
            (57, "NotConnected"),
            (60, "TimedOut"),
            (61, "ConnectionRefused"),
            (62, "FilesystemLoop"),
            (63, "InvalidFilename"),
            (65, "HostUnreachable"),
            (66, "DirectoryNotEmpty"),
            (69, "QuotaExceeded"),
            (70, "StaleNetworkFileHandle"),
            (78, "Unsupported"),
            (102, "Unsupported"),
        ]
    } else {
        &[
            (1, "PermissionDenied"),
            (2, "NotFound"),
            (4, "Interrupted"),
            (5, "InputOutputError"),
            (7, "ArgumentListTooLong"),
            (11, "WouldBlock"),
            (12, "OutOfMemory"),
            (13, "PermissionDenied"),
            (16, "ResourceBusy"),
            (17, "AlreadyExists"),
            (18, "CrossesDevices"),
            (20, "NotADirectory"),
            (21, "IsADirectory"),
            (22, "InvalidInput"),
            (23, "TooManyOpenFiles"),
            (24, "TooManyOpenFiles"),
            (26, "ExecutableFileBusy"),
            (27, "FileTooLarge"),
            (28, "StorageFull"),
            (29, "NotSeekable"),
            (30, "ReadOnlyFilesystem"),
            (31, "TooManyLinks"),
            (32, "BrokenPipe"),
            (35, "Deadlock"),
            (36, "InvalidFilename"),
            (38, "Unsupported"),
            (39, "DirectoryNotEmpty"),
            (40, "FilesystemLoop"),
            (92, "Unsupported"),
            (95, "Unsupported"),
            (98, "AddrInUse"),
            (99, "AddrNotAvailable"),
            (100, "NetworkDown"),
            (101, "NetworkUnreachable"),
            (103, "ConnectionAborted"),
            (104, "ConnectionReset"),
            (107, "NotConnected"),
            (110, "TimedOut"),
            (111, "ConnectionRefused"),
            (113, "HostUnreachable"),
            (115, "InProgress"),
            (116, "StaleNetworkFileHandle"),
            (122, "QuotaExceeded"),
        ]
    };
    let kind_ty = world.tys.adt(kind_def, &[]);
    let kind_ety = export_ty(world, builder, def_map, erased_region, kind_ty, ty_memo);
    let i32_ety = export_ty(world, builder, def_map, erased_region, Tys::I32, ty_memo);

    let mut discr_to_block: BTreeMap<u128, u32> = BTreeMap::new();
    let mut ordered_discrs: Vec<u128> = Vec::new();
    let mut cases: Vec<(u128, u32)> = Vec::new();
    for &(code, vname) in table {
        let Some(&discr) = variant_discr.get(vname) else {
            continue;
        };
        let block = *discr_to_block.entry(discr).or_insert_with(|| {
            ordered_discrs.push(discr);
            ordered_discrs.len() as u32
        });
        cases.push(((code as u32) as u128, block));
    }
    let otherwise_block = *discr_to_block.entry(uncat_discr).or_insert_with(|| {
        ordered_discrs.push(uncat_discr);
        ordered_discrs.len() as u32
    });
    let mut discr_to_mc: BTreeMap<u128, u32> = BTreeMap::new();
    for &discr in &ordered_discrs {
        let mc_row = builder.rows(ExportSection::McKind);
        builder.push_u8(ExportSection::McKind, schema::MC_INT);
        builder.push_u32(ExportSection::McTy, kind_ety);
        builder.push_u32(ExportSection::McA, 0);
        builder.push_u32(ExportSection::McB, 0);
        builder.push_u128(ExportSection::McValue, discr);
        discr_to_mc.insert(discr, mc_row);
    }

    builder.push_u32(ExportSection::MirDef, def_map[decode_def as usize]);
    builder.push_u32(ExportSection::MirFlags, schema::MIR_NOT_PROMOTED);
    builder.push_u32(ExportSection::MirArgCount, 1);
    builder.open(ExportSection::MirLocalStart);
    builder.push_u32(ExportSection::LocalTy, kind_ety);
    builder.push_u8(ExportSection::LocalFlags, schema::LOCAL_MUT);
    builder.push_u32(ExportSection::LocalTy, i32_ety);
    builder.push_u8(ExportSection::LocalFlags, 0);

    builder.open(ExportSection::MirBlockStart);
    let bb0_code = builder.rows(ExportSection::MirCode);
    builder.push_u32(ExportSection::BlockCode, bb0_code);
    builder.push_u8(ExportSection::BlockFlags, 0);
    builder.push_u32(ExportSection::MirCode, schema::TM_SWITCH);
    builder.push_u32(ExportSection::MirCode, schema::OPERAND_COPY);
    builder.push_u32(ExportSection::MirCode, 1);
    builder.push_u32(ExportSection::MirCode, 0);
    builder.push_u32(ExportSection::MirCode, cases.len() as u32);
    for (val, target) in cases {
        builder.push_u32(ExportSection::MirCode, val as u32);
        builder.push_u32(ExportSection::MirCode, (val >> 32) as u32);
        builder.push_u32(ExportSection::MirCode, (val >> 64) as u32);
        builder.push_u32(ExportSection::MirCode, (val >> 96) as u32);
        builder.push_u32(ExportSection::MirCode, target);
    }
    builder.push_u32(ExportSection::MirCode, otherwise_block);

    for &discr in &ordered_discrs {
        let mc_row = discr_to_mc[&discr];
        let bb_code = builder.rows(ExportSection::MirCode);
        builder.push_u32(ExportSection::BlockCode, bb_code);
        builder.push_u8(ExportSection::BlockFlags, 0);
        builder.push_u32(ExportSection::MirCode, schema::ST_ASSIGN);
        builder.push_u32(ExportSection::MirCode, 0);
        builder.push_u32(ExportSection::MirCode, 0);
        builder.push_u32(ExportSection::MirCode, schema::RV_USE);
        builder.push_u32(ExportSection::MirCode, schema::OPERAND_CONST);
        builder.push_u32(ExportSection::MirCode, mc_row);
        builder.push_u32(ExportSection::MirCode, 0);
        builder.push_u32(ExportSection::MirCode, schema::TM_RETURN);
    }
}

fn encode_nrx_ty_text_cl(world: &World, ty: Ty, out: &mut String, depth: u8, cl: &FastMap<Ty, (u64, u32)>) -> bool {
    use std::fmt::Write as _;
    if ty.is_none() || depth > 32 {
        return false;
    }
    let k = world.tys.kind(ty);
    let a = world.tys.a(ty);
    let b = world.tys.b(ty);
    match k {
        K::Bool => out.push('b'),
        K::Char => out.push('c'),
        K::I8 => out.push_str("s1"),
        K::I16 => out.push_str("s2"),
        K::I32 => out.push_str("s3"),
        K::I64 => out.push_str("s4"),
        K::I128 => out.push_str("s5"),
        K::Isize => out.push_str("s0"),
        K::U8 => out.push_str("u1"),
        K::U16 => out.push_str("u2"),
        K::U32 => out.push_str("u3"),
        K::U64 => out.push_str("u4"),
        K::U128 => out.push_str("u5"),
        K::Usize => out.push_str("u0"),
        K::F32 => out.push_str("f1"),
        K::F64 => out.push_str("f2"),
        K::Str => out.push('S'),
        K::Never => out.push('!'),
        K::Region => out.push('g'),
        K::Error => out.push('E'),
        K::Ref => {
            out.push('&');
            return encode_nrx_ty_text_cl(world, Ty(a), out, depth + 1, cl);
        }
        K::RefMut => {
            out.push('m');
            return encode_nrx_ty_text_cl(world, Ty(a), out, depth + 1, cl);
        }
        K::Ptr => {
            out.push('*');
            return encode_nrx_ty_text_cl(world, Ty(a), out, depth + 1, cl);
        }
        K::PtrMut => {
            out.push('M');
            return encode_nrx_ty_text_cl(world, Ty(a), out, depth + 1, cl);
        }
        K::Slice => {
            out.push('[');
            if !encode_nrx_ty_text_cl(world, Ty(a), out, depth + 1, cl) {
                return false;
            }
            out.push(']');
        }
        K::Array => {
            out.push('a');
            let _ = write!(out, "{b}");
            out.push(';');
            return encode_nrx_ty_text_cl(world, Ty(a), out, depth + 1, cl);
        }
        K::ArrayConst => {
            out.push('A');
            if !encode_nrx_ty_text_cl(world, Ty(b), out, depth + 1, cl) {
                return false;
            }
            out.push(';');
            return encode_nrx_ty_text_cl(world, Ty(a), out, depth + 1, cl);
        }
        K::Tuple => {
            let args = world.tys.args_of(ty);
            out.push('(');
            let _ = write!(out, "{}", args.len());
            out.push(':');
            for (i, &arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                if !encode_nrx_ty_text_cl(world, arg, out, depth + 1, cl) {
                    return false;
                }
            }
            out.push(')');
        }
        K::Adt | K::FnDef | K::Alias => {
            out.push(match k {
                K::Adt => 'd',
                K::FnDef => 'F',
                _ => 'q',
            });
            if !encode_nrx_def_text(world, a, out) {
                return false;
            }
            let args = world.tys.args_of(ty);
            out.push('(');
            let _ = write!(out, "{}", args.len());
            out.push(':');
            for (i, &arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                if !encode_nrx_ty_text_cl(world, arg, out, depth + 1, cl) {
                    return false;
                }
            }
            out.push(')');
        }
        K::FnPtr => {
            out.push('P');
            let _ = write!(out, "{b}");
            let args = world.tys.args_of(ty);
            out.push('(');
            let _ = write!(out, "{}", args.len());
            out.push(':');
            for (i, &arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                if !encode_nrx_ty_text_cl(world, arg, out, depth + 1, cl) {
                    return false;
                }
            }
            out.push(')');
        }
        K::Param => {
            out.push('p');
            let _ = write!(out, "{a}");
            out.push(';');
        }
        K::ConstInt => {
            out.push('k');
            let _ = write!(out, "{}", world.tys.const_int_val(ty));
            out.push(';');
        }
        K::ConstExpr => {
            let args = world.tys.args_of(ty);
            if a == crate::ty::CONST_OP_ASSOC {
                out.push('Y');
                if !encode_nrx_def_text(world, b, out) {
                    return false;
                }
            } else if a == crate::ty::CONST_OP_ASSOC_NAME {
                let s = world.syms.str(b);
                out.push('W');
                let _ = write!(out, "{}:{s}", s.len());
            } else {
                out.push('Z');
                let _ = write!(out, "{a}:{b}");
            }
            out.push('(');
            let _ = write!(out, "{}", args.len());
            out.push(':');
            for (i, &arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                if !encode_nrx_ty_text_cl(world, arg, out, depth + 1, cl) {
                    return false;
                }
            }
            out.push(')');
        }
        K::Foreign => {
            out.push('x');
            return encode_nrx_def_text(world, a, out);
        }
        K::Closure => {
            if let Some(info) = world.closures.get(a as usize) {
                if info.parent_def != NONE && !world.ext.def_src.contains_key(&info.parent_def) {
                    let local_ord = world.closure_local_ord(a);
                    let kind_code: u32 = match info.kind {
                        crate::world::ClosureKind::Fn => 0,
                        crate::world::ClosureKind::FnMut => 1,
                        crate::world::ClosureKind::FnOnce => 2,
                        crate::world::ClosureKind::Async if world.async_block_meta.contains_key(&a) => 4,
                        crate::world::ClosureKind::Async => 3,
                    };
                    out.push('L');
                    let _ = write!(out, "{kind_code}");
                    out.push(',');
                    let mut rel = String::new();
                    world.push_nrx_canon_path(info.parent_def, &mut rel);
                    let _ = write!(out, "{}", rel.len());
                    out.push(':');
                    out.push_str(&rel);
                    out.push(',');
                    let _ = write!(out, "{local_ord}");
                    out.push(',');
                    let _ = write!(out, "{}", info.captures.len());
                    out.push('[');
                    for (ci, cap) in info.captures.iter().enumerate() {
                        if ci > 0 {
                            out.push(',');
                        }
                        let mcode: u32 = match cap.mode {
                            crate::world::CaptureMode::ByValue => 0,
                            crate::world::CaptureMode::ByRef => 1,
                            crate::world::CaptureMode::ByMutRef => 2,
                        };
                        let _ = write!(out, "{mcode}");
                        out.push(',');
                        if !encode_nrx_ty_text_cl(world, cap.ty, out, depth + 1, cl) {
                            return false;
                        }
                    }
                    out.push(']');
                    out.push(',');
                    let _ = write!(out, "{}", info.params.len());
                    out.push('[');
                    for (pi, &pt) in info.params.iter().enumerate() {
                        if pi > 0 {
                            out.push(',');
                        }
                        if !encode_nrx_ty_text_cl(world, pt, out, depth + 1, cl) {
                            return false;
                        }
                    }
                    out.push(']');
                    out.push(',');
                    if !encode_nrx_ty_text_cl(world, info.ret, out, depth + 1, cl) {
                        return false;
                    }
                    let cargs = world.tys.args_of(ty);
                    out.push('(');
                    let _ = write!(out, "{}", cargs.len());
                    out.push(':');
                    for (ai, &carg) in cargs.iter().enumerate() {
                        if ai > 0 {
                            out.push(',');
                        }
                        if !encode_nrx_ty_text_cl(world, carg, out, depth + 1, cl) {
                            return false;
                        }
                    }
                    out.push(')');
                    if kind_code == 4 {
                        let meta = &world.async_block_meta[&a];
                        let _ = write!(out, "{}:", meta.local_tys.len());
                        for &ty in &meta.local_tys {
                            if !encode_nrx_ty_text_cl(world, ty, out, depth + 1, cl) {
                                return false;
                            }
                        }
                        let _ = write!(out, "{}:", meta.awaits.len());
                        for site in &meta.awaits {
                            let _ = write!(out, "{}:", site.borrowed.len());
                            for &(_, ty) in &site.borrowed {
                                if !encode_nrx_ty_text_cl(world, ty, out, depth + 1, cl) {
                                    return false;
                                }
                            }
                            if !encode_nrx_ty_text_cl(world, site.fut_ty, out, depth + 1, cl)
                                || !encode_nrx_ty_text_cl(world, site.out_ty, out, depth + 1, cl)
                            {
                                return false;
                            }
                        }
                        let _ = write!(out, "{}:", meta.extra_slots.len());
                        for &(_, ty) in &meta.extra_slots {
                            if !encode_nrx_ty_text_cl(world, ty, out, depth + 1, cl) {
                                return false;
                            }
                        }
                    }
                } else if let Some(&(size, _align)) = cl.get(&ty) {
                    out.push('a');
                    let _ = write!(out, "{size}");
                    out.push(';');
                    out.push_str("u1");
                } else {
                    return false;
                }
            } else if let Some(&(size, _align)) = cl.get(&ty) {
                out.push('a');
                let _ = write!(out, "{size}");
                out.push(';');
                out.push_str("u1");
            } else {
                return false;
            }
        }
        K::Dyn => {
            let Some(preds) = world.dyn_preds_of(a) else {
                return false;
            };
            out.push('D');
            out.push('(');
            let _ = write!(out, "{}", preds.len());
            out.push(':');
            for (i, (pkind, pdef_hash, pargs, term)) in preds.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{}", *pkind as u32);
                out.push(',');
                if *pdef_hash == 0 {
                    out.push('z');
                } else if world.ext.def_of_hash.contains_key(pdef_hash) || *pdef_hash > (u32::MAX as u128) {
                    out.push('h');
                    for shift in (0..32).rev() {
                        let nib = ((*pdef_hash >> (shift * 4)) & 0xf) as usize;
                        out.push(b"0123456789abcdef"[nib] as char);
                    }
                } else if (*pdef_hash as usize) < world.def_kind.len() {
                    if !encode_nrx_def_text(world, *pdef_hash as u32, out) {
                        return false;
                    }
                } else {
                    out.push('h');
                    for shift in (0..32).rev() {
                        let nib = ((*pdef_hash >> (shift * 4)) & 0xf) as usize;
                        out.push(b"0123456789abcdef"[nib] as char);
                    }
                }
                out.push('(');
                let _ = write!(out, "{}", pargs.len());
                out.push(':');
                for (ai, &arg) in pargs.iter().enumerate() {
                    if ai > 0 {
                        out.push(',');
                    }
                    if !encode_nrx_ty_text_cl(world, arg, out, depth + 1, cl) {
                        return false;
                    }
                }
                out.push(')');
                if let Some(tty) = term {
                    out.push('Y');
                    if !encode_nrx_ty_text_cl(world, *tty, out, depth + 1, cl) {
                        return false;
                    }
                } else {
                    out.push('N');
                }
            }
            out.push(')');
        }
        _ => return false,
    }
    true
}

fn encode_nrx_def_text(world: &World, def: u32, out: &mut String) -> bool {
    use std::fmt::Write as _;
    if def == NONE || (def as usize) >= world.def_kind.len() {
        return false;
    }
    if let Some(&hash) = world.def_hash.get(&def) {
        out.push('h');
        for shift in (0..32).rev() {
            let nib = ((hash >> (shift * 4)) & 0xf) as usize;
            out.push(b"0123456789abcdef"[nib] as char);
        }
        return true;
    }
    if let Some(&(rec_id, row)) = world.ext.def_src.get(&def) {
        let hash = world.ext.recs[rec_id as usize].def_hash(row);
        out.push('h');
        for shift in (0..32).rev() {
            let nib = ((hash >> (shift * 4)) & 0xf) as usize;
            out.push(b"0123456789abcdef"[nib] as char);
        }
        return true;
    }
    let mut rel = String::new();
    world.push_nrx_canon_path(def, &mut rel);
    out.push('l');
    let _ = write!(out, "{}", rel.len());
    out.push(':');
    out.push_str(&rel);
    true
}

fn collect_closure_layouts_in_ty(
    world: &mut World,
    ty: Ty,
    closure_layouts: &mut FastMap<Ty, (u64, u32)>,
    seen: &mut FastSet<Ty>,
    depth: u8,
) {
    if depth > 24 || ty.is_none() || !seen.insert(ty) {
        return;
    }
    match world.tys.kind(ty) {
        K::Closure => {
            if !world.tys.has_param(ty)
                && !closure_layouts.contains_key(&ty)
                && let Ok(lid) = crate::layout::layout(world, ty)
            {
                let lay = &world.layouts[lid as usize];
                closure_layouts.insert(ty, (lay.size, lay.align));
            }
            let args = world.tys.args_of(ty).to_vec();
            for arg in args {
                collect_closure_layouts_in_ty(world, arg, closure_layouts, seen, depth + 1);
            }
        }
        K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
            let inner = world.tys.inner(ty);
            collect_closure_layouts_in_ty(world, inner, closure_layouts, seen, depth + 1);
        }
        K::ArrayConst => {
            let inner = world.tys.inner(ty);
            collect_closure_layouts_in_ty(world, inner, closure_layouts, seen, depth + 1);
        }
        K::Tuple | K::Adt | K::FnPtr | K::FnDef | K::Alias => {
            let args = world.tys.args_of(ty).to_vec();
            for arg in args {
                collect_closure_layouts_in_ty(world, arg, closure_layouts, seen, depth + 1);
            }
        }
        _ => {}
    }
}

fn store_async_meta_nrx(world: &mut World) {
    use std::fmt::Write as _;
    let mut entries: Vec<(u32, crate::world::AsyncBodyMeta)> = world
        .async_meta
        .iter()
        .filter(|&(&opaque_def, _)| !world.ext.def_src.contains_key(&opaque_def))
        .map(|(&k, v)| (k, v.clone()))
        .collect();
    for (&opaque_def, &concrete) in world.opaque_concrete.iter() {
        if world.ext.def_src.contains_key(&opaque_def)
            || world.async_meta.contains_key(&opaque_def)
            || world.tys.kind(concrete) != K::Closure
        {
            continue;
        }
        let cid = world.tys.a(concrete);
        if (cid as usize) < world.closures.len()
            && world.closures[cid as usize].kind == crate::world::ClosureKind::Async
            && let Some(meta) = world.async_block_meta.get(&cid)
        {
            entries.push((opaque_def, meta.clone()));
        }
    }
    if entries.is_empty() {
        return;
    }
    entries.sort_by_key(|(d, _)| *d);
    let mut closure_layouts: FastMap<Ty, (u64, u32)> = FastMap::default();
    let mut seen_cl_tys: FastSet<Ty> = FastSet::default();
    for (_, meta) in &entries {
        let all_tys: Vec<Ty> = meta
            .local_tys
            .iter()
            .copied()
            .chain(meta.awaits.iter().flat_map(|aw| {
                std::iter::once(aw.fut_ty)
                    .chain(std::iter::once(aw.out_ty))
                    .chain(aw.borrowed.iter().map(|&(_, t)| t))
            }))
            .chain(meta.extra_slots.iter().map(|&(_, t)| t))
            .chain(std::iter::once(meta.output_ty))
            .collect();
        for ty in all_tys {
            collect_closure_layouts_in_ty(world, ty, &mut closure_layouts, &mut seen_cl_tys, 0);
        }
    }
    for (opaque_def, meta) in entries {
        let mut sym = String::from("__nr_m:a:");
        world.push_nrx_canon_path(opaque_def, &mut sym);
        sym.push('=');
        let _ = write!(sym, "{}", meta.param_count);
        sym.push('~');
        if !encode_nrx_def_text(world, meta.owner_def, &mut sym) {
            continue;
        }
        sym.push('~');
        let _ = write!(sym, "{}", meta.local_tys.len());
        sym.push('~');
        let mut ok = true;
        for &lty in &meta.local_tys {
            ok &= encode_nrx_ty_text_cl(world, lty, &mut sym, 0, &closure_layouts);
            sym.push('~');
        }
        let _ = write!(sym, "{}", meta.awaits.len());
        sym.push('~');
        for aw in &meta.awaits {
            ok &= encode_nrx_ty_text_cl(world, aw.fut_ty, &mut sym, 0, &closure_layouts);
            sym.push('~');
            ok &= encode_nrx_ty_text_cl(world, aw.out_ty, &mut sym, 0, &closure_layouts);
            sym.push('~');
            let _ = write!(sym, "{}", aw.borrowed.len());
            sym.push('~');
            for &(_, bty) in &aw.borrowed {
                ok &= encode_nrx_ty_text_cl(world, bty, &mut sym, 0, &closure_layouts);
                sym.push('~');
            }
        }
        let _ = write!(sym, "{}", meta.extra_slots.len());
        sym.push('~');
        for &(_, ety) in &meta.extra_slots {
            ok &= encode_nrx_ty_text_cl(world, ety, &mut sym, 0, &closure_layouts);
            sym.push('~');
        }
        ok &= encode_nrx_ty_text_cl(world, meta.output_ty, &mut sym, 0, &closure_layouts);
        if let Some(ord) = meta.block_ord {
            let _ = write!(sym, "~{ord}");
        }
        if !ok {
            continue;
        }
        let key_ty = Tys::prim(K::U8);
        if world.monos.contains_key(&(opaque_def, key_ty)) {
            continue;
        }
        world.add_mono(
            opaque_def,
            key_ty,
            crate::world::Mono {
                symbol: sym,
                sig: Signature::new(&[], &[]),
                args: Vec::new(),
                arg_casts: Vec::new(),
                ret: crate::world::Pass::Ignore,
                ret_cast: Vec::new(),
                can_unwind: false,
                local: true,
            },
        );
    }
}

fn exported_list(rec: nanorust_export::Record<'_>, key: u32, width: usize) -> R<Option<std::ops::Range<usize>>> {
    let Some(list) = rec.meta(key) else {
        return Ok(None);
    };
    let invalid = || Error::Unsupported("exported crate metadata list", NONE);
    let list = u32::try_from(list).map_err(|_| invalid())?;
    if list as usize + 1 >= rec.rows(ExportSection::ListStart) {
        return Err(invalid());
    }
    let range = rec.csr(ExportSection::ListStart, list as usize);
    if range.start > range.end || range.end > rec.rows(ExportSection::ListItem) || !range.len().is_multiple_of(width) {
        return Err(invalid());
    }
    Ok(Some(range))
}

pub(crate) fn exported_string(rec: nanorust_export::Record<'_>, id: u32) -> R<&str> {
    if id as usize >= rec.rows(ExportSection::StrEnd) {
        return Err(Error::Unsupported("exported crate metadata string", NONE));
    }
    Ok(rec.str(id))
}

fn exported_cfg(rec: nanorust_export::Record<'_>) -> R<Option<Vec<CfgEntry>>> {
    let Some(range) = exported_list(rec, schema::META_CFG_LIST, 2)? else {
        return Ok(None);
    };
    let mut cfg = Vec::with_capacity(range.len() / 2);
    for row in range.step_by(2) {
        let key = exported_string(rec, rec.u32(ExportSection::ListItem, row))?.to_owned();
        let value = rec.u32(ExportSection::ListItem, row + 1);
        cfg.push((
            key,
            if value == NONE {
                None
            } else {
                Some(exported_string(rec, value)?.to_owned())
            },
        ));
    }
    Ok(Some(cfg))
}

fn restore_macro_imports(rec: nanorust_export::Record<'_>, library: &mut nanorust_syntax::expand::Library) -> R<()> {
    use nanorust_syntax::Edition;
    let Some(range) = exported_list(rec, schema::META_MACRO_IMPORTS, 3)? else {
        return Ok(());
    };
    for row in range.step_by(3) {
        let name = exported_string(rec, rec.u32(ExportSection::ListItem, row))?;
        let edition = match rec.u32(ExportSection::ListItem, row + 1) {
            2015 => Edition::E2015,
            2018 => Edition::E2018,
            2021 => Edition::E2021,
            2024 => Edition::E2024,
            _ => return Err(Error::Unsupported("exported macro edition", NONE)),
        };
        let source = exported_string(rec, rec.u32(ExportSection::ListItem, row + 2))?;
        library.add_source_edition(name, "", source, edition);
    }
    Ok(())
}

fn detect_crate_edition(root_path: &std::path::Path) -> nanorust_syntax::Edition {
    let mut cur = root_path.parent();
    for _ in 0..4 {
        let Some(dir) = cur else {
            break;
        };
        let manifest = dir.join("Cargo.toml");
        if let Ok(text) = std::fs::read_to_string(&manifest) {
            let mut in_pkg = false;
            for raw in text.lines() {
                let line = raw.split('#').next().unwrap_or("").trim();
                if line.starts_with('[') {
                    in_pkg = line == "[package]";
                    continue;
                }
                if in_pkg
                    && let Some((k, v)) = line.split_once('=')
                    && k.trim() == "edition"
                {
                    let val = v.trim().trim_matches('"');
                    return match val {
                        "2015" => nanorust_syntax::Edition::E2015,
                        "2018" => nanorust_syntax::Edition::E2018,
                        "2021" => nanorust_syntax::Edition::E2021,
                        "2024" => nanorust_syntax::Edition::E2024,
                        _ => nanorust_syntax::Edition::E2021,
                    };
                }
            }
            break;
        }
        cur = dir.parent();
    }
    nanorust_syntax::Edition::E2021
}

fn bridge_external_rlib_crates(
    world: &mut World,
    items: &mut Items,
    local_crate_name: &str,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
) -> R<()> {
    let mut candidates: Vec<(u16, std::path::PathBuf)> = Vec::new();
    for rec_id in 0..world.ext.recs.len() {
        let rec = world.ext.recs[rec_id];
        let krate = rec.krate();
        if krate.is_empty() || krate == local_crate_name {
            continue;
        }
        let ksym = world.syms.intern(krate);
        if world
            .workspace_crates
            .get(&ksym)
            .is_some_and(|&d| d != 0 && !world.ext.def_src.contains_key(&d))
        {
            continue;
        }
        if let Some(root_path) = world.ext_crate_source_root(rec_id as u16) {
            candidates.push((rec_id as u16, root_path));
        }
    }
    if candidates.is_empty() {
        return Ok(());
    }
    for (rec_id, root_path) in candidates {
        let dep_cfg = exported_cfg(world.ext.recs[rec_id as usize])?;
        let cfg = dep_cfg.as_deref().or(cfg);
        let edition = match world.ext.recs[rec_id as usize].meta(schema::META_EDITION) {
            Some(2015) => nanorust_syntax::Edition::E2015,
            Some(2018) => nanorust_syntax::Edition::E2018,
            Some(2021) => nanorust_syntax::Edition::E2021,
            Some(2024) => nanorust_syntax::Edition::E2024,
            Some(_) => return Err(Error::Unsupported("exported crate edition", NONE)),
            None => detect_crate_edition(&root_path),
        };
        let mut rs_paths: Vec<std::path::PathBuf> = Vec::new();
        if let Some(root_dir) = root_path.parent() {
            let mut stack = vec![root_dir.to_path_buf()];
            while let Some(dir) = stack.pop() {
                let Ok(entries) = std::fs::read_dir(&dir) else {
                    continue;
                };
                let mut entries_vec: Vec<std::path::PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
                entries_vec.sort();
                for p in entries_vec {
                    if p.is_dir() {
                        stack.push(p);
                    } else if p.extension().and_then(|e| e.to_str()) == Some("rs") {
                        rs_paths.push(p);
                    }
                }
            }
        }
        if !rs_paths.contains(&root_path) {
            rs_paths.push(root_path.clone());
        }
        rs_paths.sort();
        let mut raw_files: Vec<(std::path::PathBuf, String)> = Vec::with_capacity(rs_paths.len());
        let mut macro_lib = nanorust_syntax::expand::Library::default();
        restore_macro_imports(world.ext.recs[rec_id as usize], &mut macro_lib)?;
        let mut macro_use_mods: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        let root_dir = root_path.parent();
        for p in rs_paths {
            if let Ok(text) = std::fs::read_to_string(&p) {
                if text.contains("macro_use") {
                    for m in collect_macro_use_modules(&text) {
                        macro_use_mods.insert(m);
                    }
                }
                raw_files.push((p, text));
            }
        }
        for (p, text) in &raw_files {
            if text.contains("macro_rules!")
                && let Some(rd) = root_dir
            {
                let rel = p.strip_prefix(rd).ok().and_then(|r| r.to_str()).unwrap_or("");
                let module = nanorust_syntax::expand::module_of(rel);
                macro_lib.add_crate_source_edition("crate", &module, text, edition);
                let leaf = module.rsplit("::").next().unwrap_or(&module);
                if !module.is_empty() && (macro_use_mods.contains(&module) || macro_use_mods.contains(leaf)) {
                    macro_lib.add_crate_source_edition("crate", "", text, edition);
                }
            }
        }
        let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
        let workers = crate::pool::workers_for(raw_files.len(), crate::pool::MIN_ITEMS_PER_WORKER_PARSE);
        let mut parsed_map: BTreeMap<std::path::PathBuf, SourceFile> = BTreeMap::new();
        if workers <= 1 {
            let disk_read = |p: &str| std::fs::read(p).ok();
            let menv = crate::macros::MacroEnv {
                env: None,
                read_file: Some(&disk_read),
            };
            for (p, text) in raw_files {
                let pstr = p.to_string_lossy().into_owned();
                let sf = expand_file_with_library(&pstr, &text, edition, overflow_checks, cfg, &menv, lib_ref);
                parsed_map.insert(p, sf);
            }
        } else {
            let mut order: Vec<(usize, usize)> = raw_files.iter().enumerate().map(|(i, (_, t))| (i, t.len())).collect();
            order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            let next = AtomicUsize::new(0);
            let mut slots: Vec<Option<(std::path::PathBuf, SourceFile)>> = (0..raw_files.len()).map(|_| None).collect();
            let mut batches: Vec<Vec<(usize, std::path::PathBuf, SourceFile)>> = (0..workers).map(|_| Vec::new()).collect();
            crate::pool::run_workers_mut(&mut batches, |_, local| {
                let disk_read = |p: &str| std::fs::read(p).ok();
                let menv = crate::macros::MacroEnv {
                    env: None,
                    read_file: Some(&disk_read),
                };
                loop {
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    if pos >= order.len() {
                        break;
                    }
                    let idx = order[pos].0;
                    let (p, text) = &raw_files[idx];
                    let pstr = p.to_string_lossy().into_owned();
                    let sf = expand_file_with_library(&pstr, text, edition, overflow_checks, cfg, &menv, lib_ref);
                    local.push((idx, p.clone(), sf));
                }
            });
            for batch in batches {
                for (idx, p, sf) in batch {
                    slots[idx] = Some((p, sf));
                }
            }
            for (p, sf) in slots.into_iter().flatten() {
                parsed_map.insert(p, sf);
            }
        }
        if let Some(root_sf) = parsed_map.remove(&root_path) {
            crate::collect::bridge_ext_crate(world, items, rec_id, root_sf, parsed_map, dep_cfg);
        }
    }
    Ok(())
}

fn ensure_dep_derives(sf: SourceFile, overflow_checks: bool, cfg: Option<&[(String, Option<String>)]>) -> SourceFile {
    if (!sf.source.contains("#[derive") && !sf.source.contains("derive("))
        || has_source_expanded(&sf.source, overflow_checks, cfg.map_or(0, |c| c.len()))
    {
        return sf;
    }
    let Some(derived) = crate::derive::synthesize(&sf.source, &sf.file, cfg) else {
        return sf;
    };
    let path = sf.path.clone();
    let edition = sf.file.edition.unwrap_or(nanorust_syntax::Edition::E2024);
    match parse_edition(&path, derived, edition) {
        Ok(parsed) => parsed,
        Err(_) => sf,
    }
}

fn node_slice<'a>(src: &Src<'a>, node: u32) -> &'a str {
    let lo = src.lo(node) as usize;
    let hi = src.hi(node) as usize;
    if lo >= hi || hi > src.tokens.start.len() {
        return "";
    }
    let start = src.tokens.start[lo] as usize;
    let end = src.tokens.end[hi - 1] as usize;
    src.source.get(start..end).unwrap_or("")
}

fn try_std_init_expr(src: &Src<'_>, expr: u32) -> Option<crate::world::ConstVal> {
    use crate::world::{ConstVal, StdInitKind};
    use nanorust_syntax::N;
    match src.kind(expr) {
        N::ExprParen => {
            let ch = src.children(expr);
            ch.first().and_then(|&c| try_std_init_expr(src, c))
        }
        N::ExprCall => {
            let ch = src.children(expr);
            if ch.is_empty() {
                return None;
            }
            let callee_text = node_slice(src, ch[0]).trim();
            let args = &ch[1..];
            if args.is_empty() {
                if callee_text.ends_with("String::new") || callee_text.ends_with("Vec::new") {
                    return Some(ConstVal::StdInit(StdInitKind::VecEmpty));
                }
                if callee_text.ends_with("BTreeMap::new") || callee_text.ends_with("BTreeSet::new") {
                    return Some(ConstVal::StdInit(StdInitKind::BTreeMapEmpty));
                }
                if callee_text.ends_with("Once::new") {
                    return Some(ConstVal::StdInit(StdInitKind::Once));
                }
                if callee_text.ends_with("OnceLock::new") {
                    return Some(ConstVal::StdInit(StdInitKind::OnceLock));
                }
                return None;
            }
            if args.len() == 1 {
                if callee_text.ends_with("Mutex::new") {
                    let inner = try_std_init_expr(src, args[0])?;
                    return Some(ConstVal::StdInit(StdInitKind::Mutex(Box::new(inner))));
                }
                if callee_text.ends_with("RwLock::new") {
                    let inner = try_std_init_expr(src, args[0])?;
                    return Some(ConstVal::StdInit(StdInitKind::RwLock(Box::new(inner))));
                }
            }
            None
        }
        N::ExprLit => {
            let raw = node_slice(src, expr).trim();
            if raw == "true" {
                return Some(ConstVal::Bool(true));
            }
            if raw == "false" {
                return Some(ConstVal::Bool(false));
            }
            if let Some(v) = crate::check::parse_int(raw) {
                return Some(ConstVal::Int(v));
            }
            None
        }
        N::ExprPath => {
            let raw = node_slice(src, expr).trim();
            if raw == "None" || raw.ends_with("::None") {
                return Some(ConstVal::Int(0));
            }
            None
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn ensure_lowered_for_const_eval(
    def: u32,
    world: &mut World,
    items: &crate::collect::Items,
    checked_map: &[Option<Typeck>],
    module: &mut Module,
    ctx: &mut Ctx,
    lower_scratch: &mut LowerScratch,
    pre_lowered: &mut FastSet<u32>,
    to_verify: &mut Vec<(FuncId, u32, u8)>,
    lowered: &mut usize,
    func_to_def: &FastMap<FuncId, u32>,
) -> bool {
    let Some(abi) = ctx.fns.get(&def).cloned() else {
        return false;
    };
    let fid = abi.func;
    if module.func(fid).body.is_some() {
        return true;
    }
    let Some(t) = checked_map.get(def as usize).and_then(|o| o.as_ref()) else {
        return false;
    };
    let Some(&file_idx) = items.def_file.get(&def) else {
        return false;
    };
    let src = items.files[file_idx as usize].src();
    let built = Lower::new(world, src, t, module, ctx).and_then(|l| l.lower_fn_with_scratch(lower_scratch));
    let Ok(body) = built else {
        module.funcs[fid].linkage = Linkage::Import;
        return false;
    };
    let mut callees: Vec<FuncId> = Vec::new();
    for inst in &body.insts {
        if let nanorust_ir::InstData::Call {
            callee: nanorust_ir::Callee::Direct(target),
            ..
        }
        | nanorust_ir::InstData::TailCall {
            callee: nanorust_ir::Callee::Direct(target),
            ..
        } = *inst
        {
            callees.push(target);
        }
    }
    module.funcs[fid].body = Some(body);
    pre_lowered.insert(def);
    to_verify.push((fid, def, 0));
    *lowered += 1;
    for target in callees {
        if module.func(target).body.is_none()
            && let Some(&cdef) = func_to_def.get(&target)
            && !ensure_lowered_for_const_eval(
                cdef,
                world,
                items,
                checked_map,
                module,
                ctx,
                lower_scratch,
                pre_lowered,
                to_verify,
                lowered,
                func_to_def,
            )
        {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn eval_missing_consts_and_statics(
    world: &mut World,
    items: &crate::collect::Items,
    checked_map: &[Option<Typeck>],
    module: &mut Module,
    ctx: &mut Ctx,
    lower_scratch: &mut LowerScratch,
    pre_lowered: &mut FastSet<u32>,
    to_verify: &mut Vec<(FuncId, u32, u8)>,
    lowered: &mut usize,
    local_defs_end: u32,
    reachable_consts: Option<&FastSet<u32>>,
) {
    use nanorust_syntax::N;
    let mut pending_const_fns = Vec::new();
    for def in 0..local_defs_end {
        if world.ext.def_src.contains_key(&def) || !matches!(world.kind(def), DefKind::Const | DefKind::AssocConst | DefKind::Static) {
            continue;
        }
        if let Some(rc) = reachable_consts
            && !rc.contains(&def)
        {
            continue;
        }
        if world.const_values.contains_key(&def) {
            continue;
        }
        let node = world.def_node[def as usize];
        if node == crate::world::NONE {
            continue;
        }
        let Some(&file_idx) = items.def_file.get(&def) else {
            continue;
        };
        let src = items.files[file_idx as usize].src();
        let ch = src.children(node);
        let Some(&init_expr) = ch.last() else {
            continue;
        };
        if let Some(val) = try_std_init_expr(&src, init_expr) {
            std::sync::Arc::make_mut(&mut world.const_values).insert(def, val);
            continue;
        }
        let owner = crate::collect::module_of(world, def);
        let mut pending = Vec::new();
        let calls = if src.kind(init_expr) == N::ExprStruct {
            src.children(init_expr)
                .into_iter()
                .filter(|&child| src.kind(child) == N::FieldInit && !crate::collect::cfg_off(&src, items.cfg_for(file_idx), child))
                .filter_map(|field| src.children(field).last().copied())
                .collect::<Vec<_>>()
        } else {
            vec![init_expr]
        };
        for expr in calls {
            if src.kind(expr) != N::ExprCall {
                continue;
            }
            let call_ch = src.children(expr);
            if let [callee] = *call_ch
                && src.kind(callee) == N::ExprPath
                && let Some(path) = src.first_child(callee)
                && let Some(fn_def) = crate::collect::resolve_const_path_def(world, items, owner, Ty::NONE, &src, path, false)
                && matches!(world.kind(fn_def), DefKind::Fn | DefKind::AssocFn)
                && checked_map.get(fn_def as usize).and_then(|o| o.as_ref()).is_some()
                && ctx.fns.contains_key(&fn_def)
                && is_const_fn(world, items, fn_def)
            {
                pending.push((expr, fn_def));
            }
        }
        if !pending.is_empty() {
            pending_const_fns.push((def, file_idx, owner, init_expr, pending));
        }
    }
    if pending_const_fns.is_empty() {
        return;
    }
    let mut func_to_def: FastMap<FuncId, u32> = FastMap::default();
    for (&d, abi) in &ctx.fns {
        func_to_def.insert(abi.func, d);
    }
    for (def, file_idx, owner, init_expr, pending) in pending_const_fns {
        let mut evaluated = Vec::new();
        for (expr, fn_def) in pending {
            let sig = world.def_ty[fn_def as usize];
            if sig.is_none() {
                continue;
            }
            let Some(&ty) = world.tys.args_of(sig).last() else { continue };

            if ty.is_none() {
                continue;
            }
            let Ok(lay_id) = crate::layout::layout(world, ty) else {
                continue;
            };
            let ret_size = world.layouts[lay_id as usize].size as usize;
            if ret_size == 0 || ret_size > (1 << 20) {
                continue;
            }
            if !ensure_lowered_for_const_eval(
                fn_def,
                world,
                items,
                checked_map,
                module,
                ctx,
                lower_scratch,
                pre_lowered,
                to_verify,
                lowered,
                &func_to_def,
            ) {
                continue;
            }
            let Some(abi) = ctx.fns.get(&fn_def).cloned() else {
                continue;
            };
            if let Some(raw) = eval_ir_const_fn(module, abi.func, abi.ret, ret_size, &[]) {
                let value = crate::world::ConstVal::RawBytes(raw);
                if expr == init_expr {
                    std::sync::Arc::make_mut(&mut world.const_values).insert(def, value);
                } else {
                    evaluated.push((expr, value));
                }
            }
        }
        if !evaluated.is_empty()
            && let Some(value) = crate::collect::eval_with_field_values(world, items, file_idx, owner, Ty::NONE, init_expr, 0, &evaluated)
        {
            std::sync::Arc::make_mut(&mut world.const_values).insert(def, value);
        }
    }
}

fn is_const_fn(world: &World, items: &Items, def: u32) -> bool {
    use nanorust_syntax::T;
    let Some(&file) = items.def_file.get(&def) else {
        return false;
    };
    let src = items.files[file as usize].src();
    let node = world.def_node[def as usize];
    node != NONE
        && (src.after_attrs(node)..src.hi(node))
            .take_while(|&t| src.tok(t) != T::KwFn)
            .any(|t| src.tok(t) == T::KwConst)
}

const CONST_EVAL_DATA_TAG: u64 = 1u64 << 60;
const CONST_EVAL_STACK_TAG: u64 = 2u64 << 60;
const CONST_EVAL_SRET_TAG: u64 = 3u64 << 60;
const CONST_EVAL_TAG_MASK: u64 = 0xF000_0000_0000_0000;

struct ConstEvalMem<'a> {
    module: &'a Module,
    sret: Vec<u8>,
    frames: Vec<Vec<Vec<u8>>>,
    steps: usize,
    poisoned_sret: bool,
}

impl<'a> ConstEvalMem<'a> {
    fn read_bytes(&self, addr: u64, out: &mut [u8]) -> Option<()> {
        let tag = addr & CONST_EVAL_TAG_MASK;
        let payload = addr & !CONST_EVAL_TAG_MASK;
        match tag {
            CONST_EVAL_SRET_TAG => {
                let off = payload as usize;
                let end = off.checked_add(out.len())?;
                if end > self.sret.len() {
                    return None;
                }
                out.copy_from_slice(&self.sret[off..end]);
                Some(())
            }
            CONST_EVAL_STACK_TAG => {
                let frame_idx = (payload >> 36) as usize;
                let slot_idx = ((payload >> 24) & 0xFFF) as usize;
                let off = (payload & 0x00FF_FFFF) as usize;
                let slot = self.frames.get(frame_idx)?.get(slot_idx)?;
                let end = off.checked_add(out.len())?;
                if end > slot.len() {
                    return None;
                }
                out.copy_from_slice(&slot[off..end]);
                Some(())
            }
            CONST_EVAL_DATA_TAG => {
                let data_id = self.module.resolve_data_alias(nanorust_ir::DataId::new((payload >> 32) as usize));
                let off = (payload & 0xFFFF_FFFF) as usize;
                let data = self.module.datas.get(data_id)?;
                match data.init.as_ref()? {
                    nanorust_ir::DataInit::Alias(_) => None,
                    nanorust_ir::DataInit::Zeros(n) => {
                        let end = off.checked_add(out.len())?;
                        if end > *n as usize {
                            return None;
                        }
                        out.fill(0);
                        Some(())
                    }
                    nanorust_ir::DataInit::Bytes { bytes, relocs } => {
                        let end = off.checked_add(out.len())?;
                        if end > bytes.len() {
                            return None;
                        }
                        out.copy_from_slice(&bytes[off..end]);
                        for r in relocs {
                            let roff = r.offset as usize;
                            if roff >= off && roff + 8 <= end {
                                if let nanorust_ir::SymbolRef::Data(target) = r.target {
                                    let base = CONST_EVAL_DATA_TAG | ((target.index() as u64) << 32);
                                    let ptr = base.wrapping_add(r.addend as u64);
                                    let rel = roff - off;
                                    out[rel..rel + 8].copy_from_slice(&ptr.to_le_bytes());
                                } else {
                                    return None;
                                }
                            }
                        }
                        Some(())
                    }
                }
            }
            _ => None,
        }
    }

    fn write_bytes(&mut self, addr: u64, bytes: &[u8]) -> Option<()> {
        let tag = addr & CONST_EVAL_TAG_MASK;
        let payload = addr & !CONST_EVAL_TAG_MASK;
        match tag {
            CONST_EVAL_SRET_TAG => {
                let off = payload as usize;
                let end = off.checked_add(bytes.len())?;
                if end > self.sret.len() {
                    return None;
                }
                if bytes.len() == 8 {
                    let v = u64::from_le_bytes(bytes.try_into().ok()?);
                    if (v & CONST_EVAL_TAG_MASK) != 0 {
                        self.poisoned_sret = true;
                    }
                }
                self.sret[off..end].copy_from_slice(bytes);
                Some(())
            }
            CONST_EVAL_STACK_TAG => {
                let frame_idx = (payload >> 36) as usize;
                let slot_idx = ((payload >> 24) & 0xFFF) as usize;
                let off = (payload & 0x00FF_FFFF) as usize;
                let slot = self.frames.get_mut(frame_idx)?.get_mut(slot_idx)?;
                let end = off.checked_add(bytes.len())?;
                if end > slot.len() {
                    return None;
                }
                slot[off..end].copy_from_slice(bytes);
                Some(())
            }
            _ => None,
        }
    }
}

fn eval_type_bits(ty: nanorust_ir::Type) -> u32 {
    match ty {
        nanorust_ir::Type::I8 => 8,
        nanorust_ir::Type::I16 => 16,
        nanorust_ir::Type::I32 | nanorust_ir::Type::F32 => 32,
        nanorust_ir::Type::I64 | nanorust_ir::Type::F64 | nanorust_ir::Type::Ptr => 64,
        nanorust_ir::Type::I128 => 128,
        _ => 64,
    }
}

fn eval_sign_extend(val: u128, bits: u32) -> i128 {
    let shift = 128 - bits;
    ((val << shift) as i128) >> shift
}

fn eval_ir_call(mem: &mut ConstEvalMem<'_>, func: FuncId, call_args: &[u128], depth: usize) -> Option<Vec<u128>> {
    use nanorust_ir::{BinaryOp, Callee, CastOp, InstData, IntCC, OverflowOp, Type, UnaryOp};
    if depth > 64 {
        return None;
    }
    let body = mem.module.funcs.get(func)?.body.as_ref()?;
    let frame_idx = mem.frames.len();
    let mut slots: Vec<Vec<u8>> = Vec::with_capacity(body.slots.len());
    for slot in &body.slots {
        if slot.size > (1 << 20) {
            return None;
        }
        slots.push(vec![0u8; slot.size as usize]);
    }
    mem.frames.push(slots);
    let mut vals = IndexVec::from_elem_n(0u128, body.values.len());
    let mut block = body.entry();
    {
        let entry_params = body.block_params(block);
        if entry_params.len() != call_args.len() {
            mem.frames.pop();
            return None;
        }
        for (&param_val, &v) in entry_params.iter().zip(call_args) {
            vals[param_val] = v;
        }
    }
    let mut out_ret: Option<Vec<u128>> = None;
    'blocks: loop {
        let bdata = &body.blocks[block];
        for &inst_id in &bdata.insts {
            mem.steps += 1;
            if mem.steps > 4_000_000 {
                break 'blocks;
            }
            let inst_data = body.insts[inst_id];
            let res_list = body.inst_results(inst_id);
            match inst_data {
                InstData::Iconst { ty, imm } => {
                    vals[res_list[0]] = imm & ty.mask();
                }
                InstData::Fconst { bits, .. } => {
                    vals[res_list[0]] = bits as u128;
                }
                InstData::Unary { op, arg } => {
                    let ty = body.value_type(arg);
                    let bits = eval_type_bits(ty);
                    let mask = ty.mask();
                    let a = vals[arg] & mask;
                    let r = match op {
                        UnaryOp::Ineg => a.wrapping_neg() & mask,
                        UnaryOp::Bnot => (!a) & mask,
                        UnaryOp::Clz => ((a << (128 - bits)).leading_zeros()) as u128,
                        UnaryOp::Ctz => {
                            if a == 0 {
                                bits as u128
                            } else {
                                a.trailing_zeros() as u128
                            }
                        }
                        UnaryOp::Popcnt => a.count_ones() as u128,
                        UnaryOp::Bswap => match bits {
                            16 => (a as u16).swap_bytes() as u128,
                            32 => (a as u32).swap_bytes() as u128,
                            64 => (a as u64).swap_bytes() as u128,
                            128 => a.swap_bytes(),
                            _ => a,
                        },
                        UnaryOp::Bitrev => a.reverse_bits() >> (128 - bits),
                        _ => break 'blocks,
                    };
                    vals[res_list[0]] = r;
                }
                InstData::Binary { op, args } => {
                    let ty = body.value_type(args[0]);
                    let bits = eval_type_bits(ty);
                    let mask = ty.mask();
                    let a = vals[args[0]] & mask;
                    let b = vals[args[1]] & mask;
                    let sh = (b as u32) & (bits - 1);
                    let r = match op {
                        BinaryOp::Iadd => a.wrapping_add(b) & mask,
                        BinaryOp::Isub => a.wrapping_sub(b) & mask,
                        BinaryOp::Imul => a.wrapping_mul(b) & mask,
                        BinaryOp::Udiv => {
                            if b == 0 {
                                break 'blocks;
                            }
                            (a / b) & mask
                        }
                        BinaryOp::Urem => {
                            if b == 0 {
                                break 'blocks;
                            }
                            (a % b) & mask
                        }
                        BinaryOp::Sdiv => {
                            let sa = eval_sign_extend(a, bits);
                            let sb = eval_sign_extend(b, bits);
                            if sb == 0 {
                                break 'blocks;
                            }
                            (sa.wrapping_div(sb) as u128) & mask
                        }
                        BinaryOp::Srem => {
                            let sa = eval_sign_extend(a, bits);
                            let sb = eval_sign_extend(b, bits);
                            if sb == 0 {
                                break 'blocks;
                            }
                            (sa.wrapping_rem(sb) as u128) & mask
                        }
                        BinaryOp::Band => (a & b) & mask,
                        BinaryOp::Bor => (a | b) & mask,
                        BinaryOp::Bxor => (a ^ b) & mask,
                        BinaryOp::Ishl => (a << sh) & mask,
                        BinaryOp::Ushr => (a >> sh) & mask,
                        BinaryOp::Sshr => ((eval_sign_extend(a, bits) >> sh) as u128) & mask,
                        BinaryOp::Rotl => ((a << sh) | (a >> ((bits - sh) & (bits - 1)))) & mask,
                        BinaryOp::Rotr => ((a >> sh) | (a << ((bits - sh) & (bits - 1)))) & mask,
                        _ => break 'blocks,
                    };
                    vals[res_list[0]] = r;
                }
                InstData::Overflow { op, args } => {
                    let ty = body.value_type(args[0]);
                    let bits = eval_type_bits(ty);
                    let mask = ty.mask();
                    let a = vals[args[0]] & mask;
                    let b = vals[args[1]] & mask;
                    let (r, ov) = match op {
                        OverflowOp::Uadd => {
                            let sum = a.wrapping_add(b) & mask;
                            let ov = if bits == 128 { a.overflowing_add(b).1 } else { a + b > mask };
                            (sum, ov)
                        }
                        OverflowOp::Usub => (a.wrapping_sub(b) & mask, a < b),
                        OverflowOp::Umul => {
                            if bits == 128 {
                                a.overflowing_mul(b)
                            } else {
                                let p = a.wrapping_mul(b);
                                (p & mask, p > mask)
                            }
                        }
                        OverflowOp::Sadd => {
                            let sa = eval_sign_extend(a, bits);
                            let sb = eval_sign_extend(b, bits);
                            let sum = sa.wrapping_add(sb);
                            let min = -(1i128 << (bits - 1));
                            let max = (1i128 << (bits - 1)) - 1;
                            let ov = if bits == 128 {
                                sa.overflowing_add(sb).1
                            } else {
                                sum < min || sum > max
                            };
                            ((sum as u128) & mask, ov)
                        }
                        OverflowOp::Ssub => {
                            let sa = eval_sign_extend(a, bits);
                            let sb = eval_sign_extend(b, bits);
                            let diff = sa.wrapping_sub(sb);
                            let min = -(1i128 << (bits - 1));
                            let max = (1i128 << (bits - 1)) - 1;
                            let ov = if bits == 128 {
                                sa.overflowing_sub(sb).1
                            } else {
                                diff < min || diff > max
                            };
                            ((diff as u128) & mask, ov)
                        }
                        OverflowOp::Smul => {
                            let sa = eval_sign_extend(a, bits);
                            let sb = eval_sign_extend(b, bits);
                            if bits == 128 {
                                let (p, ov) = sa.overflowing_mul(sb);
                                (p as u128, ov)
                            } else {
                                let p = sa.wrapping_mul(sb);
                                let min = -(1i128 << (bits - 1));
                                let max = (1i128 << (bits - 1)) - 1;
                                ((p as u128) & mask, p < min || p > max)
                            }
                        }
                    };
                    vals[res_list[0]] = r;
                    if res_list.len() > 1 {
                        vals[res_list[1]] = u128::from(ov);
                    }
                }
                InstData::Icmp { cond, args } => {
                    let ty = body.value_type(args[0]);
                    let bits = eval_type_bits(ty);
                    let mask = ty.mask();
                    let a = vals[args[0]] & mask;
                    let b = vals[args[1]] & mask;
                    let sa = eval_sign_extend(a, bits);
                    let sb = eval_sign_extend(b, bits);
                    let ok = match cond {
                        IntCC::Eq => a == b,
                        IntCC::Ne => a != b,
                        IntCC::Ult => a < b,
                        IntCC::Ule => a <= b,
                        IntCC::Ugt => a > b,
                        IntCC::Uge => a >= b,
                        IntCC::Slt => sa < sb,
                        IntCC::Sle => sa <= sb,
                        IntCC::Sgt => sa > sb,
                        IntCC::Sge => sa >= sb,
                    };
                    vals[res_list[0]] = u128::from(ok);
                }
                InstData::Select { args } => {
                    let c = vals[args[0]] != 0;
                    vals[res_list[0]] = if c { vals[args[1]] } else { vals[args[2]] };
                }
                InstData::Cast { op, to, arg } => {
                    let from_ty = body.value_type(arg);
                    let from_bits = eval_type_bits(from_ty);
                    let a = vals[arg] & from_ty.mask();
                    let r = match op {
                        CastOp::Zext | CastOp::Trunc | CastOp::Bitcast => a & to.mask(),
                        CastOp::Sext => (eval_sign_extend(a, from_bits) as u128) & to.mask(),
                        _ => break 'blocks,
                    };
                    vals[res_list[0]] = r;
                }
                InstData::Load { ty, offset, addr, .. } => {
                    let base = vals[addr] as u64;
                    let ea = base.wrapping_add(offset as i64 as u64);
                    let sz = ty.bytes() as usize;
                    let mut buf = [0u8; 16];
                    if sz == 0 || sz > 16 || mem.read_bytes(ea, &mut buf[..sz]).is_none() {
                        break 'blocks;
                    }
                    vals[res_list[0]] = u128::from_le_bytes(buf) & ty.mask();
                }
                InstData::Store { offset, args, .. } => {
                    let vty = body.value_type(args[0]);
                    let sz = vty.bytes() as usize;
                    let val = vals[args[0]];
                    let base = vals[args[1]] as u64;
                    let ea = base.wrapping_add(offset as i64 as u64);
                    let le = val.to_le_bytes();
                    if sz == 0 || sz > 16 || mem.write_bytes(ea, &le[..sz]).is_none() {
                        break 'blocks;
                    }
                }
                InstData::StackAddr { slot, offset } => {
                    let base = CONST_EVAL_STACK_TAG | ((frame_idx as u64) << 36) | ((slot.index() as u64) << 24);
                    vals[res_list[0]] = base.wrapping_add(offset as i64 as u64) as u128;
                }
                InstData::DataAddr { data, offset } => {
                    let base = CONST_EVAL_DATA_TAG | ((data.index() as u64) << 32);
                    vals[res_list[0]] = base.wrapping_add(offset as i64 as u64) as u128;
                }
                InstData::Memcpy { args } | InstData::Memmove { args } => {
                    let dst = vals[args[0]] as u64;
                    let src_addr = vals[args[1]] as u64;
                    let len = vals[args[2]] as usize;
                    if len > (1 << 20) {
                        break 'blocks;
                    }
                    let mut tmp = vec![0u8; len];
                    if mem.read_bytes(src_addr, &mut tmp).is_none() || mem.write_bytes(dst, &tmp).is_none() {
                        break 'blocks;
                    }
                }
                InstData::Memset { args } => {
                    let dst = vals[args[0]] as u64;
                    let byte = vals[args[1]] as u8;
                    let len = vals[args[2]] as usize;
                    if len > (1 << 20) {
                        break 'blocks;
                    }
                    let tmp = vec![byte; len];
                    if mem.write_bytes(dst, &tmp).is_none() {
                        break 'blocks;
                    }
                }
                InstData::Call { callee, args } => {
                    let Callee::Direct(target) = callee else {
                        break 'blocks;
                    };
                    let cargs: Vec<u128> = body.list(args).iter().map(|v| vals[*v]).collect();
                    let Some(rets) = eval_ir_call(mem, target, &cargs, depth + 1) else {
                        break 'blocks;
                    };
                    for (&rv, &r) in res_list.iter().zip(&rets) {
                        vals[rv] = r;
                    }
                }
                InstData::Jump { dest } => {
                    let target = body.block_call(dest).block;
                    let next_params: Vec<u128> = body.block_call_args(dest).iter().map(|v| vals[*v]).collect();
                    for (&pv, v) in body.block_params(target).iter().zip(next_params) {
                        vals[pv] = v;
                    }
                    block = target;
                    continue 'blocks;
                }
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    let chosen = if vals[cond] != 0 { then_dest } else { else_dest };
                    let target = body.block_call(chosen).block;
                    let next_params: Vec<u128> = body.block_call_args(chosen).iter().map(|v| vals[*v]).collect();
                    for (&pv, v) in body.block_params(target).iter().zip(next_params) {
                        vals[pv] = v;
                    }
                    block = target;
                    continue 'blocks;
                }
                InstData::Switch { arg, table } => {
                    let jt = &body.jump_tables[table];
                    let key = vals[arg];
                    let chosen = jt.cases.iter().find(|(k, _)| *k == key).map(|(_, bc)| *bc).unwrap_or(jt.default);
                    let target = body.block_call(chosen).block;
                    let next_params: Vec<u128> = body.block_call_args(chosen).iter().map(|v| vals[*v]).collect();
                    for (&pv, v) in body.block_params(target).iter().zip(next_params) {
                        vals[pv] = v;
                    }
                    block = target;
                    continue 'blocks;
                }
                InstData::Return { args } => {
                    let rets: Vec<u128> = body.list(args).iter().map(|v| vals[*v]).collect();
                    out_ret = Some(rets);
                    break 'blocks;
                }
                _ => {
                    let _ = Type::I64;
                    break 'blocks;
                }
            }
        }
        break;
    }
    mem.frames.pop();
    out_ret
}

pub fn export_const_ir(
    builder: &mut ExportBuilder,
    module: &Module,
    world: &World,
    items: &Items,
    defs: &[u32],
    concrete: &[(usize, String, u32)],
) {
    let mut roots = Vec::new();
    let mut entries = Vec::new();
    for (def, name, _) in concrete {
        if is_const_fn(world, items, *def as u32) {
            roots.push(name.clone());
            entries.extend([defs[*def], builder.str(name)]);
        }
    }
    if roots.is_empty() {
        return;
    }
    let mut subset = module.clone();
    nanorust_ir::internalize_and_prune(&mut subset, &|_| false, &roots);
    let bytes = nanorust_ir::encode_module(&subset);
    let alloc = export_global_bytes(builder, &bytes, 1);
    let list = builder.list(&entries);
    while builder.rows(ExportSection::Meta) < schema::META_CONST_IR {
        let empty = builder.list(&[]);
        builder.push_u128(ExportSection::Meta, u128::from(empty));
    }
    builder.push_u128(ExportSection::Meta, u128::from(list) | (u128::from(alloc) << 32));
}

fn decode_const_bytes(world: &mut World, ty: Ty, raw: &[u8], depth: u32) -> Option<crate::world::ConstVal> {
    use crate::world::ConstVal;
    if depth > 32 {
        return None;
    }
    let id = crate::layout::layout(world, ty).ok()?;
    let lay = world.layouts.get(id as usize)?.clone();
    let bytes = raw.get(..lay.size as usize)?;
    match world.tys.kind(ty) {
        kind if kind.is_int() => {
            let mut le = [0; 16];
            le.get_mut(..bytes.len())?.copy_from_slice(bytes);
            Some(ConstVal::Int(u128::from_le_bytes(le)))
        }
        K::Bool if bytes.first()? <= &1 => Some(ConstVal::Bool(bytes[0] != 0)),
        K::Array => {
            let elem = world.tys.inner(ty);
            let len = world.tys.b(ty) as usize;
            let elem_lay = crate::layout::layout(world, elem).ok()?;
            let stride = world.layouts.get(elem_lay as usize)?.size as usize;
            if stride == 0 || len > 65536 {
                return None;
            }
            let values = bytes
                .chunks_exact(stride)
                .map(|chunk| decode_const_bytes(world, elem, chunk, depth + 1))
                .collect::<Option<Vec<_>>>()?;
            (values.len() == len).then_some(ConstVal::Array(values))
        }
        K::Adt if world.kind(world.tys.a(ty)) == DefKind::Struct => {
            let def = world.tys.a(ty);
            world.load_adt(def);
            let args = world.tys.args_small(ty);
            let fields = world.def_fields[def as usize].clone();
            let mut values = Vec::with_capacity(fields.len());
            for (i, field) in fields.iter().enumerate() {
                let field_ty = world.subst_ty(field.ty, &args);
                let field_ty = world.normalize_deep(field_ty);
                let start = *lay.offsets.get(i)? as usize;
                values.push(decode_const_bytes(world, field_ty, bytes.get(start..)?, depth + 1)?);
            }
            Some(ConstVal::Struct(def, values))
        }
        _ => None,
    }
}

pub(crate) fn eval_imported_const_fn(world: &mut World, def: u32, args: &[crate::world::ConstVal]) -> Option<crate::world::ConstVal> {
    use crate::world::ConstVal;
    let &(record, row) = world.ext.def_src.get(&def)?;
    let rec = world.ext.recs[record as usize];
    let meta = rec.meta(schema::META_CONST_IR)?;
    let list = meta as u32;
    let ga = (meta >> 32) as usize;
    if list as usize >= rec.rows(ExportSection::ListStart).saturating_sub(1) || ga >= rec.rows(ExportSection::GaA) {
        return None;
    }
    let mut entries = rec.list(list);
    let name = loop {
        let key = entries.next()?;
        let sym = entries.next()?;
        if key == row && (sym as usize) < rec.rows(ExportSection::StrEnd) {
            break rec.str(sym);
        }
    };
    let alloc = rec.u32(ExportSection::GaA, ga) as usize;
    if alloc >= rec.rows(ExportSection::AllocAlign) {
        return None;
    }
    let bytes = rec
        .section_bytes(ExportSection::AllocBytes)
        .get(rec.csr(ExportSection::AllocByteStart, alloc))?;
    let sig = world.ext_def_ty(def);
    if sig.is_none() || world.tys.kind(sig) != K::FnPtr || world.tys.has_param(sig) {
        return None;
    }
    let tys = world.tys.args_small(sig);
    let (&ret, params) = tys.split_last()?;
    if params.len() != args.len() {
        return None;
    }
    let (_, _, pass) = fn_abi(world, sig).ok()?;
    let id = crate::layout::layout(world, ret).ok()?;
    let size = world.layouts.get(id as usize)?.size as usize;
    if size == 0 || size > 1 << 20 {
        return None;
    }
    let mut module = nanorust_ir::decode_module(bytes).ok()?;
    nanorust_ir::verify_module(&module).ok()?;
    let func = module.func_by_name(name)?;
    let mut values = Vec::new();
    for (&ty, arg) in params.iter().zip(args) {
        match arg {
            ConstVal::Int(n) if world.tys.kind(ty).is_int() => values.push(*n),
            ConstVal::Bool(b) if ty == Tys::BOOL => values.push(u128::from(*b)),
            ConstVal::Str(s) if world.tys.kind(ty) == K::Ref && world.tys.inner(ty) == Tys::STR => {
                let data = module.declare_data(nanorust_ir::Data {
                    name: format!("__ctfe_arg_{}", values.len()),
                    linkage: Linkage::Local,
                    visibility: Visibility::Default,
                    align: 1,
                    mutable: false,
                    tls: false,
                    section: None,
                    init: Some(DataInit::Bytes {
                        bytes: s.as_bytes().to_vec(),
                        relocs: Vec::new(),
                    }),
                });
                values.push(u128::from(CONST_EVAL_DATA_TAG | ((data.index() as u64) << 32)));
                values.push(s.len() as u128);
            }
            _ => return None,
        }
    }
    let raw = eval_ir_const_fn(&module, func, pass, size, &values)?;
    decode_const_bytes(world, ret, &raw, 0)
}

fn eval_ir_const_fn(module: &Module, func: FuncId, ret_pass: crate::world::Pass, ret_size: usize, args: &[u128]) -> Option<Vec<u8>> {
    let mut mem = ConstEvalMem {
        module,
        sret: vec![0u8; ret_size],
        frames: Vec::new(),
        steps: 0,
        poisoned_sret: false,
    };
    let sig = &module.funcs.get(func)?.sig;
    match ret_pass {
        crate::world::Pass::Indirect => {
            if sig.params.len() != args.len() + 1 {
                return None;
            }
            let mut indirect = vec![CONST_EVAL_SRET_TAG as u128];
            indirect.extend_from_slice(args);
            eval_ir_call(&mut mem, func, &indirect, 0)?;
            if mem.poisoned_sret {
                return None;
            }
            Some(mem.sret)
        }
        crate::world::Pass::Direct => {
            if sig.params.len() != args.len() {
                return None;
            }
            let rets = eval_ir_call(&mut mem, func, args, 0)?;
            let v = *rets.first()?;
            if ret_size > 16 {
                return None;
            }
            let le = v.to_le_bytes();
            Some(le[..ret_size].to_vec())
        }
        crate::world::Pass::Pair => {
            if sig.params.len() != args.len() {
                return None;
            }
            let rets = eval_ir_call(&mut mem, func, args, 0)?;
            if rets.len() < 2 || ret_size > 16 {
                return None;
            }
            let mut out = vec![0u8; ret_size];
            let a = rets[0].to_le_bytes();
            let b = rets[1].to_le_bytes();
            let first = sig.returns.first()?.ty.bytes() as usize;
            let second = sig.returns.get(1)?.ty.bytes() as usize;
            let offset = first.next_multiple_of(second);
            out.get_mut(..first)?.copy_from_slice(&a[..first]);
            out.get_mut(offset..offset + second)?.copy_from_slice(&b[..second]);
            Some(out)
        }
        _ => None,
    }
}

fn rec_has_valid_layouts(rec: &nanorust_export::Record<'_>) -> bool {
    let n = rec.rows(ExportSection::LayTy);
    if n == 0 {
        return false;
    }
    for row in 0..n {
        let repr = rec.u8(ExportSection::LayRepr, row) & 0x7f;
        let size = rec.u64(ExportSection::LaySize, row);
        let align_pow = rec.u8(ExportSection::LayAlign, row);
        if repr == schema::REPR_MEMORY && size > 0 {
            return false;
        }
        if matches!(repr, schema::REPR_SCALAR | schema::REPR_SCALAR_PAIR) && align_pow >= 8 {
            return false;
        }
    }
    true
}

type SourceExpandKey = (usize, usize, u64, bool, usize);

static EXPANDED_SOURCES: std::sync::OnceLock<std::sync::Mutex<FastSet<SourceExpandKey>>> = std::sync::OnceLock::new();

fn expanded_sources() -> &'static std::sync::Mutex<FastSet<SourceExpandKey>> {
    EXPANDED_SOURCES.get_or_init(|| std::sync::Mutex::new(FastSet::default()))
}

fn source_expand_key(source: &str, overflow_checks: bool, cfg_len: usize) -> SourceExpandKey {
    let bytes = source.as_bytes();
    let sample_len = bytes.len().min(64);
    let h = fast_bytes_hash(&bytes[..sample_len]) ^ fast_bytes_hash(&bytes[bytes.len().saturating_sub(64)..]);
    (bytes.as_ptr() as usize, bytes.len(), h, overflow_checks, cfg_len)
}

pub(crate) fn mark_source_expanded(source: &str, overflow_checks: bool, cfg_len: usize) {
    let key = source_expand_key(source, overflow_checks, cfg_len);
    if let Ok(mut set) = expanded_sources().lock() {
        if set.len() > 4096 {
            set.clear();
        }
        set.insert(key);
    }
}

fn has_source_expanded(source: &str, overflow_checks: bool, cfg_len: usize) -> bool {
    let key = source_expand_key(source, overflow_checks, cfg_len);
    if let Ok(set) = expanded_sources().lock() {
        set.contains(&key)
    } else {
        false
    }
}

pub(crate) fn take_source_expanded(source: &str, overflow_checks: bool, cfg_len: usize) -> bool {
    let key = source_expand_key(source, overflow_checks, cfg_len);
    if let Ok(mut set) = expanded_sources().lock() {
        set.remove(&key)
    } else {
        false
    }
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn stable_def_hash(crate_name: &str, path: &str, kind: u8, def: u32) -> u128 {
    let stable_crate_id = fnv1a_64(crate_name.as_bytes());
    let mut lo = 0xcbf2_9ce4_8422_2325u64;
    for &b in path.as_bytes() {
        lo = (lo ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    lo = (lo ^ kind as u64).wrapping_mul(0x0000_0100_0000_01b3);
    lo = (lo ^ def as u64).wrapping_mul(0x0000_0100_0000_01b3);
    ((stable_crate_id as u128) << 64) | (lo as u128)
}

fn map_export_def_kind(kind: DefKind) -> schema::DefKind {
    match kind {
        DefKind::Crate | DefKind::Mod => schema::DefKind::Mod,
        DefKind::Fn => schema::DefKind::Fn,
        DefKind::AssocFn => schema::DefKind::AssocFn,
        DefKind::Struct => schema::DefKind::Struct,
        DefKind::Enum => schema::DefKind::Enum,
        DefKind::Union => schema::DefKind::Union,
        DefKind::Variant => schema::DefKind::Variant,
        DefKind::Const => schema::DefKind::Const,
        DefKind::AssocConst => schema::DefKind::AssocConst,
        DefKind::Static => schema::DefKind::Static,
        DefKind::Trait => schema::DefKind::Trait,
        DefKind::Impl => schema::DefKind::Impl,
        DefKind::TyAlias => schema::DefKind::TyAlias,
        DefKind::AssocTy => schema::DefKind::AssocTy,
        DefKind::Use => schema::DefKind::Use,
        DefKind::Macro => schema::DefKind::Macro,
        DefKind::Foreign => schema::DefKind::ForeignTy,
        DefKind::Opaque => schema::DefKind::OpaqueTy,
    }
}

fn export_pass_mode(pass: Pass) -> u8 {
    match pass {
        Pass::Ignore => schema::PASS_IGNORE,
        Pass::Direct => schema::PASS_DIRECT,
        Pass::Pair => schema::PASS_PAIR,
        Pass::Cast => schema::PASS_CAST,
        Pass::Indirect => schema::PASS_INDIRECT,
        Pass::IndirectOnStack => schema::PASS_INDIRECT_ON_STACK,
        Pass::Unsupported => schema::PASS_INDIRECT,
    }
}

fn format_nrx_param(param: &nanorust_ir::AbiParam) -> String {
    let ty = param.ty.name();
    match param.kind {
        nanorust_ir::ParamKind::Plain => ty.to_string(),
        nanorust_ir::ParamKind::Zext => format!("{ty} zext"),
        nanorust_ir::ParamKind::Sext => format!("{ty} sext"),
        nanorust_ir::ParamKind::Sret => format!("{ty} sret"),
        nanorust_ir::ParamKind::NoAlias { bytes: 0 } => format!("{ty} noalias"),
        nanorust_ir::ParamKind::NoAlias { bytes } => format!("{ty} noalias({bytes})"),
        nanorust_ir::ParamKind::ByVal { size, align } => format!("{ty} byval({size}, {align})"),
        nanorust_ir::ParamKind::Vector => format!("{ty} vector"),
    }
}

fn format_nrx_sig(sig: &Signature) -> String {
    let mut params: Vec<String> = sig.params.iter().map(format_nrx_param).collect();
    if sig.variadic.is_some() {
        params.push("...".to_string());
    }
    let rets: Vec<String> = sig.returns.iter().map(format_nrx_param).collect();
    format!("{} ({}) -> ({})", sig.call_conv.name(), params.join(", "), rets.join(", "))
}

fn export_simple_key(world: &World, ty: Ty, def_hashes: &[u128]) -> u128 {
    let tag = |code: u128, extra: u128| schema::SIMPLE_TAG | (code << 64) | extra;
    let int_code = |k: K| -> u128 {
        match k {
            K::Isize | K::Usize => 0,
            K::I8 | K::U8 => 1,
            K::I16 | K::U16 => 2,
            K::I32 | K::U32 => 3,
            K::I64 | K::U64 => 4,
            K::I128 | K::U128 => 5,
            _ => 0,
        }
    };
    match world.tys.kind(ty) {
        K::Adt => {
            let d = world.tys.a(ty) as usize;
            def_hashes.get(d).copied().unwrap_or(0)
        }
        K::Bool => tag(1, 0),
        K::Char => tag(2, 0),
        k if k.is_signed() => tag(3, int_code(k)),
        k if k.is_int() => tag(4, int_code(k)),
        K::F32 => tag(5, 1),
        K::F64 => tag(5, 2),
        K::Str => tag(6, 0),
        K::Array | K::ArrayConst => tag(7, 0),
        K::Slice => tag(9, 0),
        K::Ptr => tag(10, 0),
        K::PtrMut => tag(10, 1),
        K::Ref => tag(11, 0),
        K::RefMut => tag(11, 1),
        K::FnPtr => tag(12, world.tys.args_of(ty).len() as u128),
        K::Dyn => {
            let dyn_id = world.tys.a(ty);
            let principal = world.dyn_preds_of(dyn_id).and_then(|preds| {
                preds.iter().find_map(|(pkind, pdef_hash, _, _)| {
                    if *pkind != 0 {
                        return None;
                    }
                    let resolved = world.ext.def_of_hash.get(pdef_hash).copied().or_else(|| {
                        if *pdef_hash < (def_hashes.len() as u128) {
                            let d = *pdef_hash as u32;
                            if world.kind(d) == DefKind::Trait {
                                return Some(d);
                            }
                        }
                        None
                    })?;
                    if matches!(
                        world.name(resolved),
                        "Send" | "Sync" | "Unpin" | "Freeze" | "UnwindSafe" | "RefUnwindSafe"
                    ) {
                        return None;
                    }
                    def_hashes.get(resolved as usize).copied()
                })
            });
            match principal {
                Some(h) => tag(14, h as u64 as u128),
                None => tag(15, 0),
            }
        }
        K::Never => tag(16, 0),
        K::Tuple => tag(17, world.tys.args_of(ty).len() as u128),
        _ => 0,
    }
}

fn export_global_bytes(builder: &mut ExportBuilder, bytes: &[u8], align: u32) -> u32 {
    let alloc_row = builder.rows(ExportSection::AllocAlign);
    builder.push_u8(ExportSection::AllocAlign, align.max(1).trailing_zeros() as u8);
    builder.push_u8(ExportSection::AllocFlags, 0);
    builder.open(ExportSection::AllocByteStart);
    builder.push_bytes(ExportSection::AllocBytes, bytes);
    builder.open(ExportSection::AllocProvStart);
    let ga_row = builder.rows(ExportSection::GaKind);
    builder.push_u8(ExportSection::GaKind, schema::GA_MEMORY);
    builder.push_u32(ExportSection::GaA, alloc_row);
    builder.push_u32(ExportSection::GaB, 0);
    builder.push_u32(ExportSection::GaC, 0);
    ga_row
}

fn export_const_val(world: &mut World, builder: &mut ExportBuilder, ety: u32, ty: Ty, val: &crate::world::ConstVal) -> Option<u32> {
    use crate::world::ConstVal;
    let mc_row = builder.rows(ExportSection::McKind);
    match val {
        ConstVal::Int(v) => {
            builder.push_u8(ExportSection::McKind, schema::MC_INT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, 0);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, *v);
            Some(mc_row)
        }
        ConstVal::Bool(b) => {
            builder.push_u8(ExportSection::McKind, schema::MC_INT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, 0);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, u128::from(*b));
            Some(mc_row)
        }
        ConstVal::Char(c) => {
            builder.push_u8(ExportSection::McKind, schema::MC_INT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, 0);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, u128::from(*c));
            Some(mc_row)
        }
        ConstVal::Float(bits) => {
            let v = if world.tys.kind(ty) == K::F32 {
                (f64::from_bits(*bits) as f32).to_bits() as u128
            } else {
                *bits as u128
            };
            builder.push_u8(ExportSection::McKind, schema::MC_INT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, 0);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, v);
            Some(mc_row)
        }
        ConstVal::Str(s) => {
            let ga = export_global_bytes(builder, s.as_bytes(), 1);
            builder.push_u8(ExportSection::McKind, schema::MC_SLICE);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, ga);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, s.len() as u128);
            Some(mc_row)
        }
        ConstVal::Bytes(b) => {
            let ga = export_global_bytes(builder, b, 1);
            let is_slice = world.tys.kind(ty) == K::Ref && world.tys.kind(world.tys.inner(ty)) == K::Slice;
            if is_slice {
                builder.push_u8(ExportSection::McKind, schema::MC_SLICE);
                builder.push_u32(ExportSection::McTy, ety);
                builder.push_u32(ExportSection::McA, ga);
                builder.push_u32(ExportSection::McB, 0);
                builder.push_u128(ExportSection::McValue, b.len() as u128);
            } else {
                builder.push_u8(ExportSection::McKind, schema::MC_PTR);
                builder.push_u32(ExportSection::McTy, ety);
                builder.push_u32(ExportSection::McA, ga);
                builder.push_u32(ExportSection::McB, 0);
                builder.push_u128(ExportSection::McValue, 0);
            }
            Some(mc_row)
        }
        ConstVal::RawBytes(raw) => {
            let align = crate::layout::layout(world, ty)
                .ok()
                .map(|id| world.layouts[id as usize].align)
                .unwrap_or(1);
            let ga = export_global_bytes(builder, raw, align);
            builder.push_u8(ExportSection::McKind, schema::MC_INDIRECT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, ga);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, 0);
            Some(mc_row)
        }
        ConstVal::Struct(..) | ConstVal::Tuple(..) | ConstVal::Array(..) => {
            let lid = crate::layout::layout(world, ty).ok()?;
            let size = world.layouts[lid as usize].size as usize;
            let align = world.layouts[lid as usize].align;
            if size == 0 {
                builder.push_u8(ExportSection::McKind, schema::MC_ZERO_SIZED);
                builder.push_u32(ExportSection::McTy, ety);
                builder.push_u32(ExportSection::McA, 0);
                builder.push_u32(ExportSection::McB, 0);
                builder.push_u128(ExportSection::McValue, 0);
                return Some(mc_row);
            }
            let mut buf = vec![0u8; size];
            if !serialize_const_val_bytes(world, val, ty, &mut buf, 0) {
                return None;
            }
            let ga = export_global_bytes(builder, &buf, align);
            builder.push_u8(ExportSection::McKind, schema::MC_INDIRECT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, ga);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, 0);
            Some(mc_row)
        }
        _ => None,
    }
}

fn serialize_const_val_bytes(world: &mut World, val: &crate::world::ConstVal, ty: Ty, buf: &mut [u8], base_off: usize) -> bool {
    use crate::world::ConstVal;
    let ty = world.normalize_deep(ty);
    let kind = world.tys.kind(ty);
    if kind == K::Adt {
        let adt = world.tys.a(ty);
        let name = world.name(adt);
        if matches!(name, "UnsafeCell" | "Cell" | "ManuallyDrop" | "MaybeUninit")
            && !world.tys.args_of(ty).is_empty()
            && !matches!(val, ConstVal::Struct(d, _) if *d == adt)
        {
            let inner = world.tys.arg(ty, 0);
            return serialize_const_val_bytes(world, val, inner, buf, base_off);
        }
    }
    let Ok(lid) = crate::layout::layout(world, ty) else {
        return false;
    };
    let lay = world.layouts[lid as usize].clone();
    let size = lay.size as usize;
    if base_off + size > buf.len() {
        return false;
    }
    if size == 0 {
        return true;
    }
    match val {
        ConstVal::Int(v) => {
            let le = v.to_le_bytes();
            let take = size.min(16);
            buf[base_off..base_off + take].copy_from_slice(&le[..take]);
            true
        }
        ConstVal::Bool(b) => {
            buf[base_off] = u8::from(*b);
            true
        }
        ConstVal::Char(c) if size == 4 => {
            buf[base_off..base_off + 4].copy_from_slice(&c.to_le_bytes());
            true
        }
        ConstVal::Float(bits) => {
            if kind == K::F32 && size == 4 {
                buf[base_off..base_off + 4].copy_from_slice(&(f64::from_bits(*bits) as f32).to_bits().to_le_bytes());
                true
            } else if size == 8 {
                buf[base_off..base_off + 8].copy_from_slice(&bits.to_le_bytes());
                true
            } else {
                false
            }
        }
        ConstVal::RawBytes(raw) if raw.len() == size => {
            buf[base_off..base_off + size].copy_from_slice(raw);
            true
        }
        ConstVal::Array(elems) => {
            if kind != K::Array || elems.len() != world.tys.b(ty) as usize {
                return false;
            }
            let elem_ty = world.tys.inner(ty);
            let Ok(elid) = crate::layout::layout(world, elem_ty) else {
                return false;
            };
            let stride = world.layouts[elid as usize].size as usize;
            for (i, elem) in elems.iter().enumerate() {
                if !serialize_const_val_bytes(world, elem, elem_ty, buf, base_off + i * stride) {
                    return false;
                }
            }
            true
        }
        ConstVal::Tuple(elems) => {
            if kind != K::Tuple {
                return false;
            }
            let elem_tys = world.tys.args_small(ty);
            if elems.len() != elem_tys.len() || lay.offsets.len() < elems.len() {
                return false;
            }
            for (i, (elem, elem_ty)) in elems.iter().zip(elem_tys).enumerate() {
                if !serialize_const_val_bytes(world, elem, elem_ty, buf, base_off + lay.offsets[i] as usize) {
                    return false;
                }
            }
            true
        }
        ConstVal::Struct(def, fields) => {
            if kind != K::Adt {
                return false;
            }
            let adt = world.tys.a(ty);
            world.load_adt(adt);
            let adt_args = world.tys.args_of(ty).to_vec();
            let variant = if world.kind(*def) == DefKind::Variant { *def } else { NONE };
            let (field_defs, offsets) = if variant != NONE {
                let Some(&vid) = lay.variants.iter().find(|&&id| world.layouts[id as usize].variant == variant) else {
                    return false;
                };
                (
                    world.def_fields[variant as usize].clone(),
                    world.layouts[vid as usize].offsets.clone(),
                )
            } else {
                (world.def_fields[adt as usize].clone(), lay.offsets.clone())
            };
            if fields.len() != field_defs.len() || offsets.len() < fields.len() {
                return false;
            }
            for (i, (fval, fdef)) in fields.iter().zip(field_defs).enumerate() {
                let fty = if adt_args.is_empty() {
                    fdef.ty
                } else {
                    world.subst_ty(fdef.ty, &adt_args)
                };
                if !serialize_const_val_bytes(world, fval, fty, buf, base_off + offsets[i] as usize) {
                    return false;
                }
            }
            if variant != NONE
                && let Some((tag, tag_offset, encoding)) = lay.tag
            {
                let index = world.def_variants[adt as usize].iter().position(|&v| v == variant).unwrap_or(0) as u32;
                let tag_val = match encoding {
                    Encoding::Direct => Some(world.def_discr[variant as usize]),
                    Encoding::Niche {
                        untagged,
                        lo,
                        hi: _,
                        start,
                    } => {
                        if index == untagged {
                            None
                        } else {
                            Some(start.wrapping_add((index - lo) as u128))
                        }
                    }
                };
                if let Some(tv) = tag_val {
                    let sz = tag.prim.bytes() as usize;
                    let t_off = base_off + tag_offset as usize;
                    if t_off + sz > buf.len() {
                        return false;
                    }
                    let le = tv.to_le_bytes();
                    buf[t_off..t_off + sz].copy_from_slice(&le[..sz]);
                }
            }
            true
        }
        _ => false,
    }
}

fn export_scalar(builder: &mut ExportBuilder, sc: Scalar) -> u32 {
    let (prim, size_bits) = match sc.prim {
        Prim::I8 => (schema::PRIM_INT, 0u8),
        Prim::I16 => (schema::PRIM_INT, 1u8),
        Prim::I32 => (schema::PRIM_INT, 2u8),
        Prim::I64 => (schema::PRIM_INT, 3u8),
        Prim::I128 => (schema::PRIM_INT, 4u8),
        Prim::F32 => (schema::PRIM_FLOAT, 1u8),
        Prim::F64 => (schema::PRIM_FLOAT, 2u8),
        Prim::Ptr => (schema::PRIM_POINTER, 3u8),
    };
    let signed_bit = if sc.signed { schema::PRIM_SIGNED } else { 0 };
    builder.scalar(prim | signed_bit | size_bits, 0, sc.valid_lo, sc.valid_hi)
}

fn emit_export_layout(
    world: &World,
    builder: &mut ExportBuilder,
    memo: &mut FastMap<u32, u32>,
    ety: u32,
    lay_id: u32,
    lay: &Layout,
) -> u32 {
    if ety == NONE
        && let Some(&existing) = memo.get(&lay_id)
    {
        return existing;
    }
    let mut variant_rows = Vec::with_capacity(lay.variants.len());
    for &vid in &lay.variants {
        if vid != NONE && (vid as usize) < world.layouts.len() {
            let vlay = &world.layouts[vid as usize];
            let vr = emit_export_layout(world, builder, memo, NONE, vid, vlay);
            variant_rows.push(vr);
        }
    }
    let (repr_code, sc_a, sc_b) = match lay.repr {
        Repr::Uninhabited => (schema::REPR_UNINHABITED | 0x80, NONE, NONE),
        Repr::Scalar(a) => (schema::REPR_SCALAR, export_scalar(builder, a), NONE),
        Repr::Pair(a, b) => (schema::REPR_SCALAR_PAIR, export_scalar(builder, a), export_scalar(builder, b)),
        Repr::Memory => (schema::REPR_MEMORY_SIZED, NONE, NONE),
        Repr::Unsized => (schema::REPR_MEMORY, NONE, NONE),
    };
    let align_pow = lay.align.max(1).trailing_zeros() as u8;
    let mut offsets = lay.offsets.clone();
    let (var_kind, tag_sc, tag_field, niche_lo, niche_hi, niche_start, untagged, niche_off, niche_sc) = match lay.tag {
        None => {
            let vk = if lay.repr == Repr::Uninhabited {
                schema::VARIANTS_EMPTY
            } else {
                schema::VARIANTS_SINGLE
            };
            (vk, NONE, 0u32, 0u32, 0u32, 0u128, 0u32, 0u64, NONE)
        }
        Some((sc, off, Encoding::Direct)) => {
            let sc_id = export_scalar(builder, sc);
            let tf = offsets.iter().position(|&o| o == off).unwrap_or_else(|| {
                let idx = offsets.len();
                offsets.push(off);
                idx
            }) as u32;
            (schema::VARIANTS_DIRECT, sc_id, tf, 0u32, 0u32, 0u128, 0u32, off, sc_id)
        }
        Some((sc, off, Encoding::Niche { untagged, lo, hi, start })) => {
            let sc_id = export_scalar(builder, sc);
            let tf = offsets.iter().position(|&o| o == off).unwrap_or_else(|| {
                let idx = offsets.len();
                offsets.push(off);
                idx
            }) as u32;
            (schema::VARIANTS_NICHE, sc_id, tf, lo, hi, start, untagged, off, sc_id)
        }
    };
    let row = builder.rows(ExportSection::LayTy);
    builder.push_u32(ExportSection::LayTy, ety);
    builder.push(ExportSection::LaySize, lay.size as u128);
    builder.push_u8(ExportSection::LayAlign, align_pow);
    builder.push_u8(ExportSection::LayRepr, repr_code);
    builder.push_u32(ExportSection::LayScA, sc_a);
    builder.push_u32(ExportSection::LayScB, sc_b);
    builder.push_u8(
        ExportSection::LayFields,
        if offsets.is_empty() {
            schema::FIELDS_PRIMITIVE
        } else {
            schema::FIELDS_ARBITRARY
        },
    );
    builder.open(ExportSection::LayFieldStart);
    for (idx, &off) in offsets.iter().enumerate() {
        builder.push(ExportSection::FieldOffset, off as u128);
        builder.push_u32(ExportSection::FieldMemIndex, idx as u32);
    }
    builder.push_u8(ExportSection::LayVariants, var_kind);
    builder.push_u32(ExportSection::LayVariantIndex, lay.variant);
    builder.push_u32(ExportSection::LayTag, tag_sc);
    builder.push_u32(ExportSection::LayTagField, tag_field);
    builder.push_u32(ExportSection::LayNicheLo, niche_lo);
    builder.push_u32(ExportSection::LayNicheHi, niche_hi);
    builder.push_u128(ExportSection::LayNicheStart, niche_start);
    builder.push_u32(ExportSection::LayUntagged, untagged);
    builder.open(ExportSection::LayVariantStart);
    for vr in variant_rows {
        builder.push_u32(ExportSection::VariantLayout, vr);
    }
    builder.push(ExportSection::LayNicheOffset, niche_off as u128);
    builder.push_u32(ExportSection::LayNicheScalar, niche_sc);
    builder.push_u8(ExportSection::LayFlags, lay.flags.unwrap_or(0));
    if ety == NONE {
        memo.insert(lay_id, row);
    }
    row
}

fn export_generic_arg(
    world: &World,
    builder: &mut ExportBuilder,
    def_map: &[u32],
    erased_region: u32,
    arg: Ty,
    memo: &mut FastMap<Ty, u32>,
) -> u32 {
    match world.tys.kind(arg) {
        K::Region => schema::tagged(schema::TAG_REGION, erased_region),
        K::ConstInt => {
            let empty_list = builder.list(&[]);
            let usize_ty = builder.ty(schema::Ty::Uint, schema::INT_ISIZE, 0, 0, empty_list);
            let k = builder.konst(schema::Const::Leaf, usize_ty, 0, empty_list, world.tys.const_int_val(arg));
            schema::tagged(schema::TAG_CONST, k)
        }
        _ => schema::tagged(schema::TAG_TY, export_ty(world, builder, def_map, erased_region, arg, memo)),
    }
}

pub fn export_ty(
    world: &World,
    builder: &mut ExportBuilder,
    def_map: &[u32],
    erased_region: u32,
    ty: Ty,
    memo: &mut FastMap<Ty, u32>,
) -> u32 {
    if let Some(&existing) = memo.get(&ty) {
        return existing;
    }
    let empty_list = builder.list(&[]);
    let id = match world.tys.kind(ty) {
        K::Bool => builder.ty(schema::Ty::Bool, 0, 0, 0, empty_list),
        K::Char => builder.ty(schema::Ty::Char, 0, 0, 0, empty_list),
        K::Isize => builder.ty(schema::Ty::Int, schema::INT_ISIZE, 0, 0, empty_list),
        K::I8 => builder.ty(schema::Ty::Int, schema::INT_I8, 0, 0, empty_list),
        K::I16 => builder.ty(schema::Ty::Int, schema::INT_I16, 0, 0, empty_list),
        K::I32 => builder.ty(schema::Ty::Int, schema::INT_I32, 0, 0, empty_list),
        K::I64 => builder.ty(schema::Ty::Int, schema::INT_I64, 0, 0, empty_list),
        K::I128 => builder.ty(schema::Ty::Int, schema::INT_I128, 0, 0, empty_list),
        K::Usize => builder.ty(schema::Ty::Uint, schema::INT_ISIZE, 0, 0, empty_list),
        K::U8 => builder.ty(schema::Ty::Uint, schema::INT_I8, 0, 0, empty_list),
        K::U16 => builder.ty(schema::Ty::Uint, schema::INT_I16, 0, 0, empty_list),
        K::U32 => builder.ty(schema::Ty::Uint, schema::INT_I32, 0, 0, empty_list),
        K::U64 => builder.ty(schema::Ty::Uint, schema::INT_I64, 0, 0, empty_list),
        K::U128 => builder.ty(schema::Ty::Uint, schema::INT_I128, 0, 0, empty_list),
        K::F32 => builder.ty(schema::Ty::Float, schema::FLOAT_F32, 0, 0, empty_list),
        K::F64 => builder.ty(schema::Ty::Float, schema::FLOAT_F64, 0, 0, empty_list),
        K::Str => builder.ty(schema::Ty::Str, 0, 0, 0, empty_list),
        K::Never => builder.ty(schema::Ty::Never, 0, 0, 0, empty_list),
        K::Ref | K::RefMut => {
            let inner = export_ty(world, builder, def_map, erased_region, world.tys.inner(ty), memo);
            let mutbl = u32::from(world.tys.kind(ty) == K::RefMut);
            builder.ty(schema::Ty::Ref, inner, mutbl, erased_region, empty_list)
        }
        K::Ptr | K::PtrMut => {
            let inner = export_ty(world, builder, def_map, erased_region, world.tys.inner(ty), memo);
            let mutbl = u32::from(world.tys.kind(ty) == K::PtrMut);
            builder.ty(schema::Ty::RawPtr, inner, mutbl, 0, empty_list)
        }
        K::Slice => {
            let inner = export_ty(world, builder, def_map, erased_region, world.tys.inner(ty), memo);
            builder.ty(schema::Ty::Slice, inner, 0, 0, empty_list)
        }
        K::Array => {
            let elem = export_ty(world, builder, def_map, erased_region, world.tys.inner(ty), memo);
            let usize_ty = builder.ty(schema::Ty::Uint, schema::INT_ISIZE, 0, 0, empty_list);
            let len_k = builder.konst(schema::Const::Leaf, usize_ty, 0, empty_list, world.tys.b(ty) as u128);
            builder.ty(schema::Ty::Array, elem, len_k, 0, empty_list)
        }
        K::ArrayConst => {
            let elem = export_ty(world, builder, def_map, erased_region, world.tys.inner(ty), memo);
            let usize_ty = builder.ty(schema::Ty::Uint, schema::INT_ISIZE, 0, 0, empty_list);
            let len_ty = Ty(world.tys.b(ty));
            let len_k = match world.tys.kind(len_ty) {
                K::ConstInt => builder.konst(schema::Const::Leaf, usize_ty, 0, empty_list, world.tys.const_int_val(len_ty)),
                K::Param => {
                    let idx = world.tys.a(len_ty);
                    let pname = builder.str(&format!("N{idx}"));
                    builder.konst(schema::Const::Param, idx, pname, empty_list, 0)
                }
                _ => builder.konst(schema::Const::Error, 0, 0, empty_list, 0),
            };
            builder.ty(schema::Ty::Array, elem, len_k, 0, empty_list)
        }
        K::Tuple => {
            let args: Vec<u32> = world
                .tys
                .args_of(ty)
                .to_vec()
                .into_iter()
                .map(|a| schema::tagged(schema::TAG_TY, export_ty(world, builder, def_map, erased_region, a, memo)))
                .collect();
            let list = builder.list(&args);
            builder.ty(schema::Ty::Tuple, 0, 0, 0, list)
        }
        K::Adt => {
            let def = world.tys.a(ty) as usize;
            let drow = def_map.get(def).copied().unwrap_or(NONE);
            let args: Vec<u32> = world
                .tys
                .args_of(ty)
                .to_vec()
                .into_iter()
                .map(|a| export_generic_arg(world, builder, def_map, erased_region, a, memo))
                .collect();
            let list = builder.list(&args);
            builder.ty(schema::Ty::Adt, drow, 0, 0, list)
        }
        K::FnDef => {
            let def = world.tys.a(ty) as usize;
            let drow = def_map.get(def).copied().unwrap_or(NONE);
            let args: Vec<u32> = world
                .tys
                .args_of(ty)
                .to_vec()
                .into_iter()
                .map(|a| export_generic_arg(world, builder, def_map, erased_region, a, memo))
                .collect();
            let list = builder.list(&args);
            builder.ty(schema::Ty::FnDef, drow, 0, 0, list)
        }
        K::FnPtr => {
            let raw_args: Vec<Ty> = world.tys.args_of(ty).to_vec();
            let abi_str = builder.str("Rust");
            let args: Vec<u32> = raw_args
                .into_iter()
                .map(|a| schema::tagged(schema::TAG_TY, export_ty(world, builder, def_map, erased_region, a, memo)))
                .collect();
            let list = builder.list(&args);
            builder.ty(schema::Ty::FnPtr, 0, 0, abi_str, list)
        }
        K::Alias => {
            let def = world.tys.a(ty) as usize;
            let drow = def_map.get(def).copied().unwrap_or(NONE);
            let args: Vec<u32> = world
                .tys
                .args_of(ty)
                .to_vec()
                .into_iter()
                .map(|a| export_generic_arg(world, builder, def_map, erased_region, a, memo))
                .collect();
            let list = builder.list(&args);
            let alias_kind = if world.kind(def as u32) == DefKind::TyAlias {
                schema::ALIAS_FREE
            } else {
                schema::ALIAS_PROJECTION
            };
            builder.ty(schema::Ty::Alias, alias_kind, drow, 0, list)
        }
        K::Param => {
            let idx = world.tys.a(ty);
            let pname = builder.str(&format!("T{idx}"));
            builder.ty(schema::Ty::Param, idx, pname, 0, empty_list)
        }
        K::Dyn => {
            let mut rows = Vec::new();
            if let Some(preds) = world.dyn_preds_of(world.tys.a(ty)).map(|p| p.to_vec()) {
                for (kind, hash, args, term) in preds {
                    let want_kind = if kind == 1 { DefKind::AssocTy } else { DefKind::Trait };
                    let def = world.ext.def_of_hash.get(&hash).copied().or_else(|| {
                        u32::try_from(hash)
                            .ok()
                            .filter(|&d| (d as usize) < def_map.len() && world.kind(d) == want_kind)
                    });
                    let Some(pdef) = def else {
                        continue;
                    };
                    let row = def_map.get(pdef as usize).copied().unwrap_or(NONE);
                    if row == NONE {
                        continue;
                    }
                    let params: Vec<u32> = args
                        .into_iter()
                        .map(|arg| export_generic_arg(world, builder, def_map, erased_region, arg, memo))
                        .collect();
                    let list = builder.list(&params);
                    let (pred, rhs) = match (kind, term) {
                        (0, None) => {
                            let auto = ["send", "sync", "unpin", "freeze"]
                                .iter()
                                .any(|key| world.ext.lang.get(*key) == Some(&hash) || world.lang_items.get(*key).copied() == Some(pdef));
                            (if auto { schema::Pred::ExAuto } else { schema::Pred::ExTrait }, 0)
                        }
                        (1, Some(rhs)) => {
                            let rhs = export_ty(world, builder, def_map, erased_region, rhs, memo);
                            (schema::Pred::ExProjection, schema::tagged(schema::TAG_TY, rhs))
                        }
                        _ => continue,
                    };
                    let id = builder.pred(pred, row, list, rhs, 0);
                    rows.push(schema::tagged(schema::TAG_PRED, id));
                }
            }
            let list = builder.list(&rows);
            builder.ty(schema::Ty::Dynamic, erased_region, 0, 0, list)
        }
        K::Foreign => {
            let def = world.tys.a(ty) as usize;
            let drow = def_map.get(def).copied().unwrap_or(NONE);
            builder.ty(schema::Ty::Foreign, drow, 0, 0, empty_list)
        }
        _ => builder.ty(schema::Ty::Error, 0, 0, 0, empty_list),
    };
    memo.insert(ty, id);
    id
}

fn ws_link_symbol_name(src: &Src<'_>, node: u32, rust_name: &str) -> String {
    use nanorust_syntax::{N, T};
    for child in src.children(node) {
        if src.kind(child) != N::Attr {
            continue;
        }
        let lo = src.lo(child);
        let hi = src.hi(child);
        for t in lo..hi {
            if src.tok(t) == T::Ident
                && src.text(t) == "link_name"
                && t + 2 < hi
                && src.tok(t + 1) == T::Eq
                && matches!(src.tok(t + 2), T::Str | T::RawStr)
                && let Some(val) = nanorust_syntax::builtin::unescape(src.text(t + 2))
            {
                return val;
            }
        }
    }
    rust_name.to_string()
}

fn collect_ws_dep_body_items(world: &mut World, items: &mut Items, start_body_idx: usize) {
    use nanorust_syntax::{N, T};
    let initial: Vec<u32> = items.bodies[start_body_idx..].to_vec();
    for enclosing_def in initial {
        if world.ext.def_src.contains_key(&enclosing_def) {
            continue;
        }
        let Some(&file) = items.def_file.get(&enclosing_def) else {
            continue;
        };
        let fn_node = world.def_node[enclosing_def as usize];
        if fn_node == NONE {
            continue;
        }
        let mut module = world.def_parent[enclosing_def as usize];
        while module != NONE && !matches!(world.kind(module), DefKind::Mod | DefKind::Crate) {
            module = world.def_parent[module as usize];
        }
        if module == NONE {
            module = 0;
        }
        let found: Vec<(u32, N, Option<String>)> = {
            let src = items.files[file as usize].src();
            let first_fn = src.ast.first_descendant(fn_node);
            let mut scan = fn_node;
            let mut body = None;
            while scan > first_fn {
                scan -= 1;
                if src.kind(scan) == N::Block {
                    body = Some(scan);
                    break;
                }
                scan = src.ast.first_descendant(scan);
            }
            let Some(body) = body else {
                continue;
            };
            let body_first = src.ast.first_descendant(body) as usize;
            if !src.ast.kind[body_first..body as usize].iter().any(|&k| {
                matches!(
                    k,
                    N::ItemStruct
                        | N::ItemEnum
                        | N::ItemUnion
                        | N::ItemImpl
                        | N::ItemFn
                        | N::ItemStatic
                        | N::ItemConst
                        | N::ItemType
                        | N::ItemExternBlock
                        | N::ItemUse
                )
            }) {
                continue;
            }
            let mut stack = Vec::with_capacity(64);
            stack.push(body);
            let mut out = Vec::new();
            while let Some(cur) = stack.pop() {
                for child in src.children(cur) {
                    let ck = src.kind(child);
                    match ck {
                        N::ItemStruct
                        | N::ItemEnum
                        | N::ItemUnion
                        | N::ItemImpl
                        | N::ItemFn
                        | N::ItemStatic
                        | N::ItemConst
                        | N::ItemType
                        | N::ItemExternBlock => {
                            if crate::collect::cfg_off(&src, items.cfg.as_deref(), child) {
                                continue;
                            }
                            let kw = match ck {
                                N::ItemStruct => Some(T::KwStruct),
                                N::ItemEnum => Some(T::KwEnum),
                                N::ItemFn => Some(T::KwFn),
                                N::ItemStatic => Some(T::KwStatic),
                                N::ItemConst => Some(T::KwConst),
                                N::ItemType => Some(T::KwType),
                                _ => None,
                            };
                            let name = if ck == N::ItemUnion {
                                (src.lo(child)..src.hi(child))
                                    .find(|&t| src.tok(t) == T::Ident && src.text(t) == "union")
                                    .and_then(|t| (t + 1..src.hi(child)).find(|&u| src.tok(u).is_ident_like()))
                                    .map(|tok| src.ident(tok).to_string())
                            } else {
                                kw.and_then(|k| src.keyword_ident(child, k)).map(|tok| src.ident(tok).to_string())
                            };
                            out.push((child, ck, name));
                        }
                        N::ItemUse => {
                            if !crate::collect::cfg_off(&src, items.cfg.as_deref(), child) {
                                out.push((child, ck, None));
                            }
                        }
                        N::ItemTrait | N::ItemMod | N::ItemMacroRules | N::ItemMacro => {}
                        _ => {
                            stack.push(child);
                        }
                    }
                }
            }
            out
        };
        let mut scope: Vec<(u32, u32, bool)> = Vec::new();
        let mut collected_defs: Vec<u32> = Vec::new();
        let mut body_uses: Vec<u32> = Vec::new();
        for (node, kind, name_opt) in found {
            match kind {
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
                        let tuple_like = src.children(node).iter().any(|c| src.kind(*c) == N::TupleField);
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
                                .filter(|c| src.kind(*c) == N::Variant && !crate::collect::cfg_off(&src, items.cfg.as_deref(), *c))
                                .filter_map(|v| {
                                    let tok = src.first_ident(v)?;
                                    let tuple_like = src.children(v).iter().any(|c| src.kind(*c) == N::TupleField);
                                    Some((v, src.ident(tok).to_string(), tuple_like))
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
                    scope.push((name, def, false));
                    collected_defs.push(def);
                    items.pending.push((def, file));
                    items.bodies.push(def);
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
                }
                N::ItemImpl => {
                    let index = items.impl_counts.entry(module).or_default();
                    let sym = world.syms.intern(&format!("{{impl#{index}}}"));
                    *index += 1;
                    let def = world.add_def(DefKind::Impl, sym, module, node);
                    items.def_file.insert(def, file);
                    collected_defs.push(def);
                    items.pending.push((def, file));
                    let members: Vec<(u32, N, Option<String>)> = {
                        let src = items.files[file as usize].src();
                        src.children(node)
                            .into_iter()
                            .filter(|c| matches!(src.kind(*c), N::ItemFn | N::ItemConst | N::ItemType))
                            .filter(|c| !crate::collect::cfg_off(&src, items.cfg.as_deref(), *c))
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
                        collected_defs.push(mdef);
                        items.pending.push((mdef, file));
                        if ck == N::ItemFn {
                            items.bodies.push(mdef);
                        }
                    }
                }
                N::ItemConst => {
                    let Some(name_str) = name_opt else { continue };
                    let sym = world.syms.intern(&name_str);
                    let def = world.add_def(DefKind::Const, sym, module, node);
                    items.def_file.insert(def, file);
                    items.body_item_defs.insert((file, node), def);
                    scope.push((sym, def, false));
                    collected_defs.push(def);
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
                            .filter(|child| !crate::collect::cfg_off(&src, items.cfg.as_deref(), *child))
                            .map(|child| {
                                let ck = src.kind(child);
                                let kw = if ck == N::ItemFn { T::KwFn } else { T::KwStatic };
                                let cname = src.keyword_ident(child, kw).map(|token| src.ident(token).to_string());
                                let link_name = cname.as_deref().map(|n| ws_link_symbol_name(&src, child, n));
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
                items.body_scopes.insert(def, scope.clone());
            }
        }
        if !body_uses.is_empty() {
            for def in collected_defs {
                items.body_uses.insert(def, body_uses.clone());
            }
        }
    }
}

fn populate_async_meta_for_def(world: &mut World, items: &Items, def: u32, t: &Typeck) {
    let Some(&opaque_def) = world.async_opaque.get(&def) else {
        return;
    };
    if world.async_meta.get(&opaque_def).is_some_and(|m| m.body_node != 0) {
        return;
    }
    let Some(&file_idx) = items.def_file.get(&def) else {
        return;
    };
    let src = items.files[file_idx as usize].src();
    let mut awaits = Vec::new();
    let mut extra_slots = Vec::new();
    collect_async_body_nodes(world, &src, t, t.body, &mut awaits, &mut extra_slots);
    let local_tys: Vec<Ty> = t.locals.iter().map(|l| l.ty).collect();
    let local_ids: Vec<u32> = (0..t.locals.len() as u32).collect();
    let output_ty = world.async_output.get(&def).copied().unwrap_or(t.ret);
    let meta = crate::world::AsyncBodyMeta {
        block_ord: None,
        owner_def: def,
        body_node: t.body,
        param_count: t.locals.iter().take_while(|l| l.node < src.first(t.body)).count(),
        local_tys,
        local_ids,
        awaits,
        extra_slots,
        output_ty,
    };
    std::sync::Arc::make_mut(&mut world.async_meta).insert(opaque_def, meta);
}

fn attr_is_lazy_root(src: &Src<'_>, attr: u32, include_test: bool) -> bool {
    use nanorust_syntax::T;
    let lo = src.lo(attr);
    let hi = src.hi(attr);
    let mut first_ident: Option<u32> = None;
    for t in lo..hi {
        if src.tok(t) == T::Ident {
            first_ident = Some(t);
            break;
        }
    }
    let Some(t0) = first_ident else {
        return false;
    };
    let name0 = src.text(t0);
    if matches!(
        name0,
        "cfg"
            | "cfg_attr"
            | "allow"
            | "warn"
            | "deny"
            | "forbid"
            | "expect"
            | "doc"
            | "derive"
            | "repr"
            | "inline"
            | "cold"
            | "track_caller"
            | "must_use"
            | "deprecated"
            | "automatically_derived"
            | "link_section"
    ) {
        return false;
    }
    if name0 == "unsafe" {
        if t0 + 2 < hi && src.tok(t0 + 1) == T::OpenParen && src.tok(t0 + 2) == T::Ident {
            return matches!(src.text(t0 + 2), "no_mangle" | "export_name");
        }
        return false;
    }
    let mut last_path_ident = name0;
    let mut cur = t0 + 1;
    while cur < hi {
        if src.tok(cur) == T::Colon && cur + 2 < hi && src.tok(cur + 1) == T::Colon && src.tok(cur + 2) == T::Ident {
            last_path_ident = src.text(cur + 2);
            cur += 3;
        } else {
            break;
        }
    }
    match last_path_ident {
        "no_mangle" | "export_name" | "used" | "lang" | "panic_handler" | "global_allocator" | "alloc_error_handler" | "start" => true,
        "test" => include_test,
        _ => false,
    }
}

fn node_has_lazy_root_attr(src: &Src<'_>, node: u32, include_test: bool) -> bool {
    use nanorust_syntax::N;
    for child in src.children(node) {
        if src.kind(child) == N::Attr && attr_is_lazy_root(src, child, include_test) {
            return true;
        }
    }
    false
}

fn node_is_unrestricted_pub(src: &Src<'_>, node: u32) -> bool {
    use nanorust_syntax::{N, T};
    let mut attr_end = src.lo(node);
    for child in src.children(node) {
        if src.kind(child) == N::Attr {
            attr_end = attr_end.max(src.hi(child));
        } else {
            break;
        }
    }
    let hi = src.hi(node);
    for t in attr_end..hi {
        match src.tok(t) {
            T::KwPub => {
                return t + 1 >= hi || src.tok(t + 1) != T::OpenParen;
            }
            T::KwFn | T::KwStatic | T::KwConst => return false,
            _ => {}
        }
    }
    false
}

fn lazy_root_matches(world: &World, def: u32, roots: &[String]) -> bool {
    if roots.is_empty() {
        return false;
    }
    let path = world.path(def);
    let stripped = path.strip_prefix("crate::").unwrap_or(&path);
    let bare = world.name(def);
    roots.iter().any(|r| r == &path || r == stripped || r == bare)
}

fn extract_unsize_dyn_pair(world: &mut World, src_ty: Ty, target_ty: Ty) -> Option<(Ty, Ty)> {
    let tk = world.tys.kind(target_ty);
    if tk == K::Dyn {
        return Some((src_ty, target_ty));
    }
    if tk.is_ref() || tk.is_ptr() {
        if world.tys.kind(src_ty).is_ref() || world.tys.kind(src_ty).is_ptr() {
            let source = world.tys.inner(src_ty);
            let target = world.tys.inner(target_ty);
            return crate::layout::dyn_unsize_tail(world, source, target).or(Some((source, target)));
        }
        return None;
    }
    if tk == K::Adt && world.tys.kind(src_ty) == K::Adt {
        let path = world.path_small(world.tys.a(src_ty));
        let ps = path.as_str();
        if (ps.ends_with("::Box") || ps.ends_with("::Arc") || ps.ends_with("::Rc"))
            && !world.tys.args_of(src_ty).is_empty()
            && !world.tys.args_of(target_ty).is_empty()
        {
            return Some((world.tys.arg(src_ty, 0), world.tys.arg(target_ty, 0)));
        }
        if ps.ends_with("::Pin") && !world.tys.args_of(src_ty).is_empty() && !world.tys.args_of(target_ty).is_empty() {
            let inner_a = world.tys.arg(src_ty, 0);
            let inner_e = world.tys.arg(target_ty, 0);
            if world.tys.kind(inner_e).is_ref() && world.tys.kind(inner_a).is_ref() {
                return Some((world.tys.inner(inner_a), world.tys.inner(inner_e)));
            }
            if world.tys.kind(inner_e) == K::Adt
                && world.tys.kind(inner_a) == K::Adt
                && !world.tys.args_of(inner_e).is_empty()
                && !world.tys.args_of(inner_a).is_empty()
            {
                return Some((world.tys.arg(inner_a, 0), world.tys.arg(inner_e, 0)));
            }
        }
    }
    None
}

struct LazyReachability {
    body_set: Vec<bool>,
    enqueued: Vec<bool>,
    next_wave: Vec<u32>,
    visited_tys: Vec<bool>,
    visited_adts: Vec<bool>,
    visited_consts: FastSet<u32>,
    reached_adts: Vec<bool>,
    reached_opaque_owners: FastSet<u32>,
    generic_trait_methods: FastSet<(u32, u32)>,
    generic_dyn_traits: FastSet<u32>,
    resolved_trait_calls: FastSet<(u32, Ty)>,
    drop_traits: Vec<u32>,
    drop_sym: u32,
    ty_work: Vec<Ty>,
    adt_work: Vec<u32>,
}

impl LazyReachability {
    fn new(world: &mut World, scope_bodies: &[u32], scope_defs_end: u32) -> Self {
        let def_cap = (scope_defs_end as usize).max(world.def_kind.len());
        let mut body_set = vec![false; def_cap];
        for &d in scope_bodies {
            let idx = d as usize;
            if idx >= body_set.len() {
                body_set.resize(idx + 1, false);
            }
            body_set[idx] = true;
        }
        let mut drop_traits = Vec::new();
        if let Some(dt) = world.lang_def("drop") {
            drop_traits.push(dt);
        }
        for d in 0..scope_defs_end {
            if !world.ext.def_src.contains_key(&d)
                && world.kind(d) == DefKind::Trait
                && world.name(d) == "Drop"
                && !drop_traits.contains(&d)
            {
                drop_traits.push(d);
            }
        }
        let drop_sym = world.syms.intern("drop");
        Self {
            body_set,
            enqueued: vec![false; def_cap],
            next_wave: Vec::new(),
            visited_tys: vec![false; world.tys.len() + 256],
            visited_adts: vec![false; def_cap],
            visited_consts: FastSet::default(),
            reached_adts: vec![false; def_cap],
            reached_opaque_owners: FastSet::default(),
            generic_trait_methods: FastSet::default(),
            generic_dyn_traits: FastSet::default(),
            resolved_trait_calls: FastSet::default(),
            drop_traits,
            drop_sym,
            ty_work: Vec::with_capacity(64),
            adt_work: Vec::with_capacity(32),
        }
    }

    #[inline]
    fn is_enqueued(&self, def: u32) -> bool {
        self.enqueued.get(def as usize).copied().unwrap_or(false)
    }

    #[inline]
    fn is_reached_adt(&self, def: u32) -> bool {
        self.reached_adts.get(def as usize).copied().unwrap_or(false)
    }

    fn enqueued_set(&self) -> FastSet<u32> {
        let mut out = FastSet::default();
        for (i, &b) in self.enqueued.iter().enumerate() {
            if b {
                out.insert(i as u32);
            }
        }
        out
    }

    #[inline]
    fn enqueue_def(&mut self, def: u32) {
        let idx = def as usize;
        if self.body_set.get(idx).copied().unwrap_or(false) {
            if idx >= self.enqueued.len() {
                self.enqueued.resize(idx + 1, false);
            }
            if !self.enqueued[idx] {
                self.enqueued[idx] = true;
                self.next_wave.push(def);
            }
        }
    }

    fn seed_roots(
        &mut self,
        world: &mut World,
        items: &Items,
        scope_bodies: &[u32],
        local_defs_end: u32,
        scope_defs_end: u32,
        cfg: &LazyConfig,
    ) {
        for &def in scope_bodies {
            let is_local = def < local_defs_end;
            let mut is_root = false;
            if is_local {
                if world.path_eq(def, "crate::main")
                    || (world.def_parent[def as usize] == 0 && world.name(def) == "main")
                    || lazy_root_matches(world, def, &cfg.roots)
                    || world.extern_symbols.contains_key(&def)
                {
                    is_root = true;
                } else if let Some(&file_idx) = items.def_file.get(&def) {
                    let node = world.def_node[def as usize];
                    if node != NONE {
                        let src = items.files[file_idx as usize].src();
                        if node_has_lazy_root_attr(&src, node, true) {
                            is_root = true;
                        } else if cfg.include_pub_roots {
                            if node_is_unrestricted_pub(&src, node) {
                                is_root = true;
                            } else if world.kind(def) == DefKind::AssocFn {
                                let parent = world.def_parent[def as usize];
                                if parent != NONE && world.impl_trait.contains_key(&parent) {
                                    is_root = true;
                                }
                            }
                        }
                    }
                }
            } else if cfg.whole_workspace {
                if world.extern_symbols.contains_key(&def) {
                    is_root = true;
                } else if let Some(&file_idx) = items.def_file.get(&def) {
                    let node = world.def_node[def as usize];
                    if node != NONE {
                        let src = items.files[file_idx as usize].src();
                        if node_has_lazy_root_attr(&src, node, false) {
                            is_root = true;
                        }
                    }
                }
            }
            if is_root {
                self.enqueue_def(def);
            }
        }
        for d in 0..scope_defs_end {
            if world.ext.def_src.contains_key(&d) || world.kind(d) != DefKind::Static {
                continue;
            }
            let mut static_root = world.extern_symbols.contains_key(&d);
            if !static_root && let Some(&file_idx) = items.def_file.get(&d) {
                let node = world.def_node[d as usize];
                if node != NONE {
                    let src = items.files[file_idx as usize].src();
                    if node_has_lazy_root_attr(&src, node, false)
                        || (cfg.include_pub_roots && d < local_defs_end && node_is_unrestricted_pub(&src, node))
                    {
                        static_root = true;
                    }
                }
            }
            if static_root {
                self.visit_const_or_static(world, items, d);
            }
        }
    }

    fn enqueue_impl_method(&mut self, world: &World, imp: u32, m_sym: u32) {
        if let Some(&m) = world.impl_items.get(&(imp, m_sym)) {
            self.enqueue_def(m);
        }
    }

    fn drain_work(&mut self, world: &World) {
        let drop_sym = self.drop_sym;
        while !self.ty_work.is_empty() || !self.adt_work.is_empty() {
            while let Some(ty) = self.ty_work.pop() {
                if ty.is_none() || ty.is_scratch() {
                    continue;
                }
                let tidx = ty.0 as usize;
                if tidx >= self.visited_tys.len() {
                    self.visited_tys.resize(tidx + 256, false);
                }
                if self.visited_tys[tidx] {
                    continue;
                }
                self.visited_tys[tidx] = true;
                match world.tys.kind(ty) {
                    K::FnDef => {
                        let def = world.tys.a(ty);
                        self.enqueue_def(def);
                        self.ty_work.extend_from_slice(world.tys.args_of(ty));
                    }
                    K::Adt => {
                        self.adt_work.push(world.tys.a(ty));
                        self.ty_work.extend_from_slice(world.tys.args_of(ty));
                    }
                    K::Closure => {
                        let cid = world.tys.a(ty) as usize;
                        if cid < world.closures.len() {
                            let cl = &world.closures[cid];
                            self.enqueue_def(cl.parent_def);
                            for cap in &cl.captures {
                                self.ty_work.push(cap.ty);
                            }
                            self.ty_work.extend_from_slice(&cl.params);
                            self.ty_work.push(cl.ret);
                        }
                        self.ty_work.extend_from_slice(world.tys.args_of(ty));
                    }
                    K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                        self.ty_work.push(world.tys.inner(ty));
                    }
                    K::Tuple | K::FnPtr | K::Alias => {
                        self.ty_work.extend_from_slice(world.tys.args_of(ty));
                    }
                    _ => {}
                }
            }
            while let Some(adt) = self.adt_work.pop() {
                let aidx = adt as usize;
                if aidx >= world.def_kind.len() {
                    continue;
                }
                if aidx >= self.visited_adts.len() {
                    self.visited_adts.resize(aidx + 64, false);
                }
                if self.visited_adts[aidx] {
                    continue;
                }
                self.visited_adts[aidx] = true;
                if world.kind(adt) == DefKind::Opaque {
                    if let Some(&owner) = world.opaque_owner.get(&adt) {
                        self.reached_opaque_owners.insert(owner);
                        self.enqueue_def(owner);
                    }
                    let parent = world.def_parent[aidx];
                    if parent != NONE {
                        self.reached_opaque_owners.insert(parent);
                        self.enqueue_def(parent);
                    }
                    if let Some(&concrete) = world.opaque_concrete.get(&adt) {
                        self.ty_work.push(concrete);
                    }
                    continue;
                }
                if aidx >= self.reached_adts.len() {
                    self.reached_adts.resize(aidx + 64, false);
                }
                self.reached_adts[aidx] = true;
                for di in 0..self.drop_traits.len() {
                    let dt = self.drop_traits[di];
                    if let Some(imps) = world.trait_impls_by_adt.get(&(dt, adt)) {
                        for &imp in imps {
                            if let Some(&m) = world.impl_items.get(&(imp, drop_sym)) {
                                self.enqueue_def(m);
                            }
                        }
                    }
                    if let Some(imps) = world.trait_impls_non_adt.get(&dt) {
                        for &imp in imps {
                            if let Some(&m) = world.impl_items.get(&(imp, drop_sym)) {
                                self.enqueue_def(m);
                            }
                        }
                    }
                }
                for f in &world.def_fields[adt as usize] {
                    self.ty_work.push(f.ty);
                }
                for &v in &world.def_variants[adt as usize] {
                    for f in &world.def_fields[v as usize] {
                        self.ty_work.push(f.ty);
                    }
                }
            }
        }
    }

    #[inline]
    fn visit_adt(&mut self, world: &World, adt: u32) {
        let aidx = adt as usize;
        if aidx < world.def_kind.len() && !self.visited_adts.get(aidx).copied().unwrap_or(false) {
            self.adt_work.push(adt);
            self.drain_work(world);
        }
    }

    #[inline]
    fn visit_ty(&mut self, world: &World, ty: Ty) {
        if !ty.is_none() && !ty.is_scratch() && !self.visited_tys.get(ty.0 as usize).copied().unwrap_or(false) {
            self.ty_work.push(ty);
            self.drain_work(world);
        }
    }

    fn visit_const_val(&mut self, world: &World, val: &crate::world::ConstVal) {
        use crate::world::ConstVal;
        match val {
            ConstVal::Function(ty) => {
                self.enqueue_def(world.tys.a(*ty));
                self.visit_ty(world, *ty);
            }
            ConstVal::Struct(def, fields)
                if fields.is_empty() && matches!(world.def_kind.get(*def as usize), Some(DefKind::Fn | DefKind::AssocFn)) =>
            {
                self.enqueue_def(*def);
            }
            ConstVal::Struct(adt, fields) => {
                self.visit_adt(world, *adt);
                for f in fields {
                    self.visit_const_val(world, f);
                }
            }
            ConstVal::Array(elems) | ConstVal::Tuple(elems) => {
                for e in elems {
                    self.visit_const_val(world, e);
                }
            }
            ConstVal::Repeat(inner, _) | ConstVal::Ref(inner) => {
                self.visit_const_val(world, inner);
            }
            _ => {}
        }
    }

    fn scan_const_ast(&mut self, world: &mut World, items: &Items, module: u32, src: &Src<'_>, node: u32) {
        use nanorust_syntax::N;
        if src.kind(node) == N::ExprPath {
            let segs = crate::collect::segments(src, node);
            if segs.len() == 1 {
                let name = crate::collect::seg_name(src, segs[0]);
                let sym = world.syms.intern(name);
                let mut cur = module;
                while cur != NONE {
                    if let Some(&target) = world.values_ns.get(&(cur, sym)) {
                        self.enqueue_def(target);
                        if matches!(world.kind(target), DefKind::Const | DefKind::AssocConst | DefKind::Static) {
                            self.visit_const_or_static(world, items, target);
                        }
                        break;
                    }
                    cur = world.def_parent[cur as usize];
                }
            } else if segs.len() >= 2 {
                if let Some(crate::collect::PathRes::Def(target)) = crate::collect::resolve_module_path(world, items, module, src, &segs, 0)
                {
                    self.enqueue_def(target);
                    if matches!(world.kind(target), DefKind::Const | DefKind::AssocConst | DefKind::Static) {
                        self.visit_const_or_static(world, items, target);
                    }
                } else if segs.len() == 2 {
                    let ty_segs = &segs[..1];
                    if let Some(crate::collect::PathRes::Def(adt)) =
                        crate::collect::resolve_module_path(world, items, module, src, ty_segs, 0)
                    {
                        let m_name = crate::collect::seg_name(src, segs[1]);
                        let m_sym = world.syms.intern(m_name);
                        let imps: Vec<u32> = world.inherent.get(&adt).cloned().unwrap_or_default();
                        for imp in imps {
                            if let Some(&m) = world.impl_items.get(&(imp, m_sym)) {
                                self.enqueue_def(m);
                                if matches!(world.kind(m), DefKind::Const | DefKind::AssocConst | DefKind::Static) {
                                    self.visit_const_or_static(world, items, m);
                                }
                            }
                        }
                    }
                }
            }
        }
        for ch in src.children(node) {
            self.scan_const_ast(world, items, module, src, ch);
        }
    }

    fn visit_const_or_static(&mut self, world: &mut World, items: &Items, d: u32) {
        if (d as usize) >= world.def_kind.len() || !self.visited_consts.insert(d) {
            return;
        }
        if let Some(&init_fn) = world.tls_statics.get(&d) {
            self.enqueue_def(init_fn);
        }
        let dty = world.def_ty[d as usize];
        self.visit_ty(world, dty);
        if let Some(cv) = world.const_values.get(&d).cloned() {
            self.visit_const_val(world, &cv);
        }
        if world.ext.def_src.contains_key(&d) {
            return;
        }
        let node = world.def_node[d as usize];
        if node == NONE {
            return;
        }
        let Some(&file_idx) = items.def_file.get(&d) else {
            return;
        };
        let src = items.files[file_idx as usize].src();
        let ch = src.children(node);
        let Some(&init_expr) = ch.last() else {
            return;
        };
        let mut module = world.def_parent[d as usize];
        while module != NONE && !matches!(world.kind(module), DefKind::Mod | DefKind::Crate) {
            module = world.def_parent[module as usize];
        }
        if module == NONE {
            module = 0;
        }
        self.scan_const_ast(world, items, module, &src, init_expr);
    }

    fn record_generic_trait_method(&mut self, _world: &World, trait_def: u32, m_sym: u32) {
        self.generic_trait_methods.insert((trait_def, m_sym));
    }

    fn record_generic_dyn_trait(&mut self, _world: &mut World, trait_def: u32) {
        self.generic_dyn_traits.insert(trait_def);
    }

    fn resolve_trait_method_call(&mut self, world: &mut World, method_def: u32, args_ty: Ty) {
        if !self.resolved_trait_calls.insert((method_def, args_ty)) {
            return;
        }
        self.enqueue_def(method_def);
        let trait_def = world.def_parent[method_def as usize];
        if trait_def == NONE || world.kind(trait_def) != DefKind::Trait {
            return;
        }
        let m_sym = world.def_name[method_def as usize];
        if !args_ty.is_none() && !args_ty.is_scratch() {
            let args_slice = world.tys.args_of(args_ty);
            if !args_slice.is_empty() && !world.tys.has_param(args_slice[0]) {
                let first = args_slice[0];
                let args: Vec<Ty> = args_slice.to_vec();
                if let Some((impl_fn, _)) = world.resolve_trait_call(method_def, &args) {
                    self.enqueue_def(impl_fn);
                }
                if world.tys.kind(first) == K::Adt {
                    let adt = world.tys.a(first);
                    if let Some(imps) = world.trait_impls_by_adt.get(&(trait_def, adt)) {
                        for &imp in imps {
                            if let Some(&m) = world.impl_items.get(&(imp, m_sym)) {
                                self.enqueue_def(m);
                            }
                        }
                    }
                }
                return;
            }
        }
        self.record_generic_trait_method(world, trait_def, m_sym);
    }

    fn scan_typeck(&mut self, world: &mut World, items: &Items, tc: &Typeck) {
        self.visit_ty(world, tc.ret);
        for loc in &tc.locals {
            self.visit_ty(world, loc.ty);
        }
        for &ty in &tc.ty {
            self.visit_ty(world, ty);
        }
        for &ty in &tc.args {
            self.visit_ty(world, ty);
        }
        for (idx, res) in tc.res.iter().enumerate() {
            match *res {
                Res::Def(d) => {
                    if (d as usize) >= world.def_kind.len() {
                        continue;
                    }
                    self.enqueue_def(d);
                    match world.kind(d) {
                        DefKind::AssocFn => {
                            let parent = world.def_parent[d as usize];
                            if parent != NONE && world.kind(parent) == DefKind::Trait {
                                let args_ty = tc.args.get(idx).copied().unwrap_or(Ty::NONE);
                                self.resolve_trait_method_call(world, d, args_ty);
                            }
                        }
                        DefKind::Const | DefKind::AssocConst | DefKind::Static => {
                            self.visit_const_or_static(world, items, d);
                        }
                        DefKind::Struct | DefKind::Enum | DefKind::Union => {
                            self.visit_adt(world, d);
                        }
                        DefKind::Variant => {
                            let parent = world.def_parent[d as usize];
                            if parent != NONE {
                                self.visit_adt(world, parent);
                            }
                        }
                        _ => {}
                    }
                }
                Res::Closure(cid) => {
                    let c = cid as usize;
                    if c < world.closures.len() {
                        let cl = &world.closures[c];
                        self.enqueue_def(cl.parent_def);
                        for cap in &cl.captures {
                            self.ty_work.push(cap.ty);
                        }
                        self.ty_work.extend_from_slice(&cl.params);
                        self.ty_work.push(cl.ret);
                        self.drain_work(world);
                    }
                }
                _ => {}
            }
        }
        for (idx, adj) in tc.adj.iter().enumerate() {
            match adj.coerce {
                Coerce::UnsizeDyn(target_ty) => {
                    self.visit_ty(world, target_ty);
                    let src_ty = tc.ty.get(idx).copied().unwrap_or(Ty::NONE);
                    if !src_ty.is_none()
                        && let Some((concrete_ty, dyn_ty)) = extract_unsize_dyn_pair(world, src_ty, target_ty)
                        && world.tys.kind(dyn_ty) == K::Dyn
                    {
                        self.visit_ty(world, concrete_ty);
                        let dyn_id = world.tys.a(dyn_ty);
                        if let Some((trait_def, trait_args)) = world.dyn_principal_trait(dyn_id) {
                            let methods = world.trait_vtable_methods(trait_def);
                            if !world.tys.has_param(concrete_ty) {
                                for m in methods {
                                    self.enqueue_def(m);
                                    let mut margs = Vec::with_capacity(1 + trait_args.len());
                                    margs.push(concrete_ty);
                                    margs.extend_from_slice(&trait_args);
                                    if let Some((impl_fn, _)) = world.resolve_trait_call(m, &margs) {
                                        self.enqueue_def(impl_fn);
                                    }
                                    if world.tys.kind(concrete_ty) == K::Adt {
                                        let adt = world.tys.a(concrete_ty);
                                        let m_sym = world.def_name[m as usize];
                                        let imps: Vec<u32> = world
                                            .trait_impls_by_adt
                                            .get(&(trait_def, adt))
                                            .map(|v| v.as_slice())
                                            .unwrap_or(&[])
                                            .to_vec();
                                        for imp in imps {
                                            self.enqueue_impl_method(world, imp, m_sym);
                                        }
                                    }
                                }
                            } else {
                                self.record_generic_dyn_trait(world, trait_def);
                            }
                        }
                    }
                }
                Coerce::FnItemToFnPtr => {
                    let src_ty = tc.ty.get(idx).copied().unwrap_or(Ty::NONE);
                    if !src_ty.is_none() && world.tys.kind(src_ty) == K::FnDef {
                        self.enqueue_def(world.tys.a(src_ty));
                    }
                }
                _ => {}
            }
        }
        for chain in tc.iter_chains.values() {
            self.visit_ty(world, chain.base_iter_ty);
            self.visit_ty(world, chain.base_item_ty);
            self.visit_ty(world, chain.out_item_ty);
            if chain.into_iter_def != NONE && (chain.into_iter_def as usize) < world.def_kind.len() {
                let args_ty = world.tys.tuple(&[chain.base_iter_ty]);
                self.resolve_trait_method_call(world, chain.into_iter_def, args_ty);
            }
            for stage in &chain.stages {
                match stage {
                    IterStage::Map(_, ty) | IterStage::Copied(ty) => self.visit_ty(world, *ty),
                    IterStage::FilterMap(_, a, b) => {
                        self.visit_ty(world, *a);
                        self.visit_ty(world, *b);
                    }
                    IterStage::Cloned(ty, def) => {
                        self.visit_ty(world, *ty);
                        if *def != NONE && (*def as usize) < world.def_kind.len() {
                            let args_ty = world.tys.tuple(&[*ty]);
                            self.resolve_trait_method_call(world, *def, args_ty);
                        }
                    }
                    _ => {}
                }
            }
        }
        for &d in &tc.read_defs {
            if (d as usize) >= world.def_kind.len() {
                continue;
            }
            self.enqueue_def(d);
            if matches!(world.kind(d), DefKind::Const | DefKind::AssocConst | DefKind::Static) {
                self.visit_const_or_static(world, items, d);
            }
        }
        for (ty, cval) in tc.body_consts.values() {
            self.visit_ty(world, *ty);
            self.visit_const_val(world, cval);
        }
    }
}

fn const_shorthand_functions(world: &mut World, items: &Items, pending: &[(u32, u32)]) -> FastSet<u32> {
    use nanorust_syntax::N;

    let mut functions = FastSet::default();
    for &(def, file) in pending {
        if !matches!(world.kind(def), DefKind::Const | DefKind::AssocConst | DefKind::Static) || world.ext.def_src.contains_key(&def) {
            continue;
        }
        let node = world.def_node[def as usize];
        if node == NONE {
            continue;
        }
        let src = items.files[file as usize].src();
        let module = crate::collect::module_of(world, def);
        for field in src.ast.first_descendant(node)..node {
            if src.kind(field) != N::FieldInit {
                continue;
            }
            if let Some(&expr) = src.children(field).last()
                && src.kind(expr) == N::ExprPath
                && !src.has_children(expr)
                && let Some(name) = world.syms.get(src.ident(src.after_attrs(field)))
                && let Some(target) = crate::collect::lookup_in(world, items, module, name, false, 0)
                && world.kind(target) == DefKind::Fn
            {
                functions.insert(target);
            }
        }
    }
    functions
}

fn is_plain_parallel_fn(world: &World, items: &Items, def: u32, file: u32) -> bool {
    use nanorust_syntax::{N, T};
    if world.ext.def_src.contains_key(&def) || world.foreign_defs.contains(&def) {
        return false;
    }
    if !matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn) {
        return false;
    }
    if items.body_scopes.contains_key(&def) {
        return false;
    }
    let parent = world.def_parent[def as usize];
    if parent != NONE {
        let pk = world.kind(parent);
        if pk == DefKind::Trait {
            return false;
        }
        if pk == DefKind::Impl {
            let pnode = world.def_node[parent as usize];
            if pnode == NONE {
                return false;
            }
            let pfile = items.def_file.get(&parent).copied().unwrap_or(file);
            let psrc = items.files[pfile as usize].src();
            for t in psrc.lo(pnode)..psrc.hi(pnode) {
                let tk = psrc.tok(t);
                if tk == T::OpenBrace {
                    break;
                }
                if tk == T::KwFor {
                    return false;
                }
            }
        }
    }
    let node = world.def_node[def as usize];
    if node == NONE {
        return false;
    }
    let src = items.files[file as usize].src();
    if src.has_token(node, T::KwAsync, 8) || src.has_token(node, T::KwConst, 8) {
        return false;
    }
    for child in src.children(node) {
        match src.kind(child) {
            N::WhereClause => return false,
            N::Generics => {
                let first = src.ast.first_descendant(child) as usize;
                for &k in &src.ast.kind[first..=child as usize] {
                    if matches!(k, N::ConstParam | N::TraitBound) {
                        return false;
                    }
                }
                for gp in src.children(child) {
                    if src.kind(gp) == N::TypeParam && (src.lo(gp)..src.hi(gp)).any(|t| matches!(src.tok(t), T::Colon | T::Eq)) {
                        return false;
                    }
                }
            }
            N::Param | N::RetTy | N::SelfParam => {
                let first = src.ast.first_descendant(child) as usize;
                if src.ast.kind[first..=child as usize].contains(&N::TyImplTrait) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn populate_plain_fn_params(world: &mut World, items: &mut Items, def: u32, file: u32) {
    let node = world.def_node[def as usize];
    let parent = world.def_parent[def as usize];
    let mut params: Vec<u32> = Vec::new();
    let mut kinds: Vec<u8> = Vec::new();
    if world.kind(def) == DefKind::AssocFn
        && let Some(inherited) = items.params.get(&parent)
    {
        params.extend(inherited);
        if let Some(pk) = world.def_param_kinds.get(&parent) {
            kinds.extend(pk);
        } else {
            kinds.resize(kinds.len() + inherited.len(), nanorust_export::schema::PARAM_TYPE);
        }
    }
    let own_names = crate::collect::generic_param_names(&items.files[file as usize].src(), node);
    for name in own_names {
        params.push(world.syms.intern(&name));
        kinds.push(nanorust_export::schema::PARAM_TYPE);
    }
    world.def_params[def as usize] = params.len() as u32;
    if kinds.iter().any(|&k| k != nanorust_export::schema::PARAM_TYPE) {
        let start = world.ext.param_kinds_pool.len() as u32;
        world.ext.param_kinds_pool.extend_from_slice(&kinds);
        world.ext.param_kinds_ranges.insert(def, (start, kinds.len() as u16));
        std::sync::Arc::make_mut(&mut world.def_param_kinds).insert(def, kinds);
    }
    items.params.insert(def, params);
}

fn lower_plain_fn_sig_into(world: &mut World, items: &Items, def: u32, file: u32) -> R<(Ty, bool)> {
    use nanorust_syntax::{N, T};
    let node = world.def_node[def as usize];
    let kind = world.kind(def);
    let parent = world.def_parent[def as usize];
    let self_ty = if kind == DefKind::AssocFn {
        world.impl_self.get(&parent).copied().unwrap_or(Ty::NONE)
    } else {
        Ty::NONE
    };
    let cx = crate::collect::TyCx {
        items,
        module: crate::collect::module_of(world, def),
        self_ty,
        params: items.params.get(&def).cloned().unwrap_or_default(),
        file,
        body_scope: &[],
        owner: def,
    };
    let src = items.files[file as usize].src();
    let mut inputs = Vec::new();
    let mut output = Tys::UNIT;
    let mut is_variadic = false;
    let mut has_self = false;
    for child in src.children(node) {
        match src.kind(child) {
            N::SelfParam => {
                if self_ty.is_none() {
                    return crate::unsupported("self parameter outside an impl", child);
                }
                let typed = src.children(child);
                let ty = if let Some(explicit) = typed.first() {
                    cx.lower_ty(world, *explicit)?
                } else if src.tok(src.lo(child)) == T::And {
                    let mutable = (src.lo(child)..src.hi(child)).any(|token| src.tok(token) == T::KwMut);
                    world.tys.reference(self_ty, mutable)
                } else {
                    self_ty
                };
                has_self = true;
                inputs.push(ty);
            }
            N::Param => {
                let parts = src.children(child);
                let ty = cx.lower_ty(world, *parts.last().expect("parameter type"))?;
                inputs.push(ty);
            }
            N::Variadic => {
                is_variadic = true;
            }
            N::RetTy => {
                let ret_node = src.children(child)[0];
                output = cx.lower_ty_in_ret(world, ret_node)?;
            }
            _ => {}
        }
    }
    inputs.push(output);
    let flags = if is_variadic { crate::ty::FN_PTR_VARIADIC } else { 0 };
    let fn_ty = world.tys.fn_ptr(&inputs, flags);
    world.def_ty[def as usize] = fn_ty;
    world.def_has_self.set(def, has_self);
    Ok((fn_ty, has_self))
}

type SigWorkerJob = (usize, u32, R<(Ty, bool)>);
type DrainedSigBatch = (Vec<(u32, u32)>, Vec<(u32, u32)>);

#[derive(Default)]
struct SigWorkerOut {
    jobs: Vec<SigWorkerJob>,
    delta: Option<WorkerWorldDelta>,
}

fn parallel_lower_fn_sigs(
    world: &mut World,
    items: &mut Items,
    batch: &[(u32, u32)],
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    impls_index: Option<&ImplsBySelfIndex>,
) {
    if batch.is_empty() {
        return;
    }
    let (sig_cap, _sig_lease) = if batch.len() < 256 {
        (1, None)
    } else {
        acquire_phase_cap(worker_cap, pool_lock, 2, false)
    };
    let sig_workers = if batch.len() < 256 {
        1
    } else {
        crate::pool::workers_for_cap(batch.len(), 64, sig_cap)
    };
    if sig_workers <= 1 {
        for &(def, file) in batch {
            if let Err(error) = lower_plain_fn_sig_into(world, items, def, file) {
                items.signature_errors.push((def, error));
                world.def_ty[def as usize] = Ty::NONE;
            }
        }
        return;
    }
    world.syms.freeze();
    let base_tys = world.tys.len() as u32;
    let base_defs = world.def_kind.len() as u32;
    let base_dyns = world.ext.dyn_hashes.len() as u32;
    let base_syms = world.syms.len() as u32;
    let world_ref = crate::world::WorkerWorldRef::new(world);
    let next = AtomicUsize::new(0);
    let items_ref: &Items = items;
    let mut worker_outs: Vec<SigWorkerOut> = (0..sig_workers).map(|_| SigWorkerOut::default()).collect();
    crate::pool::run_workers_mut(&mut worker_outs, |_, out| {
        let mut w_world = world_ref.clone_for_sigs(impls_index);
        loop {
            let pos = next.fetch_add(1, Ordering::Relaxed);
            if pos >= batch.len() {
                break;
            }
            let (def, file) = batch[pos];
            let res = lower_plain_fn_sig_into(&mut w_world, items_ref, def, file);
            out.jobs.push((pos, def, res));
        }
        out.delta = Some(w_world.extract_delta_with_syms(base_tys, base_defs, base_dyns, base_syms));
    });
    drop(_sig_lease);
    let mut job_loc: Vec<Option<(usize, usize)>> = vec![None; batch.len()];
    for (wi, out) in worker_outs.iter().enumerate() {
        for (ji, &(pos, _, _)) in out.jobs.iter().enumerate() {
            job_loc[pos] = Some((wi, ji));
        }
    }
    let mut memos: Vec<Vec<Ty>> = worker_outs
        .iter()
        .map(|out| vec![Ty::NONE; out.delta.as_ref().map_or(0, |d| d.kind.len())])
        .collect();
    for loc in job_loc {
        let Some((wi, ji)) = loc else {
            continue;
        };
        let (_, def, outcome) = std::mem::replace(&mut worker_outs[wi].jobs[ji], (0, 0, Err(Error::Missing(String::new()))));
        let delta = worker_outs[wi].delta.as_ref().expect("sig worker delta");
        let memo = &mut memos[wi];
        match outcome {
            Ok((fn_ty, has_self)) => {
                let translated = world.translate_ty_from_delta(delta, fn_ty, memo);
                world.def_ty[def as usize] = translated;
                world.def_has_self.set(def, has_self);
            }
            Err(error) => {
                items.signature_errors.push((def, error));
                world.def_ty[def as usize] = Ty::NONE;
            }
        }
    }
}

fn is_deferrable_complex_fn(world: &World, items: &Items, def: u32, file: u32) -> bool {
    use nanorust_syntax::T;
    if world.ext.def_src.contains_key(&def) || world.foreign_defs.contains(&def) {
        return false;
    }
    if !matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn) {
        return false;
    }
    if items.body_scopes.contains_key(&def) {
        return false;
    }
    let parent = world.def_parent[def as usize];
    if parent != NONE {
        let pk = world.kind(parent);
        if pk == DefKind::Trait {
            return false;
        }
        if pk == DefKind::Impl {
            let pnode = world.def_node[parent as usize];
            if pnode == NONE {
                return false;
            }
            let pfile = items.def_file.get(&parent).copied().unwrap_or(file);
            let psrc = items.files[pfile as usize].src();
            for t in psrc.lo(pnode)..psrc.hi(pnode) {
                let tk = psrc.tok(t);
                if tk == T::OpenBrace {
                    break;
                }
                if tk == T::KwFor {
                    return false;
                }
            }
        }
    }
    let node = world.def_node[def as usize];
    if node == NONE {
        return false;
    }
    let src = items.files[file as usize].src();
    !src.has_token(node, T::KwConst, 8)
}

pub(crate) fn ty_has_closure(world: &World, ty: Ty, depth: u8) -> bool {
    if ty.is_none() || depth > 16 {
        return false;
    }
    match world.tys.kind(ty) {
        K::Closure => true,
        K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => ty_has_closure(world, world.tys.inner(ty), depth + 1),
        K::Adt | K::Tuple | K::FnPtr | K::FnDef | K::Alias => world.tys.args_of(ty).iter().any(|&a| ty_has_closure(world, a, depth + 1)),
        _ => false,
    }
}

fn const_val_refs_ge(val: &crate::world::ConstVal, limit: u32, ty_limit: u32) -> bool {
    use crate::world::ConstVal;
    match val {
        ConstVal::Function(instance) => instance.0 >= ty_limit,
        ConstVal::Struct(d, fields) => *d >= limit || fields.iter().any(|f| const_val_refs_ge(f, limit, ty_limit)),
        ConstVal::Array(elems) | ConstVal::Tuple(elems) => elems.iter().any(|e| const_val_refs_ge(e, limit, ty_limit)),
        ConstVal::Repeat(inner, _) | ConstVal::Ref(inner) => const_val_refs_ge(inner, limit, ty_limit),
        _ => false,
    }
}

fn impl_local_self_sym(world: &World, items: &Items, def: u32, file: u32, local_type_syms: &FastSet<u32>) -> Option<(u32, bool)> {
    use nanorust_syntax::{Category, N, T};
    let node = world.def_node[def as usize];
    if node == NONE {
        return None;
    }
    let src = items.files[file as usize].src();
    let children = src.children(node);
    let is_trait_impl = children.iter().any(|&c| src.kind(c) == N::TraitRef)
        || (src.lo(node)..src.hi(node))
            .take_while(|&t| src.tok(t) != T::OpenBrace)
            .any(|t| src.tok(t) == T::KwFor);
    if is_trait_impl {
        for t in src.lo(node)..src.hi(node) {
            let tk = src.tok(t);
            if tk == T::KwFor || tk == T::OpenBrace {
                break;
            }
            if tk.is_ident_like() && matches!(src.ident(t), "Deref" | "DerefMut") {
                return None;
            }
        }
    }
    let ty_node = children.iter().copied().find(|&c| src.kind(c).category() == Category::Ty)?;
    if src.kind(ty_node) != N::TyPath {
        return None;
    }
    let path_node = src.children(ty_node).into_iter().find(|&c| src.kind(c) == N::Path)?;
    let segs = crate::collect::segments(&src, path_node);
    let last_seg = *segs.last()?;
    let head = crate::collect::seg_name(&src, last_seg);
    if K::from_prim_name(head).is_some() {
        return None;
    }
    let sym = world.syms.get(head)?;
    if !local_type_syms.contains(&sym) {
        return None;
    }
    let own_params = crate::collect::generic_param_names(&src, node);
    if own_params.iter().any(|p| p == head) {
        return None;
    }
    Some((sym, is_trait_impl))
}

fn partition_lazy_skeleton(world: &mut World, items: &mut Items, all_pending: Vec<(u32, u32)>) -> (Vec<(u32, u32)>, DeferredFnSigs) {
    let callbacks = const_shorthand_functions(world, items, &all_pending);
    let mut local_type_syms: FastSet<u32> = FastSet::default();
    for &(def, _) in &all_pending {
        if !world.ext.def_src.contains_key(&def)
            && matches!(world.kind(def), DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::TyAlias)
        {
            local_type_syms.insert(world.def_name[def as usize]);
        }
    }
    let mut deferred_impls: FastMap<u32, (u32, u32, bool)> = FastMap::default();
    for &(def, file) in &all_pending {
        if !world.ext.def_src.contains_key(&def)
            && world.kind(def) == DefKind::Impl
            && let Some((self_sym, is_trait_impl)) = impl_local_self_sym(world, items, def, file, &local_type_syms)
        {
            deferred_impls.insert(def, (file, self_sym, is_trait_impl));
        }
    }

    let mut skeleton: Vec<(u32, u32)> = Vec::with_capacity(all_pending.len() / 8 + 64);
    let mut impls_by_crate_self: FastMap<(u32, u32), Vec<(u32, u32)>> = FastMap::default();
    let mut impl_children: FastMap<u32, Vec<(u32, u32)>> = FastMap::default();
    let mut by_def: FastMap<u32, (u32, u8)> = FastMap::with_capacity_and_hasher(all_pending.len(), Default::default());
    let mut by_crate_type: FastMap<(u32, u32), Vec<(u32, u32)>> = FastMap::default();
    let mut by_crate_fn: CrateFnMap = FastMap::default();
    let mut skeleton_fns: FastMap<(u32, u32), Vec<(u32, u32)>> = FastMap::default();

    for (def, file) in all_pending {
        if world.ext.def_src.contains_key(&def) || world.foreign_defs.contains(&def) || world.extern_symbols.contains_key(&def) {
            skeleton.push((def, file));
            continue;
        }
        let kind = world.kind(def);
        let croot = world.crate_root_of(def);
        match kind {
            DefKind::Trait => {
                skeleton.push((def, file));
            }
            DefKind::Impl => {
                if let Some(&(_, self_sym, _)) = deferred_impls.get(&def) {
                    by_def.insert(def, (file, 2));
                    impls_by_crate_self.entry((croot, self_sym)).or_default().push((def, file));
                } else {
                    skeleton.push((def, file));
                }
            }
            DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::TyAlias | DefKind::Const => {
                if matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::TyAlias) {
                    let node = world.def_node[def as usize];
                    if node != NONE {
                        let names = crate::collect::generic_param_names(&items.files[file as usize].src(), node);
                        world.def_params[def as usize] = names.len() as u32;
                    }
                }
                by_def.insert(def, (file, 2));
                let sym = world.def_name[def as usize];
                by_crate_type.entry((croot, sym)).or_default().push((def, file));
                if kind == DefKind::Enum {
                    for &variant in &world.def_variants[def as usize] {
                        let vsym = world.def_name[variant as usize];
                        if vsym != sym {
                            by_crate_type.entry((croot, vsym)).or_default().push((def, file));
                        }
                    }
                }
            }
            DefKind::Static => {
                by_def.insert(def, (file, 1));
                let sym = world.def_name[def as usize];
                by_crate_fn.entry((croot, sym)).or_default().push((def, file, 1));
            }
            DefKind::AssocTy | DefKind::AssocConst => {
                let parent = world.def_parent[def as usize];
                if deferred_impls.contains_key(&parent) {
                    by_def.insert(def, (file, 2));
                    impl_children.entry(parent).or_default().push((def, file));
                } else {
                    skeleton.push((def, file));
                }
            }
            DefKind::Fn | DefKind::AssocFn => {
                let parent = world.def_parent[def as usize];
                if parent != NONE && world.kind(parent) == DefKind::Trait {
                    skeleton.push((def, file));
                } else if let Some(&(_, _, is_trait_impl)) = deferred_impls.get(&parent) {
                    if is_trait_impl {
                        by_def.insert(def, (file, 2));
                        impl_children.entry(parent).or_default().push((def, file));
                    } else if is_plain_parallel_fn(world, items, def, file) {
                        by_def.insert(def, (file, 0));
                        let sym = world.def_name[def as usize];
                        by_crate_fn.entry((croot, sym)).or_default().push((def, file, 0));
                    } else {
                        by_def.insert(def, (file, 1));
                        let sym = world.def_name[def as usize];
                        by_crate_fn.entry((croot, sym)).or_default().push((def, file, 1));
                    }
                } else if !callbacks.contains(&def) && is_plain_parallel_fn(world, items, def, file) {
                    populate_plain_fn_params(world, items, def, file);
                    by_def.insert(def, (file, 0));
                    let sym = world.def_name[def as usize];
                    by_crate_fn.entry((croot, sym)).or_default().push((def, file, 0));
                } else if is_deferrable_complex_fn(world, items, def, file) {
                    by_def.insert(def, (file, 1));
                    let sym = world.def_name[def as usize];
                    by_crate_fn.entry((croot, sym)).or_default().push((def, file, 1));
                } else {
                    skeleton.push((def, file));
                    let sym = world.def_name[def as usize];
                    skeleton_fns.entry((croot, sym)).or_default().push((def, file));
                }
            }
            _ => {
                skeleton.push((def, file));
            }
        }
    }
    let mut alias_targets: FastMap<u32, Vec<u32>> = FastMap::default();
    for (&(_, alias_sym), &(ufile, ref segs)) in items.use_paths() {
        if let Some(&last_seg) = segs.last() {
            let src = items.files[ufile as usize].src();
            let target_name = crate::collect::seg_name(&src, last_seg);
            if let Some(target_sym) = world.syms.get(target_name)
                && target_sym != alias_sym
            {
                alias_targets.entry(alias_sym).or_default().push(target_sym);
            }
        }
    }
    for &(_, alias_sym, ufile, ref segs) in &items.pub_uses {
        if let Some(&last_seg) = segs.last() {
            let src = items.files[ufile as usize].src();
            let target_name = crate::collect::seg_name(&src, last_seg);
            if let Some(target_sym) = world.syms.get(target_name)
                && target_sym != alias_sym
            {
                alias_targets.entry(alias_sym).or_default().push(target_sym);
            }
        }
    }
    let mut mod_uses_crates: FastMap<u32, Vec<u32>> = FastMap::default();
    let mut crate_pub_uses: FastMap<u32, Vec<u32>> = FastMap::default();
    for (&(mod_def, _), &(ufile, ref segs)) in items.use_paths() {
        if let Some(&first_seg) = segs.first() {
            let src = items.files[ufile as usize].src();
            if let Some(sym) = world.syms.get(crate::collect::seg_name(&src, first_seg))
                && let Some(&croot) = world.workspace_crates.get(&sym)
            {
                mod_uses_crates.entry(mod_def).or_default().push(croot);
                let src_crate = world.crate_root_of(mod_def);
                if src_crate != croot {
                    crate_pub_uses.entry(src_crate).or_default().push(croot);
                }
            }
        }
    }
    for &(mod_def, _, ufile, ref segs) in &items.pub_uses {
        if let Some(&first_seg) = segs.first() {
            let src = items.files[ufile as usize].src();
            if let Some(sym) = world.syms.get(crate::collect::seg_name(&src, first_seg))
                && let Some(&croot) = world.workspace_crates.get(&sym)
            {
                mod_uses_crates.entry(mod_def).or_default().push(croot);
                let src_crate = world.crate_root_of(mod_def);
                if src_crate != croot {
                    crate_pub_uses.entry(src_crate).or_default().push(croot);
                }
            }
        }
    }
    for v in mod_uses_crates.values_mut() {
        v.sort_unstable();
        v.dedup();
    }
    for v in crate_pub_uses.values_mut() {
        v.sort_unstable();
        v.dedup();
    }
    let mut known_type_syms: FastSet<u32> = FastSet::default();
    for &(_, sym) in by_crate_type.keys() {
        known_type_syms.insert(sym);
    }
    for &(_, sym) in impls_by_crate_self.keys() {
        known_type_syms.insert(sym);
    }
    let mut known_fn_syms: FastSet<u32> = FastSet::default();
    for &(_, sym) in by_crate_fn.keys() {
        known_fn_syms.insert(sym);
    }
    for &(_, sym) in skeleton_fns.keys() {
        known_fn_syms.insert(sym);
    }
    for &sym in alias_targets.keys() {
        known_type_syms.insert(sym);
        known_fn_syms.insert(sym);
    }
    let mut reached_crates: FastSet<u32> = FastSet::default();
    reached_crates.insert(0);
    let deferred = DeferredFnSigs {
        by_def,
        by_crate_type,
        by_crate_fn,
        skeleton_fns,
        impls_by_crate_self,
        impl_children,
        alias_targets,
        known_type_syms,
        known_fn_syms,
        mod_uses_crates,
        crate_pub_uses,
        reached_crates,
        reached_crates_list: vec![0],
        scanned_mods: FastSet::default(),
        scanned_impls: FastSet::default(),
        all_seen_type_syms: FastSet::default(),
        all_seen_type_list: Vec::new(),
        all_seen_fn_syms: FastSet::default(),
        all_seen_fn_list: Vec::new(),
    };
    (skeleton, deferred)
}

type CrateFnMap = FastMap<(u32, u32), Vec<(u32, u32, u8)>>;

struct DeferredFnSigs {
    by_def: FastMap<u32, (u32, u8)>,
    by_crate_type: FastMap<(u32, u32), Vec<(u32, u32)>>,
    by_crate_fn: CrateFnMap,
    skeleton_fns: FastMap<(u32, u32), Vec<(u32, u32)>>,
    impls_by_crate_self: FastMap<(u32, u32), Vec<(u32, u32)>>,
    impl_children: FastMap<u32, Vec<(u32, u32)>>,
    alias_targets: FastMap<u32, Vec<u32>>,
    known_type_syms: FastSet<u32>,
    known_fn_syms: FastSet<u32>,
    mod_uses_crates: FastMap<u32, Vec<u32>>,
    crate_pub_uses: FastMap<u32, Vec<u32>>,
    reached_crates: FastSet<u32>,
    reached_crates_list: Vec<u32>,
    scanned_mods: FastSet<u32>,
    scanned_impls: FastSet<u32>,
    all_seen_type_syms: FastSet<u32>,
    all_seen_type_list: Vec<u32>,
    all_seen_fn_syms: FastSet<u32>,
    all_seen_fn_list: Vec<u32>,
}

impl DeferredFnSigs {
    fn mark_crate_reached(&mut self, croot: u32, newly_reached: &mut Vec<u32>) {
        if !self.reached_crates.insert(croot) {
            return;
        }
        self.reached_crates_list.push(croot);
        newly_reached.push(croot);
        let mut cursor = newly_reached.len() - 1;
        while cursor < newly_reached.len() {
            let cr = newly_reached[cursor];
            cursor += 1;
            if let Some(reexports) = self.crate_pub_uses.get(&cr) {
                for &rcr in reexports {
                    if self.reached_crates.insert(rcr) {
                        self.reached_crates_list.push(rcr);
                        newly_reached.push(rcr);
                    }
                }
            }
        }
    }

    fn mark_def_reached(&mut self, world: &World, def: u32, newly_reached: &mut Vec<u32>) {
        self.mark_crate_reached(world.crate_root_of(def), newly_reached);
        let mut m = world.def_parent[def as usize];
        while m != NONE {
            if matches!(world.kind(m), DefKind::Mod | DefKind::Crate) {
                if !self.scanned_mods.insert(m) {
                    break;
                }
                if let Some(crates) = self.mod_uses_crates.get(&m) {
                    let cs: Vec<u32> = crates.clone();
                    for cr in cs {
                        self.mark_crate_reached(cr, newly_reached);
                    }
                }
            }
            m = world.def_parent[m as usize];
        }
    }

    fn drain_ty_adts(
        &mut self,
        world: &World,
        ty: Ty,
        complex: &mut Vec<(u32, u32)>,
        type_syms: &mut Vec<u32>,
        scan_nodes: &mut Vec<(u32, u32, bool, bool)>,
        newly_reached: &mut Vec<u32>,
    ) {
        if ty.is_none() || ty.is_scratch() {
            return;
        }
        let mut stack = vec![ty];
        let mut seen: FastSet<Ty> = FastSet::default();
        while let Some(cur) = stack.pop() {
            if cur.is_none() || cur.is_scratch() || !seen.insert(cur) {
                continue;
            }
            match world.tys.kind(cur) {
                K::Adt => {
                    let adt = world.tys.a(cur);
                    if (adt as usize) < world.def_kind.len() {
                        let cr = world.crate_root_of(adt);
                        let sym = world.def_name[adt as usize];
                        self.mark_def_reached(world, adt, newly_reached);
                        if self.all_seen_type_syms.insert(sym) {
                            self.all_seen_type_list.push(sym);
                            type_syms.push(sym);
                        }
                        self.drain_type_for_crate(world, cr, sym, complex, type_syms, scan_nodes, newly_reached);
                    }
                    stack.extend_from_slice(world.tys.args_of(cur));
                }
                K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                    stack.push(world.tys.inner(cur));
                }
                K::Tuple | K::FnPtr | K::FnDef | K::Alias => {
                    stack.extend_from_slice(world.tys.args_of(cur));
                }
                _ => {}
            }
        }
    }

    fn drain_impl_with_children(
        &mut self,
        world: &World,
        imp: u32,
        pfile: u32,
        complex: &mut Vec<(u32, u32)>,
        scan_nodes: &mut Vec<(u32, u32, bool, bool)>,
        newly_reached: &mut Vec<u32>,
    ) {
        if self.by_def.remove(&imp).is_some() {
            self.mark_def_reached(world, imp, newly_reached);
            complex.push((imp, pfile));
            scan_nodes.push((imp, pfile, true, true));
            if let Some(children) = self.impl_children.remove(&imp) {
                for (cd, cf) in children {
                    if self.by_def.remove(&cd).is_some() {
                        self.mark_def_reached(world, cd, newly_reached);
                        complex.push((cd, cf));
                        scan_nodes.push((cd, cf, matches!(world.kind(cd), DefKind::Fn | DefKind::AssocFn), true));
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn drain_type_for_crate(
        &mut self,
        world: &World,
        cr: u32,
        sym: u32,
        complex: &mut Vec<(u32, u32)>,
        type_syms: &mut Vec<u32>,
        scan_nodes: &mut Vec<(u32, u32, bool, bool)>,
        newly_reached: &mut Vec<u32>,
    ) {
        if let Some(entries) = self.by_crate_type.remove(&(cr, sym)) {
            for (d, f) in entries {
                if self.by_def.remove(&d).is_some() {
                    self.mark_def_reached(world, d, newly_reached);
                    complex.push((d, f));
                    scan_nodes.push((d, f, false, true));
                    let dsym = world.def_name[d as usize];
                    if self.all_seen_type_syms.insert(dsym) {
                        self.all_seen_type_list.push(dsym);
                        type_syms.push(dsym);
                    }
                }
            }
        }
        if let Some(imps) = self.impls_by_crate_self.remove(&(cr, sym)) {
            for (imp, f) in imps {
                self.drain_impl_with_children(world, imp, f, complex, scan_nodes, newly_reached);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn drain_fn_for_crate(
        &mut self,
        world: &World,
        cr: u32,
        sym: u32,
        plain: &mut Vec<(u32, u32)>,
        complex: &mut Vec<(u32, u32)>,
        scan_nodes: &mut Vec<(u32, u32, bool, bool)>,
        newly_reached: &mut Vec<u32>,
    ) {
        if let Some(entries) = self.by_crate_fn.remove(&(cr, sym)) {
            for (d, f, tag) in entries {
                if self.by_def.remove(&d).is_some() {
                    self.mark_def_reached(world, d, newly_reached);
                    let parent = world.def_parent[d as usize];
                    if parent != NONE
                        && world.kind(parent) == DefKind::Impl
                        && let Some(&(pf, _)) = self.by_def.get(&parent)
                    {
                        self.drain_impl_with_children(world, parent, pf, complex, scan_nodes, newly_reached);
                    }
                    if tag == 0 {
                        plain.push((d, f));
                    } else {
                        complex.push((d, f));
                    }
                    scan_nodes.push((d, f, true, true));
                }
            }
        }
        if let Some(entries) = self.skeleton_fns.remove(&(cr, sym)) {
            for (d, f) in entries {
                self.mark_def_reached(world, d, newly_reached);
                if world.def_ty[d as usize].is_none() {
                    complex.push((d, f));
                }
                scan_nodes.push((d, f, true, true));
            }
        }
    }

    fn drain_for_wave(&mut self, world: &World, items: &Items, wave_defs: &[u32], extra_defs: &[u32]) -> DrainedSigBatch {
        use nanorust_syntax::T;
        if self.by_def.is_empty() {
            return (Vec::new(), Vec::new());
        }
        let mut plain: Vec<(u32, u32)> = Vec::new();
        let mut complex: Vec<(u32, u32)> = Vec::new();
        let mut fn_syms: Vec<u32> = Vec::new();
        let mut type_syms: Vec<u32> = Vec::new();
        let mut scan_nodes: Vec<(u32, u32, bool, bool)> = Vec::new();
        let mut newly_reached: Vec<u32> = Vec::new();

        for &def in wave_defs.iter().chain(extra_defs.iter()) {
            self.mark_def_reached(world, def, &mut newly_reached);
            let parent = world.def_parent[def as usize];
            if parent != NONE && world.kind(parent) == DefKind::Impl {
                if let Some(&(pfile, _)) = self.by_def.get(&parent) {
                    self.drain_impl_with_children(world, parent, pfile, &mut complex, &mut scan_nodes, &mut newly_reached);
                } else if self.scanned_impls.insert(parent) {
                    self.mark_def_reached(world, parent, &mut newly_reached);
                    if let Some(&pfile) = items.def_file.get(&parent) {
                        scan_nodes.push((parent, pfile, true, true));
                    }
                    if let Some(&sty) = world.impl_self.get(&parent) {
                        self.drain_ty_adts(world, sty, &mut complex, &mut type_syms, &mut scan_nodes, &mut newly_reached);
                    }
                }
            }
            let dty = world.def_ty[def as usize];
            if !dty.is_none() {
                self.drain_ty_adts(world, dty, &mut complex, &mut type_syms, &mut scan_nodes, &mut newly_reached);
            }
            if let Some((file, tag)) = self.by_def.remove(&def) {
                if tag == 0 {
                    plain.push((def, file));
                } else {
                    complex.push((def, file));
                }
            }
            let dsym = world.def_name[def as usize];
            if self.all_seen_type_syms.insert(dsym) {
                self.all_seen_type_list.push(dsym);
                type_syms.push(dsym);
            }
            if self.all_seen_fn_syms.insert(dsym) {
                self.all_seen_fn_list.push(dsym);
                fn_syms.push(dsym);
            }
            if let Some(&file) = items.def_file.get(&def) {
                scan_nodes.push((def, file, false, false));
            }
        }

        let mut scan_cursor = 0usize;
        let mut alias_q: Vec<u32> = Vec::new();
        while scan_cursor < scan_nodes.len() || !type_syms.is_empty() || !fn_syms.is_empty() || !newly_reached.is_empty() {
            while scan_cursor < scan_nodes.len() {
                let (def, file, header_only, types_only) = scan_nodes[scan_cursor];
                scan_cursor += 1;
                let node = world.def_node[def as usize];
                if node == NONE {
                    continue;
                }
                let is_const_or_static = matches!(world.kind(def), DefKind::Const | DefKind::Static | DefKind::AssocConst);
                let src = items.files[file as usize].src();
                for t in src.lo(node)..src.hi(node) {
                    let tk = src.tok(t);
                    if (header_only && tk == T::OpenBrace) || (types_only && is_const_or_static && tk == T::Eq) {
                        break;
                    }
                    if tk.is_ident_like()
                        && let Some(sym) = world.syms.get(src.ident(t))
                    {
                        if let Some(&croot) = world.workspace_crates.get(&sym) {
                            self.mark_crate_reached(croot, &mut newly_reached);
                        }
                        if self.known_type_syms.contains(&sym) && self.all_seen_type_syms.insert(sym) {
                            self.all_seen_type_list.push(sym);
                            type_syms.push(sym);
                            alias_q.push(sym);
                            while let Some(cur) = alias_q.pop() {
                                if let Some(targets) = self.alias_targets.get(&cur) {
                                    for &tsym in targets {
                                        if self.known_type_syms.contains(&tsym) && self.all_seen_type_syms.insert(tsym) {
                                            self.all_seen_type_list.push(tsym);
                                            type_syms.push(tsym);
                                            alias_q.push(tsym);
                                        }
                                    }
                                }
                            }
                        }
                        if !types_only && self.known_fn_syms.contains(&sym) && self.all_seen_fn_syms.insert(sym) {
                            self.all_seen_fn_list.push(sym);
                            fn_syms.push(sym);
                            alias_q.push(sym);
                            while let Some(cur) = alias_q.pop() {
                                if let Some(targets) = self.alias_targets.get(&cur) {
                                    for &tsym in targets {
                                        if self.known_fn_syms.contains(&tsym) && self.all_seen_fn_syms.insert(tsym) {
                                            self.all_seen_fn_list.push(tsym);
                                            fn_syms.push(tsym);
                                            alias_q.push(tsym);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            while let Some(cr) = newly_reached.pop() {
                for ti in 0..self.all_seen_type_list.len() {
                    let sym = self.all_seen_type_list[ti];
                    self.drain_type_for_crate(world, cr, sym, &mut complex, &mut type_syms, &mut scan_nodes, &mut newly_reached);
                }
                for fi in 0..self.all_seen_fn_list.len() {
                    let sym = self.all_seen_fn_list[fi];
                    self.drain_fn_for_crate(world, cr, sym, &mut plain, &mut complex, &mut scan_nodes, &mut newly_reached);
                }
            }
            while let Some(sym) = type_syms.pop() {
                for ci in 0..self.reached_crates_list.len() {
                    let cr = self.reached_crates_list[ci];
                    self.drain_type_for_crate(world, cr, sym, &mut complex, &mut type_syms, &mut scan_nodes, &mut newly_reached);
                }
            }
            while let Some(sym) = fn_syms.pop() {
                for ci in 0..self.reached_crates_list.len() {
                    let cr = self.reached_crates_list[ci];
                    self.drain_fn_for_crate(world, cr, sym, &mut plain, &mut complex, &mut scan_nodes, &mut newly_reached);
                }
            }
        }

        plain.sort_unstable_by_key(|&(d, _)| d);
        plain.dedup_by_key(|item| item.0);
        complex.sort_unstable_by_key(|&(d, _)| d);
        complex.dedup_by_key(|item| item.0);
        (plain, complex)
    }
}

struct CheckWorkerState {
    world: World,
    synced_sigs: usize,
    synced_opaques: usize,
    main_memo: Vec<Ty>,
    prev_tys: u32,
    prev_defs: u32,
    prev_dyns: u32,
    prev_syms: u32,
    prev_adt_loaded_len: usize,
    reported_adts: FastSet<u32>,
}

unsafe impl Send for CheckWorkerState {}

struct LazyCheckPool {
    capacity: usize,
    workers: Vec<Option<CheckWorkerState>>,
    deltas: Vec<WorkerWorldDelta>,
    memos: Vec<Vec<Ty>>,
    dmaps: Vec<Vec<u32>>,
    smaps: Vec<Vec<u32>>,
    ty_translated: Vec<usize>,
    cmaps: Vec<Vec<u32>>,
    all_wave_sigs: Vec<(u32, Ty, bool)>,
    all_opaques: Vec<(u32, Ty)>,
    seen_opaques: FastSet<u32>,
    main_delta: WorkerWorldDelta,
    main_prev_tys: u32,
    main_prev_defs: u32,
    main_prev_dyns: u32,
    main_prev_syms: u32,
    snap_defs: u32,
    snap_closures: u32,
    snap_consts_len: usize,
    had_failed_closure: bool,
}

impl LazyCheckPool {
    fn new(world: &mut World, count: usize, impls_index: Option<&ImplsBySelfIndex>) -> Self {
        world.syms.freeze();
        let cap = count.clamp(1, crate::pool::max_workers());
        let snap_tys = world.tys.len() as u32;
        let snap_defs = world.def_kind.len() as u32;
        let snap_dyns = world.ext.dyn_hashes.len() as u32;
        let snap_syms = world.syms.len() as u32;
        let snap_closures = world.closures.len() as u32;
        let seen_opaques: FastSet<u32> = world.opaque_concrete.keys().copied().collect();
        let snap_consts_len = world.const_values.len();
        let world_ref = crate::world::WorkerWorldRef::new(world);
        let mut workers: Vec<Option<CheckWorkerState>> = (0..cap).map(|_| None).collect();
        crate::pool::run_workers_mut(&mut workers, |_, slot| {
            let cloned = world_ref.clone_for_check(impls_index);
            let prev_adt_loaded_len = cloned.ext.adt_loaded.len();
            let reported_adts: FastSet<u32> = cloned.ext.adt_loaded.iter().filter_map(|(&d, &ok)| ok.then_some(d)).collect();
            *slot = Some(CheckWorkerState {
                world: cloned,
                synced_sigs: 0,
                synced_opaques: 0,
                main_memo: Vec::new(),
                prev_tys: snap_tys,
                prev_defs: snap_defs,
                prev_dyns: snap_dyns,
                prev_syms: snap_syms,
                prev_adt_loaded_len,
                reported_adts,
            });
        });
        Self {
            capacity: cap,
            workers,
            deltas: (0..cap)
                .map(|_| WorkerWorldDelta::empty(snap_tys, snap_defs, snap_dyns, snap_syms))
                .collect(),
            memos: (0..cap).map(|_| Vec::new()).collect(),
            dmaps: (0..cap).map(|_| Vec::new()).collect(),
            smaps: (0..cap).map(|_| Vec::new()).collect(),
            ty_translated: vec![0; cap],
            cmaps: (0..cap).map(|_| Vec::new()).collect(),
            all_wave_sigs: Vec::new(),
            all_opaques: Vec::new(),
            seen_opaques,
            main_delta: WorkerWorldDelta::empty(snap_tys, snap_defs, snap_dyns, snap_syms),
            main_prev_tys: snap_tys,
            main_prev_defs: snap_defs,
            main_prev_dyns: snap_dyns,
            main_prev_syms: snap_syms,
            snap_defs,
            snap_closures,
            snap_consts_len,
            had_failed_closure: false,
        }
    }

    fn retire(mut self) {
        if self.workers.len() >= 2 {
            crate::pool::run_workers_mut(&mut self.workers, |_, slot| {
                drop(slot.take());
            });
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_lazy_check_waves(
    world: &mut World,
    items: &mut Items,
    scope_bodies: &[u32],
    local_defs_end: u32,
    scope_defs_end: u32,
    lazy_cfg: &LazyConfig,
    deferred_sigs: &mut Option<DeferredFnSigs>,
    checked_map: &mut Vec<Option<Typeck>>,
    checked_count: &mut usize,
    refused: &mut Vec<(String, Error)>,
    verdict_hits: &mut usize,
    verdict_misses: &mut usize,
    mut verdict_cache: Option<&mut crate::verdict::ItemVerdictCache>,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&std::sync::Mutex<()>>,
    impls_index: Option<&ImplsBySelfIndex>,
    strict: bool,
    fail_fast: bool,
    crate_name_for_diag: &str,
) -> LazyReachability {
    let mut reach = LazyReachability::new(world, scope_bodies, scope_defs_end);
    reach.seed_roots(world, items, scope_bodies, local_defs_end, scope_defs_end, lazy_cfg);
    let mut verdict_env = if verdict_cache.is_some() {
        Some(crate::verdict::VerdictEnv::new(world, local_defs_end))
    } else {
        None
    };
    let mut stopped = false;
    let mut check_pool: Option<LazyCheckPool> = None;
    let mut scanned_consts: FastSet<u32> = FastSet::default();

    while !stopped && !reach.next_wave.is_empty() {
        let mut wave = std::mem::take(&mut reach.next_wave);
        wave.sort_unstable();
        wave.dedup();

        let mut wave_new_sigs: Vec<(u32, Ty, bool)> = Vec::new();
        let mut wave_had_complex_sigs = false;
        if let Some(ds) = deferred_sigs.as_mut() {
            let extra_consts: Vec<u32> = if reach.visited_consts.len() > scanned_consts.len() {
                let mut v: Vec<u32> = reach.visited_consts.iter().copied().filter(|&c| scanned_consts.insert(c)).collect();
                v.sort_unstable();
                v
            } else {
                Vec::new()
            };
            let (plain_batch, complex_batch) = ds.drain_for_wave(world, items, &wave, &extra_consts);
            if !complex_batch.is_empty() {
                items.pending = complex_batch;
                let _ = lower_signatures(world, items);
                wave_had_complex_sigs = true;
            }
            if !plain_batch.is_empty() {
                for &(sd, sf) in &plain_batch {
                    if !items.params.contains_key(&sd) {
                        populate_plain_fn_params(world, items, sd, sf);
                    }
                }
                parallel_lower_fn_sigs(world, items, &plain_batch, worker_cap, pool_lock, impls_index);
                wave_new_sigs.reserve(plain_batch.len());
                for (sd, _) in plain_batch {
                    wave_new_sigs.push((sd, world.def_ty[sd as usize], world.def_has_self.contains(sd)));
                }
            }
        }
        if wave_had_complex_sigs && let Some(old) = check_pool.take() {
            old.retire();
        }

        let mut scan_defs: Vec<u32> = Vec::with_capacity(wave.len());
        let mut opaque_wave: Vec<u32> = Vec::new();
        let mut regular_wave: Vec<u32> = Vec::with_capacity(wave.len());
        for &def in &wave {
            if has_opaque_return(world, def) {
                opaque_wave.push(def);
            } else {
                regular_wave.push(def);
            }
        }

        if !opaque_wave.is_empty() {
            let mut check_scratch = crate::pool::take_check_scratch();
            for def in opaque_wave {
                let mut cx = Cx::new_with_scratch(world, items, def, check_scratch);
                let res = cx.check_fn();
                let (t, s) = cx.into_parts();
                check_scratch = s;
                match res {
                    Ok(()) => {
                        let idx = def as usize;
                        if idx >= checked_map.len() {
                            checked_map.resize_with(idx + 1, || None);
                        }
                        if checked_map[idx].is_none() {
                            *checked_count += 1;
                        }
                        checked_map[idx] = Some(t);
                        scan_defs.push(def);
                    }
                    Err(error) => {
                        if strict {
                            panic_strict(
                                crate_name_for_diag,
                                "check",
                                &world.path(def),
                                &format_error_span(items, def, &error),
                                &error,
                            );
                        }
                        refused.push((world.path(def), error));
                        if fail_fast {
                            stopped = true;
                            break;
                        }
                    }
                }
            }
            crate::pool::put_check_scratch(check_scratch);
        }

        if !stopped && !regular_wave.is_empty() {
            let to_check = if let (Some(cache), Some(env)) = (verdict_cache.as_deref(), verdict_env.as_mut()) {
                let mut misses = Vec::with_capacity(regular_wave.len());
                for def in regular_wave {
                    if def < local_defs_end
                        && let Some(tc) = crate::verdict::try_replay_verdict(cache, world, items, env, def)
                    {
                        let idx = def as usize;
                        if idx >= checked_map.len() {
                            checked_map.resize_with(idx + 1, || None);
                        }
                        if checked_map[idx].is_none() {
                            *checked_count += 1;
                        }
                        checked_map[idx] = Some(tc);
                        scan_defs.push(def);
                        *verdict_hits += 1;
                    } else {
                        misses.push(def);
                        *verdict_misses += 1;
                    }
                }
                misses
            } else {
                regular_wave
            };

            let checked_now = to_check.clone();
            let check_min = if to_check.len() >= 800 {
                usize::MAX
            } else if to_check.len() >= 400 {
                2
            } else {
                1
            };
            let min_par = if check_pool.is_some() { 4 } else { 8 };
            let (check_cap, _check_lease) = if to_check.len() < min_par {
                (1, None)
            } else {
                acquire_phase_cap(worker_cap, pool_lock, check_min, false)
            };
            let check_workers = if to_check.len() < min_par {
                1
            } else if check_pool.is_some() {
                crate::pool::workers_for_cap(to_check.len(), 2, check_cap)
            } else {
                crate::pool::workers_for_cap(to_check.len(), crate::pool::MIN_ITEMS_PER_WORKER_CHECK, check_cap)
            };
            if to_check.is_empty() {
                if let Some(pool) = check_pool.as_mut()
                    && !wave_new_sigs.is_empty()
                {
                    pool.all_wave_sigs.extend_from_slice(&wave_new_sigs);
                }
            } else if check_workers <= 1 {
                if let Some(pool) = check_pool.as_mut()
                    && !wave_new_sigs.is_empty()
                {
                    pool.all_wave_sigs.extend_from_slice(&wave_new_sigs);
                }
                let mut check_scratch = crate::pool::take_check_scratch();
                for def in to_check {
                    let mut cx = Cx::new_with_scratch(world, items, def, check_scratch);
                    let res = cx.check_fn();
                    let (t, s) = cx.into_parts();
                    check_scratch = s;
                    match res {
                        Ok(()) => {
                            let idx = def as usize;
                            if idx >= checked_map.len() {
                                checked_map.resize_with(idx + 1, || None);
                            }
                            if checked_map[idx].is_none() {
                                *checked_count += 1;
                            }
                            checked_map[idx] = Some(t);
                            scan_defs.push(def);
                        }
                        Err(error) => {
                            if strict {
                                panic_strict(
                                    crate_name_for_diag,
                                    "check",
                                    &world.path(def),
                                    &format_error_span(items, def, &error),
                                    &error,
                                );
                            }
                            refused.push((world.path(def), error));
                            if fail_fast {
                                stopped = true;
                                break;
                            }
                        }
                    }
                }
                crate::pool::put_check_scratch(check_scratch);
            } else {
                let mut order: Vec<(usize, usize)> = to_check
                    .iter()
                    .enumerate()
                    .map(|(i, &def)| (i, ast_body_weight(world, items, def)))
                    .collect();
                order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

                let need_new_pool = match check_pool.as_ref() {
                    None => true,
                    Some(p) => {
                        p.capacity < check_workers
                            || (world.opaque_concrete.len() > p.seen_opaques.len()
                                && world
                                    .opaque_concrete
                                    .iter()
                                    .any(|(&d, &t)| !p.seen_opaques.contains(&d) && ty_has_closure(world, t, 0)))
                    }
                };
                if need_new_pool {
                    if let Some(old) = check_pool.take() {
                        old.retire();
                    }
                    let pool_size = check_cap.max(check_workers).min(crate::pool::max_workers());
                    check_pool = Some(LazyCheckPool::new(world, pool_size, impls_index));
                } else if let Some(pool) = check_pool.as_mut()
                    && !wave_new_sigs.is_empty()
                {
                    pool.all_wave_sigs.extend_from_slice(&wave_new_sigs);
                }
                let pool = check_pool.as_mut().expect("lazy check pool");
                if !pool.all_wave_sigs.is_empty() || world.opaque_concrete.len() > pool.seen_opaques.len() {
                    let cur_tys = world.tys.len() as u32;
                    let cur_defs = world.def_kind.len() as u32;
                    let cur_dyns = world.ext.dyn_hashes.len() as u32;
                    let cur_syms = world.syms.len() as u32;
                    if cur_tys > pool.main_prev_tys
                        || cur_defs > pool.main_prev_defs
                        || cur_dyns > pool.main_prev_dyns
                        || cur_syms > pool.main_prev_syms
                    {
                        let slice =
                            world.extract_delta_slice(pool.main_prev_tys, pool.main_prev_defs, pool.main_prev_dyns, pool.main_prev_syms);
                        pool.main_delta.append(slice);
                        pool.main_prev_tys = cur_tys;
                        pool.main_prev_defs = cur_defs;
                        pool.main_prev_dyns = cur_dyns;
                        pool.main_prev_syms = cur_syms;
                    }
                    if world.opaque_concrete.len() > pool.seen_opaques.len() {
                        let mut new_ops: Vec<(u32, Ty)> = world
                            .opaque_concrete
                            .iter()
                            .filter(|&(&d, _)| pool.seen_opaques.insert(d))
                            .map(|(&d, &t)| (d, t))
                            .collect();
                        new_ops.sort_by_key(|&(d, _)| d);
                        pool.all_opaques.extend_from_slice(&new_ops);
                    }
                }

                let snap_defs = pool.snap_defs;
                let snap_closures = pool.snap_closures;
                let all_sigs: &[(u32, Ty, bool)] = &pool.all_wave_sigs;
                let all_opaques: &[(u32, Ty)] = &pool.all_opaques;
                let main_delta: &WorkerWorldDelta = &pool.main_delta;
                let mut safe_consts: Vec<(u32, crate::world::ConstVal)> = Vec::new();
                if world.const_values.len() > pool.snap_consts_len {
                    safe_consts = world
                        .const_values
                        .iter()
                        .filter(|&(&d, v)| d < snap_defs && !const_val_refs_ge(v, snap_defs, main_delta.base_tys))
                        .map(|(&d, v)| (d, v.clone()))
                        .collect();
                }
                let main_const_values = std::sync::Arc::clone(&world.const_values);
                let next = AtomicUsize::new(0);
                let abort = AtomicBool::new(false);
                let items_ref: &Items = items;
                let active_count = check_workers.min(pool.capacity);
                let mut worker_slots: Vec<(CheckWorkerOut, u32, usize)> =
                    (0..active_count).map(|_| (CheckWorkerOut::default(), 0, 0)).collect();
                let mut run_slots: Vec<(CheckWorkerState, CheckWorkerOut, u32, usize)> = pool.workers[..active_count]
                    .iter_mut()
                    .map(|w| {
                        (
                            w.take().expect("pre-initialized check worker state"),
                            CheckWorkerOut::default(),
                            0,
                            0,
                        )
                    })
                    .collect();
                crate::pool::run_workers_mut(&mut run_slots, |_, (st, out, cl_before, cl_after)| {
                    if st.synced_sigs < all_sigs.len() {
                        if st.main_memo.len() < main_delta.kind.len() {
                            st.main_memo.resize(main_delta.kind.len(), Ty::NONE);
                        }
                        for &(sd, sty, has_self) in &all_sigs[st.synced_sigs..] {
                            let w_ty = st.world.translate_ty_from_delta(main_delta, sty, &mut st.main_memo);
                            st.world.def_ty[sd as usize] = w_ty;
                            st.world.def_has_self.set(sd, has_self);
                        }
                        st.synced_sigs = all_sigs.len();
                    }
                    if st.synced_opaques < all_opaques.len() {
                        if st.main_memo.len() < main_delta.kind.len() {
                            st.main_memo.resize(main_delta.kind.len(), Ty::NONE);
                        }
                        for &(od, oty) in &all_opaques[st.synced_opaques..] {
                            let w_ty = st.world.translate_ty_from_delta(main_delta, oty, &mut st.main_memo);
                            std::sync::Arc::make_mut(&mut st.world.opaque_concrete).insert(od, w_ty);
                        }
                        st.synced_opaques = all_opaques.len();
                    }
                    if !safe_consts.is_empty() {
                        let missing = safe_consts.iter().any(|(d, _)| !st.world.const_values.contains_key(d));
                        if missing {
                            let cv = std::sync::Arc::make_mut(&mut st.world.const_values);
                            for (d, v) in &safe_consts {
                                cv.entry(*d).or_insert_with(|| v.clone());
                            }
                        }
                    }
                    *cl_before = st.world.closures.len() as u32;
                    let mut scratch = crate::pool::take_check_scratch();
                    loop {
                        if fail_fast && abort.load(Ordering::Relaxed) {
                            break;
                        }
                        let pos = next.fetch_add(1, Ordering::Relaxed);
                        if pos >= order.len() {
                            break;
                        }
                        let job_idx = order[pos].0;
                        let def = to_check[job_idx];
                        let c0 = st.world.closures.len() as u32;
                        let mut cx = Cx::new_with_scratch(&mut st.world, items_ref, def, scratch);
                        let res = cx.check_fn();
                        let (t, s) = cx.into_parts();
                        scratch = s;
                        let c1 = st.world.closures.len() as u32;
                        if res.is_err() && fail_fast {
                            abort.store(true, Ordering::Relaxed);
                        }
                        out.jobs.push((job_idx, def, c0, c1, res.map(|()| t)));
                    }
                    crate::pool::put_check_scratch(scratch);
                    *cl_after = st.world.closures.len();
                    let slice = st.world.extract_delta_slice(st.prev_tys, st.prev_defs, st.prev_dyns, st.prev_syms);
                    st.prev_tys = st.world.tys.len() as u32;
                    st.prev_defs = st.world.def_kind.len() as u32;
                    st.prev_dyns = st.world.ext.dyn_hashes.len() as u32;
                    st.prev_syms = st.world.syms.len() as u32;
                    out.delta = Some(slice);
                    out.extern_closure_syms = collect_worker_extern_closure_syms(&st.world, *cl_before);
                    out.closures = st.world.closures[*cl_before as usize..].to_vec();
                    if st.world.ext.adt_loaded.len() > st.prev_adt_loaded_len {
                        st.prev_adt_loaded_len = st.world.ext.adt_loaded.len();
                        let mut adts: Vec<u32> = Vec::new();
                        for (&d, &ok) in &st.world.ext.adt_loaded {
                            if ok && st.reported_adts.insert(d) {
                                adts.push(d);
                            }
                        }
                        adts.sort_unstable();
                        out.loaded_adts = adts;
                    }
                    if !std::sync::Arc::ptr_eq(&st.world.const_values, &main_const_values) {
                        let mut consts: Vec<(u32, crate::world::ConstVal)> = st
                            .world
                            .const_values
                            .iter()
                            .filter(|(d, _)| !main_const_values.contains_key(d))
                            .map(|(&d, v)| (d, v.clone()))
                            .collect();
                        consts.sort_by_key(|(d, _)| *d);
                        out.const_values = consts;
                    }
                });
                drop(_check_lease);
                for (wi, (st, out, cl_before, cl_after)) in run_slots.into_iter().enumerate() {
                    pool.workers[wi] = Some(st);
                    worker_slots[wi] = (out, cl_before, cl_after);
                }
                for (wi, (out, _, cl_after)) in worker_slots.iter_mut().enumerate() {
                    if let Some(slice) = out.delta.take() {
                        pool.deltas[wi].append(slice);
                    }
                    let dlen = pool.deltas[wi].kind.len();
                    if pool.memos[wi].len() < dlen {
                        pool.memos[wi].resize(dlen, Ty::NONE);
                    }
                    let clen = cl_after.saturating_sub(snap_closures as usize);
                    if pool.cmaps[wi].len() < clen {
                        pool.cmaps[wi].resize(clen, NONE);
                    }
                }
                let mut job_loc: Vec<Option<(usize, usize)>> = vec![None; to_check.len()];
                let mut any_failed_closure = false;
                for (wi, (out, _, _)) in worker_slots.iter().enumerate() {
                    for (ji, &(job_idx, _, _, _, ref res)) in out.jobs.iter().enumerate() {
                        job_loc[job_idx] = Some((wi, ji));
                        if res.is_err() {
                            any_failed_closure = true;
                        }
                    }
                }
                let mut adt_hashes: Vec<u128> = Vec::new();
                for (wi, (out, _, _)) in worker_slots.iter().enumerate() {
                    let delta = &pool.deltas[wi];
                    for &adt in &out.loaded_adts {
                        let m_adt = world.translate_def_from_delta(delta, adt);
                        if let Some(&h) = world.def_hash.get(&m_adt) {
                            adt_hashes.push(h);
                        } else if let Some(&(rec_id, row)) = world.ext.def_src.get(&m_adt) {
                            adt_hashes.push(world.ext.recs[rec_id as usize].def_hash(row));
                        } else {
                            world.load_adt(m_adt);
                        }
                    }
                }
                adt_hashes.sort_unstable();
                adt_hashes.dedup();
                for h in adt_hashes {
                    if let Some(m_adt) = world.def_for_hash(h) {
                        world.load_adt(m_adt);
                    }
                }
                let mut merged_consts: Vec<(u32, crate::world::ConstVal)> = Vec::new();
                for (wi, (out, _, _)) in worker_slots.iter().enumerate() {
                    let delta = &pool.deltas[wi];
                    for (d, val) in &out.const_values {
                        let md = world.translate_def_from_delta(delta, *d);
                        if !world.const_values.contains_key(&md) {
                            let mut v = val.clone();
                            translate_const_val_from_delta(world, delta, &mut v);
                            merged_consts.push((md, v));
                        }
                    }
                }
                let had_new_consts = !merged_consts.is_empty();
                merged_consts.sort_by_key(|(d, _)| *d);
                if !merged_consts.is_empty() {
                    let cv = std::sync::Arc::make_mut(&mut world.const_values);
                    for (md, v) in merged_consts {
                        cv.entry(md).or_insert(v);
                    }
                }
                if any_failed_closure {
                    pool.had_failed_closure = true;
                }
                for (wi, (out, cl_before, _)) in worker_slots.iter().enumerate() {
                    merge_worker_extern_closures(
                        world,
                        &pool.deltas[wi],
                        snap_closures,
                        *cl_before,
                        &out.closures,
                        &out.extern_closure_syms,
                        &mut pool.cmaps[wi],
                        &mut pool.memos[wi],
                    );
                }
                let use_par_translate = !fail_fast && !pool.had_failed_closure && active_count >= 2 && to_check.len() >= 16;
                if use_par_translate {
                    for &loc in &job_loc {
                        let Some((wi, ji)) = loc else {
                            continue;
                        };
                        let (out, cl_before, _) = &worker_slots[wi];
                        let (_, _, c0, c1, ref outcome) = out.jobs[ji];
                        if outcome.is_ok() && c1 > c0 {
                            merge_worker_closure_range(
                                world,
                                &pool.deltas[wi],
                                snap_closures,
                                *cl_before,
                                c0,
                                c1,
                                &out.closures,
                                &mut pool.cmaps[wi],
                                &mut pool.memos[wi],
                            );
                        }
                    }
                    for wi in 0..active_count {
                        let delta = &pool.deltas[wi];
                        let memo = &mut pool.memos[wi];
                        let cmap = &pool.cmaps[wi];
                        let cl = if cmap.is_empty() {
                            None
                        } else {
                            Some((snap_closures, cmap.as_slice()))
                        };
                        let dmap = &mut pool.dmaps[wi];
                        let dstart = dmap.len();
                        let dend = delta.new_def_hashes.len();
                        if dend > dstart {
                            dmap.reserve(dend - dstart);
                            for i in dstart..dend {
                                dmap.push(world.translate_def_from_delta(delta, delta.base_defs + i as u32));
                            }
                        }
                        let smap = &mut pool.smaps[wi];
                        let sstart = smap.len();
                        let send = delta.new_syms.len();
                        if send > sstart {
                            smap.reserve(send - sstart);
                            for i in sstart..send {
                                smap.push(world.translate_sym_from_delta(delta, delta.base_syms + i as u32));
                            }
                        }
                        let tstart = pool.ty_translated[wi];
                        let tend = delta.kind.len();
                        for rel in tstart..tend {
                            if memo[rel].is_none() {
                                world.translate_ty_from_delta_with_closures(delta, cl, Ty(delta.base_tys + rel as u32), memo);
                            }
                        }
                        pool.ty_translated[wi] = tend;
                    }
                    let memos_ref = &pool.memos[..active_count];
                    let cmaps_ref = &pool.cmaps[..active_count];
                    let deltas_ref = &pool.deltas[..active_count];
                    let def_maps_ref = &pool.dmaps[..active_count];
                    let sym_maps_ref = &pool.smaps[..active_count];
                    let mut par_items: Vec<(_, Vec<u32>)> = worker_slots
                        .iter_mut()
                        .map(|(out, _, _)| (std::mem::take(&mut out.jobs), Vec::new()))
                        .collect();
                    let def_kind_ref = &world.def_kind;
                    let def_parent_ref = &world.def_parent;
                    let def_src_ref = &world.ext.def_src;
                    let adt_loaded_ref = &world.ext.adt_loaded;
                    crate::pool::run_workers_mut(&mut par_items, |wi, (jobs, unloaded_adts)| {
                        let delta = &deltas_ref[wi];
                        let ty_map = &memos_ref[wi];
                        let def_map = &def_maps_ref[wi];
                        let sym_map = &sym_maps_ref[wi];
                        let cmap = &cmaps_ref[wi];
                        for (_, _, _, _, outcome) in jobs.iter_mut() {
                            if let Ok(tc) = outcome {
                                translate_typeck_readonly(
                                    delta.base_tys,
                                    delta.base_defs,
                                    delta.base_syms,
                                    snap_closures,
                                    ty_map,
                                    def_map,
                                    sym_map,
                                    cmap,
                                    tc,
                                );
                                if !def_src_ref.is_empty() {
                                    for res in &tc.res {
                                        if let Res::Def(def) = *res
                                            && (def as usize) < def_kind_ref.len()
                                        {
                                            let adt = match def_kind_ref[def as usize] {
                                                DefKind::Struct | DefKind::Enum | DefKind::Union => def,
                                                DefKind::Variant => def_parent_ref[def as usize],
                                                _ => NONE,
                                            };
                                            if adt != NONE && def_src_ref.contains_key(&adt) && !adt_loaded_ref.contains_key(&adt) {
                                                unloaded_adts.push(adt);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    });
                    let mut extra_adts: Vec<u32> = Vec::new();
                    for (wi, (jobs, adts)) in par_items.into_iter().enumerate() {
                        worker_slots[wi].0.jobs = jobs;
                        extra_adts.extend_from_slice(&adts);
                    }
                    if !extra_adts.is_empty() {
                        extra_adts.sort_unstable();
                        extra_adts.dedup();
                        for adt in extra_adts {
                            world.load_adt(adt);
                        }
                    }
                }
                let mut retry_scratch = None;
                for loc in job_loc {
                    let Some((wi, ji)) = loc else {
                        continue;
                    };
                    let (out, cl_before, _) = &mut worker_slots[wi];
                    let (_, def, c0, c1, outcome) = std::mem::replace(&mut out.jobs[ji], (0, 0, 0, 0, Err(Error::Missing(String::new()))));
                    let delta = &pool.deltas[wi];
                    let memo = &mut pool.memos[wi];
                    let cmap = &mut pool.cmaps[wi];
                    match outcome {
                        Ok(mut tc) => {
                            if !use_par_translate {
                                merge_worker_closure_range(world, delta, snap_closures, *cl_before, c0, c1, &out.closures, cmap, memo);
                                translate_typeck_from_delta(world, delta, snap_closures, cmap, &mut tc, memo);
                            }
                            let idx = def as usize;
                            if idx >= checked_map.len() {
                                checked_map.resize_with(idx + 1, || None);
                            }
                            if checked_map[idx].is_none() {
                                *checked_count += 1;
                            }
                            checked_map[idx] = Some(tc);
                            scan_defs.push(def);
                        }
                        Err(worker_err) => {
                            if had_new_consts {
                                let scratch = retry_scratch.take().unwrap_or_else(crate::pool::take_check_scratch);
                                let mut cx = Cx::new_with_scratch(world, items, def, scratch);
                                let retry_res = cx.check_fn();
                                let (t, s) = cx.into_parts();
                                retry_scratch = Some(s);
                                match retry_res {
                                    Ok(()) => {
                                        let idx = def as usize;
                                        if idx >= checked_map.len() {
                                            checked_map.resize_with(idx + 1, || None);
                                        }
                                        if checked_map[idx].is_none() {
                                            *checked_count += 1;
                                        }
                                        checked_map[idx] = Some(t);
                                        scan_defs.push(def);
                                    }
                                    Err(error) => {
                                        if strict {
                                            panic_strict(
                                                crate_name_for_diag,
                                                "check",
                                                &world.path(def),
                                                &format_error_span(items, def, &error),
                                                &error,
                                            );
                                        }
                                        refused.push((world.path(def), error));
                                        if fail_fast {
                                            stopped = true;
                                            break;
                                        }
                                    }
                                }
                            } else {
                                if strict {
                                    panic_strict(
                                        crate_name_for_diag,
                                        "check",
                                        &world.path(def),
                                        &format_error_span(items, def, &worker_err),
                                        &worker_err,
                                    );
                                }
                                refused.push((world.path(def), worker_err));
                                if fail_fast {
                                    stopped = true;
                                    break;
                                }
                            }
                        }
                    }
                }
                if let Some(s) = retry_scratch {
                    crate::pool::put_check_scratch(s);
                }
            }
            if let (Some(cache), Some(env)) = (verdict_cache.as_deref_mut(), verdict_env.as_mut()) {
                for def in checked_now {
                    if def < local_defs_end
                        && let Some(tc) = checked_map.get(def as usize).and_then(Option::as_ref)
                    {
                        crate::verdict::record_verdict(cache, world, items, env, def, tc);
                    }
                }
            }
        }

        if !stopped {
            scan_defs.sort_unstable();
            scan_defs.dedup();
            for def in scan_defs {
                if let Some(tc) = checked_map.get(def as usize).and_then(Option::as_ref) {
                    reach.scan_typeck(world, items, tc);
                }
            }
        }
    }
    if let Some(pool) = check_pool.take() {
        pool.retire();
    }
    reach
}
pub fn normalize_sysroot_source(src: &str) -> String {
    use nanorust_syntax::{Edition, T, Tokens, lex};
    let mut tokens = Tokens::default();
    lex(src, Edition::E2024, &mut tokens);
    let n = tokens.kind.len();
    let mut out = String::with_capacity(src.len());
    let mut cursor = 0usize;
    let mut i = 0usize;
    let mut stub_id = 0usize;
    let tok_text = |idx: usize| -> &str { &src[tokens.start[idx] as usize..tokens.end[idx] as usize] };
    let match_close = |open_idx: usize, open_k: T, close_k: T| -> Option<usize> {
        let mut depth = 0usize;
        let mut j = open_idx;
        while j < n {
            if tokens.kind[j] == open_k {
                depth += 1;
            } else if tokens.kind[j] == close_k {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(j);
                }
            }
            j += 1;
        }
        None
    };
    while i < n {
        let k = tokens.kind[i];
        if k.is_doc() {
            out.push_str(&src[cursor..tokens.start[i] as usize]);
            out.push(' ');
            cursor = tokens.end[i] as usize;
            i += 1;
            continue;
        }
        if k == T::KwType
            && i + 4 < n
            && tokens.kind[i + 1] == T::Ident
            && tok_text(i + 1) == "Infallible"
            && tokens.kind[i + 2] == T::Eq
            && tokens.kind[i + 3] == T::Bang
            && tokens.kind[i + 4] == T::Semi
        {
            out.push_str(&src[cursor..tokens.start[i] as usize]);
            out.push_str("enum Infallible {}");
            cursor = tokens.end[i + 4] as usize;
            i += 5;
            continue;
        }
        if k == T::KwType
            && i + 4 < n
            && tokens.kind[i + 1] == T::Ident
            && tok_text(i + 1) == "Error"
            && tokens.kind[i + 2] == T::Eq
            && tokens.kind[i + 3] == T::Bang
            && tokens.kind[i + 4] == T::Semi
        {
            out.push_str(&src[cursor..tokens.start[i] as usize]);
            out.push_str("type Error = crate::convert::Infallible;");
            cursor = tokens.end[i + 4] as usize;
            i += 5;
            continue;
        }
        if k == T::Ident
            && tok_text(i) == "Result"
            && i + 5 < n
            && tokens.kind[i + 1] == T::Lt
            && tokens.kind[i + 2] == T::KwSelfType
            && tokens.kind[i + 3] == T::Comma
            && tokens.kind[i + 4] == T::Bang
            && tokens.kind[i + 5] == T::Gt
        {
            out.push_str(&src[cursor..tokens.start[i] as usize]);
            out.push_str("Result<Self, crate::convert::Infallible>");
            cursor = tokens.end[i + 5] as usize;
            i += 6;
            continue;
        }
        if k == T::Ident
            && tok_text(i) == "pattern_type"
            && i + 2 < n
            && tokens.kind[i + 1] == T::Bang
            && tokens.kind[i + 2] == T::OpenParen
            && let Some(close) = match_close(i + 2, T::OpenParen, T::CloseParen)
        {
            let mut is_idx = None;
            let mut depth = 0usize;
            let mut j = i + 3;
            while j < close {
                let jk = tokens.kind[j];
                if jk.is_open() {
                    depth += 1;
                } else if jk.is_close() {
                    depth = depth.saturating_sub(1);
                } else if depth == 0 && jk == T::Ident && tok_text(j) == "is" {
                    is_idx = Some(j);
                    break;
                }
                j += 1;
            }
            if let Some(is_tok) = is_idx
                && is_tok > i + 3
            {
                let mut start_tok = i;
                while start_tok >= 2 {
                    let prev1 = tokens.kind[start_tok - 1];
                    let prev2 = tokens.kind[start_tok - 2];
                    if tok_text(start_tok - 1) == "::" && (prev2.is_ident_like() || prev2 == T::KwCrate) {
                        start_tok -= 2;
                    } else if start_tok >= 3
                        && prev1 == T::Colon
                        && prev2 == T::Colon
                        && (tokens.kind[start_tok - 3].is_ident_like() || tokens.kind[start_tok - 3] == T::KwCrate)
                    {
                        start_tok -= 3;
                    } else {
                        break;
                    }
                }
                let start_byte = (tokens.start[start_tok] as usize).max(cursor);
                let ty_str = src[tokens.start[i + 3] as usize..tokens.start[is_tok] as usize].trim();
                let pat_str = src[tokens.end[is_tok] as usize..tokens.start[close] as usize].trim();
                let repl = if pat_str == "!null"
                    && let Some(rest) = ty_str.strip_prefix("*const ")
                {
                    format!("&'static {}", rest.trim())
                } else if pat_str == "!null"
                    && let Some(rest) = ty_str.strip_prefix("*mut ")
                {
                    format!("&'static mut {}", rest.trim())
                } else {
                    ty_str.to_string()
                };
                out.push_str(&src[cursor..start_byte]);
                out.push_str(&repl);
                cursor = tokens.end[close] as usize;
                i = close + 1;
                continue;
            }
        }
        if k == T::Dollar
            && i + 2 < n
            && tokens.kind[i + 1] == T::OpenBrace
            && tok_text(i + 2) == "concat"
            && let Some(close) = match_close(i + 1, T::OpenBrace, T::CloseBrace)
        {
            out.push_str(&src[cursor..tokens.start[i] as usize]);
            out.push_str("__nr_mve_concat");
            cursor = tokens.end[close] as usize;
            i = close + 1;
            continue;
        }
        if k == T::Ident
            && tok_text(i) == "maybe_tuple_doc"
            && i + 2 < n
            && tokens.kind[i + 1] == T::Bang
            && tokens.kind[i + 2] == T::OpenBrace
            && let Some(close) = match_close(i + 2, T::OpenBrace, T::CloseBrace)
        {
            let mut at_idx = None;
            let mut depth = 0usize;
            let mut j = i + 3;
            while j < close {
                let jk = tokens.kind[j];
                if jk.is_open() {
                    depth += 1;
                } else if jk.is_close() {
                    depth = depth.saturating_sub(1);
                } else if depth == 0 && jk == T::At {
                    at_idx = Some(j);
                    break;
                }
                j += 1;
            }
            if let Some(at_tok) = at_idx {
                let inner = &src[tokens.end[at_tok] as usize..tokens.start[close] as usize];
                out.push_str(&src[cursor..tokens.start[i] as usize]);
                if !inner.contains("${count(") {
                    out.push_str(&normalize_sysroot_source(inner));
                }
                cursor = tokens.end[close] as usize;
                i = close + 1;
                continue;
            }
        }
        if k == T::Ident
            && matches!(tok_text(i), "lexical_partial_cmp" | "lexical_ord" | "lexical_chain" | "lexical_cmp")
            && i + 2 < n
            && tokens.kind[i + 1] == T::Bang
            && tokens.kind[i + 2] == T::OpenParen
            && let Some(close) = match_close(i + 2, T::OpenParen, T::CloseParen)
            && src[tokens.start[i + 2] as usize..tokens.end[close] as usize].contains("${ignore(")
        {
            out.push_str(&src[cursor..tokens.start[i] as usize]);
            out.push_str("loop {}");
            cursor = tokens.end[close] as usize;
            i = close + 1;
            continue;
        }
        if k == T::Dollar
            && i + 1 < n
            && tokens.kind[i + 1] == T::OpenParen
            && let Some(close) = match_close(i + 1, T::OpenParen, T::CloseParen)
        {
            let rep_slice = &src[tokens.start[i + 1] as usize..tokens.end[close] as usize];
            if rep_slice.contains("${ignore(") && rep_slice.contains("${index(") {
                let mut end_tok = close;
                if end_tok + 3 < n
                    && ((tok_text(end_tok + 1) == "&" && tok_text(end_tok + 2) == "&")
                        || (tok_text(end_tok + 1) == "|" && tok_text(end_tok + 2) == "|"))
                    && matches!(tokens.kind[end_tok + 3], T::Plus | T::Star)
                {
                    end_tok += 3;
                } else if end_tok + 2 < n
                    && matches!(tok_text(end_tok + 1), "&&" | "||" | ",")
                    && matches!(tokens.kind[end_tok + 2], T::Plus | T::Star)
                {
                    end_tok += 2;
                } else if end_tok + 1 < n && matches!(tokens.kind[end_tok + 1], T::Plus | T::Star | T::Question) {
                    end_tok += 1;
                }
                out.push_str(&src[cursor..tokens.start[i] as usize]);
                out.push_str("loop {}");
                cursor = tokens.end[end_tok] as usize;
                i = end_tok + 1;
                continue;
            }
            if close == i + 4
                && tokens.kind[i + 2] == T::Dollar
                && (tokens.kind[i + 3] == T::KwConst || tok_text(i + 3) == "const")
                && close + 2 < n
                && tokens.kind[close + 1] == T::Question
                && matches!(tokens.kind[close + 2], T::KwImpl | T::KwTrait | T::KwUnsafe)
            {
                out.push_str(&src[cursor..tokens.start[i] as usize]);
                cursor = tokens.end[close + 1] as usize;
                i = close + 2;
                continue;
            }
            if close == i + 6
                && tokens.kind[i + 2] == T::OpenBracket
                && tokens.kind[i + 3] == T::Dollar
                && (tokens.kind[i + 4] == T::KwConst || tok_text(i + 4) == "const")
                && tokens.kind[i + 5] == T::CloseBracket
                && close + 1 < n
                && tokens.kind[close + 1] == T::Question
            {
                out.push_str(&src[cursor..tokens.start[i] as usize]);
                out.push(' ');
                cursor = tokens.end[close + 1] as usize;
                i = close + 2;
                continue;
            }
        }
        if k == T::Pound && i + 2 < n && tokens.kind[i + 1] == T::OpenBracket {
            let attr_ident = tok_text(i + 2);
            let always_strip = matches!(attr_ident, "rustc_assert_variance" | "may_dangle" | "pointee")
                || (attr_ident == "lint"
                    && ((i + 4 < n && tok_text(i + 3) == "::" && tok_text(i + 4) == "panics_when_zero")
                        || (i + 5 < n && tok_text(i + 3) == ":" && tok_text(i + 4) == ":" && tok_text(i + 5) == "panics_when_zero")));
            let generic_param_attr =
                matches!(attr_ident, "unstable" | "stable" | "cfg_attr") && i > 0 && matches!(tokens.kind[i - 1], T::Lt | T::Comma);
            if (always_strip || generic_param_attr)
                && let Some(close) = match_close(i + 1, T::OpenBracket, T::CloseBracket)
            {
                let do_strip = always_strip
                    || (close + 2 < n
                        && tokens.kind[close + 1] == T::Ident
                        && matches!(tokens.kind[close + 2], T::Colon | T::Eq | T::Comma | T::Gt));
                if do_strip {
                    out.push_str(&src[cursor..tokens.start[i] as usize]);
                    out.push(' ');
                    cursor = tokens.end[close] as usize;
                    i = close + 1;
                    continue;
                }
            }
        }
        if k == T::OpenBracket && i + 2 < n && tokens.kind[i + 1] == T::KwConst && tokens.kind[i + 2] == T::CloseBracket {
            out.push_str(&src[cursor..tokens.start[i] as usize]);
            out.push(' ');
            cursor = tokens.end[i + 2] as usize;
            i += 3;
            continue;
        }
        if k == T::KwImpl
            && i + 1 < n
            && tokens.kind[i + 1] == T::OpenParen
            && let Some(close) = match_close(i + 1, T::OpenParen, T::CloseParen)
        {
            let mut look = close + 1;
            while look < n && matches!(tokens.kind[look], T::KwConst | T::KwUnsafe) {
                look += 1;
            }
            if look < n && tokens.kind[look] == T::KwTrait {
                out.push_str(&src[cursor..tokens.start[i] as usize]);
                cursor = tokens.end[close] as usize;
                i = close + 1;
                continue;
            }
        }
        if k == T::KwConst && i + 1 < n {
            let next = tokens.kind[i + 1];
            let next2 = tokens.kind.get(i + 2).copied();
            if next == T::KwTrait || next == T::KwImpl || (next == T::KwUnsafe && matches!(next2, Some(T::KwTrait | T::KwImpl))) {
                out.push_str(&src[cursor..tokens.start[i] as usize]);
                cursor = tokens.end[i] as usize;
                i += 1;
                continue;
            }
        }
        if k == T::KwUnsafe && i + 2 < n && tokens.kind[i + 1] == T::KwConst && matches!(tokens.kind[i + 2], T::KwImpl | T::KwTrait) {
            out.push_str(&src[cursor..tokens.start[i + 1] as usize]);
            cursor = tokens.end[i + 1] as usize;
            i += 2;
            continue;
        }
        if k == T::KwImpl && i + 1 < n && tokens.kind[i + 1] == T::KwConst {
            out.push_str(&src[cursor..tokens.start[i + 1] as usize]);
            cursor = tokens.end[i + 1] as usize;
            i += 2;
            continue;
        }
        if k == T::Ident
            && i >= 2
            && tokens.kind[i - 1] == T::OpenBracket
            && tokens.kind[i - 2] == T::Pound
            && tok_text(i) == "derive_const"
        {
            out.push_str(&src[cursor..tokens.start[i] as usize]);
            out.push_str("derive");
            cursor = tokens.end[i] as usize;
            i += 1;
            continue;
        }
        if tok_text(i) == "final" {
            let mut look = i + 1;
            while look < n && matches!(tokens.kind[look], T::KwConst | T::KwUnsafe | T::KwAsync) {
                look += 1;
            }
            if look < n && tokens.kind[look] == T::KwFn {
                out.push_str(&src[cursor..tokens.start[i] as usize]);
                cursor = tokens.end[i] as usize;
                i += 1;
                continue;
            }
        }
        if k == T::Star && i + 2 < n && matches!(tokens.kind[i + 1], T::KwConst | T::KwMut) && tokens.kind[i + 2] == T::KwImpl {
            let mut j = i + 3;
            while j < n && !matches!(tokens.kind[j], T::Comma | T::CloseParen | T::Semi | T::OpenBrace | T::Minus) {
                j += 1;
            }
            out.push_str(&src[cursor..tokens.start[i + 2] as usize]);
            out.push_str("()");
            cursor = tokens.start[j] as usize;
            i = j;
            continue;
        }
        if k == T::KwTrait && i + 1 < n && tokens.kind[i + 1].is_ident_like() {
            let mut j = i + 2;
            if j < n && tokens.kind[j] == T::Lt {
                let mut depth = 0usize;
                while j < n {
                    if tokens.kind[j] == T::Lt {
                        depth += 1;
                    } else if tokens.kind[j] == T::Gt {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            j += 1;
                            break;
                        }
                    }
                    j += 1;
                }
            }
            if j < n && tokens.kind[j] == T::Eq {
                let mut semi = j + 1;
                while semi < n && tokens.kind[semi] != T::Semi && tokens.kind[semi] != T::OpenBrace {
                    semi += 1;
                }
                if semi < n && tokens.kind[semi] == T::Semi {
                    out.push_str(&src[cursor..tokens.start[j] as usize]);
                    out.push(':');
                    out.push_str(&src[tokens.end[j] as usize..tokens.start[semi] as usize]);
                    out.push_str(" {}");
                    cursor = tokens.end[semi] as usize;
                    i = semi + 1;
                    continue;
                }
            }
        }
        if k == T::KwPub {
            let mut m = i + 1;
            if m < n
                && tokens.kind[m] == T::OpenParen
                && let Some(c) = match_close(m, T::OpenParen, T::CloseParen)
            {
                m = c + 1;
            }
            if m < n
                && (tokens.kind[m] == T::KwMacro || (tokens.kind[m] == T::Ident && tok_text(m) == "macro"))
                && m + 1 < n
                && tokens.kind[m + 1].is_ident_like()
                && (m + 2 >= n || tokens.kind[m + 2] != T::Bang)
            {
                let mut b = m + 2;
                if b < n
                    && tokens.kind[b] == T::OpenParen
                    && let Some(c) = match_close(b, T::OpenParen, T::CloseParen)
                {
                    b = c + 1;
                }
                if b < n
                    && tokens.kind[b] == T::OpenBrace
                    && let Some(close) = match_close(b, T::OpenBrace, T::CloseBrace)
                {
                    out.push_str(&src[cursor..tokens.start[i] as usize]);
                    stub_id += 1;
                    out.push_str(&format!("mod __nr_mac_{stub_id} {{}}"));
                    cursor = tokens.end[close] as usize;
                    i = close + 1;
                    continue;
                }
            }
        }
        if (k == T::KwMacro || (k == T::Ident && tok_text(i) == "macro"))
            && (i == 0 || !matches!(tokens.kind[i - 1], T::KwPub | T::CloseParen))
            && i + 2 < n
            && tokens.kind[i + 1].is_ident_like()
            && tokens.kind[i + 2] == T::OpenBrace
            && let Some(close) = match_close(i + 2, T::OpenBrace, T::CloseBrace)
        {
            let mut depth = 0usize;
            let mut rewritten = String::new();
            let mut rcur = tokens.start[i + 2] as usize;
            let mut j = i + 3;
            let mut has_arrow = false;
            while j < close {
                let jk = tokens.kind[j];
                if jk.is_open() {
                    depth += 1;
                } else if jk.is_close() {
                    depth = depth.saturating_sub(1);
                } else if depth == 0 && jk == T::Eq && j + 1 < close && tokens.kind[j + 1] == T::Gt {
                    has_arrow = true;
                } else if depth == 0 && jk == T::Comma {
                    rewritten.push_str(&src[rcur..tokens.start[j] as usize]);
                    rewritten.push(';');
                    rcur = tokens.end[j] as usize;
                }
                j += 1;
            }
            if has_arrow {
                rewritten.push_str(&src[rcur..tokens.end[close] as usize]);
                out.push_str(&src[cursor..tokens.start[i] as usize]);
                out.push_str("macro_rules! ");
                out.push_str(tok_text(i + 1));
                out.push(' ');
                out.push_str(&rewritten);
                cursor = tokens.end[close] as usize;
                i = close + 1;
                continue;
            }
        }
        i += 1;
    }
    out.push_str(&src[cursor..]);
    out
}

pub fn default_sysroot_cfg(target_os: &str, target_family: &str, target_arch: &str) -> Vec<(String, Option<String>)> {
    let mut cfg = vec![
        ("debug_assertions".to_string(), None),
        ("overflow_checks".to_string(), None),
        ("ub_checks".to_string(), None),
        ("target_thread_local".to_string(), None),
        ("target_has_atomic".to_string(), None),
        ("target_has_atomic_load_store".to_string(), None),
        ("target_has_atomic_equal_alignment".to_string(), None),
        ("target_os".to_string(), Some(target_os.to_string())),
        ("target_family".to_string(), Some(target_family.to_string())),
        ("target_arch".to_string(), Some(target_arch.to_string())),
        ("target_env".to_string(), Some("gnu".to_string())),
        ("target_abi".to_string(), Some(String::new())),
        ("target_vendor".to_string(), Some("unknown".to_string())),
        ("target_endian".to_string(), Some("little".to_string())),
        ("target_pointer_width".to_string(), Some("64".to_string())),
        (
            "target_c_char".to_string(),
            Some(
                if target_os == "linux" && target_arch == "aarch64" {
                    "u8"
                } else {
                    "i8"
                }
                .to_string(),
            ),
        ),
        ("target_c_short".to_string(), Some("i16".to_string())),
        ("target_c_int".to_string(), Some("i32".to_string())),
        ("target_c_long".to_string(), Some("i64".to_string())),
        ("target_c_longlong".to_string(), Some("i64".to_string())),
        ("target_c_float".to_string(), Some("f32".to_string())),
        ("target_c_double".to_string(), Some("f64".to_string())),
        ("panic".to_string(), Some("unwind".to_string())),
    ];
    if target_family == "unix" {
        cfg.push(("unix".to_string(), None));
    }
    for width in ["8", "16", "32", "64", "ptr"] {
        cfg.push(("target_has_atomic".to_string(), Some(width.to_string())));
        cfg.push(("target_has_atomic_load_store".to_string(), Some(width.to_string())));
        cfg.push(("target_has_atomic_equal_alignment".to_string(), Some(width.to_string())));
    }
    cfg.push(("target_has_atomic".to_string(), Some("cas".to_string())));
    if target_arch == "x86_64" {
        cfg.push(("target_feature".to_string(), Some("fxsr".to_string())));
        cfg.push(("target_feature".to_string(), Some("sse".to_string())));
        cfg.push(("target_feature".to_string(), Some("sse2".to_string())));
        cfg.push(("target_feature".to_string(), Some("x87".to_string())));
    } else if target_arch == "aarch64" {
        cfg.push(("target_feature".to_string(), Some("neon".to_string())));
    }
    cfg
}

pub fn build_crate_signatures_only(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
    extern_aliases: &BTreeMap<String, String>,
) -> R<ColdProgram> {
    let mut world = World::new();
    world.overflow_checks = config.overflow_checks;
    world.panic_symbols = std::sync::Arc::new(config.panic_symbols);
    if !deps.is_empty() {
        world
            .load_records(deps, None)
            .map_err(|_| Error::Unsupported("export record", u32::MAX))?;
        let mut layout_recs = Vec::new();
        for (idx, rec) in world.ext.recs.iter().enumerate() {
            if rec_has_valid_layouts(rec) {
                layout_recs.push(idx as u16);
            }
        }
        world.ext.layout_recs = std::sync::Arc::new(layout_recs);
    }
    register_extern_aliases(&mut world, extern_aliases);
    let mut items = Items {
        cfg: config.cfg,
        skip_keys: true,
        ..Items::default()
    };
    let root_node = root.file.ast.root();
    items.push_file(root, String::new());
    collect(&mut world, &mut items, 0, root_node, 0, load)?;
    let local_defs_end = world.def_kind.len() as u32;
    register_extern_aliases(&mut world, extern_aliases);
    crate::collect::materialize_pub_reexports(&mut world, &items, local_defs_end);
    collect_adt_reprs(&mut world, &items);
    lower_signatures(&mut world, &mut items)?;
    crate::collect::materialize_pub_reexports(&mut world, &items, local_defs_end);
    let signature_errors = items.signature_errors.iter().filter(|(d, _)| *d < local_defs_end).count();
    Ok(ColdProgram {
        world,
        items,
        module: nanorust_ir::Module::default(),
        precompiled: BTreeMap::new(),
        bodies: 0,
        checked: 0,
        lowered: 0,
        monomorphized: 0,
        unresolved_extern_calls: 0,
        unresolved_extern_counts: BTreeMap::new(),
        signature_errors,
        signature_error_indices: Vec::new(),
        refused: Vec::new(),
        verdict_hits: 0,
        verdict_misses: 0,
    })
}

fn collect_elf_defined_syms_pure(bytes: &[u8], out: &mut std::collections::BTreeSet<String>) {
    if bytes.len() < 64 || bytes[0..4] != [0x7f, b'E', b'L', b'F'] || bytes[4] != 2 || bytes[5] != 1 {
        return;
    }
    let read_u16 = |off: usize| -> Option<u16> {
        let s = bytes.get(off..off + 2)?;
        Some(u16::from_le_bytes([s[0], s[1]]))
    };
    let read_u32 = |off: usize| -> Option<u32> {
        let s = bytes.get(off..off + 4)?;
        Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    };
    let read_u64 = |off: usize| -> Option<u64> {
        let s = bytes.get(off..off + 8)?;
        Some(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
    };
    let Some(shoff) = read_u64(40).map(|v| v as usize) else {
        return;
    };
    let Some(shentsize) = read_u16(58).map(|v| v as usize) else {
        return;
    };
    let Some(shnum) = read_u16(60).map(|v| v as usize) else {
        return;
    };
    if shentsize < 64 {
        return;
    }
    for si in 0..shnum {
        let base = shoff.saturating_add(si.saturating_mul(shentsize));
        if read_u32(base + 4) != Some(2) {
            continue;
        }
        let (Some(sym_off), Some(sym_size), Some(str_idx)) = (
            read_u64(base + 24).map(|v| v as usize),
            read_u64(base + 32).map(|v| v as usize),
            read_u32(base + 40).map(|v| v as usize),
        ) else {
            continue;
        };
        let sym_ent = read_u64(base + 56).map_or(24, |v| (v as usize).max(24));
        if str_idx >= shnum {
            continue;
        }
        let str_base = shoff.saturating_add(str_idx.saturating_mul(shentsize));
        let (Some(str_off), Some(str_size)) = (
            read_u64(str_base + 24).map(|v| v as usize),
            read_u64(str_base + 32).map(|v| v as usize),
        ) else {
            continue;
        };
        let Some(strtab) = bytes.get(str_off..str_off.saturating_add(str_size)) else {
            continue;
        };
        let nsyms = sym_size / sym_ent;
        for idx in 1..nsyms {
            let soff = sym_off + idx * sym_ent;
            let (Some(st_name), Some(&st_info), Some(st_shndx)) =
                (read_u32(soff).map(|v| v as usize), bytes.get(soff + 4), read_u16(soff + 6))
            else {
                break;
            };
            let bind = st_info >> 4;
            let st_type = st_info & 0x0f;
            if (bind == 1 || bind == 2)
                && st_shndx != 0
                && st_type != 3
                && st_type != 4
                && let Some(tail) = strtab.get(st_name..)
            {
                let end = tail.iter().position(|&c| c == 0).unwrap_or(tail.len());
                if end > 0
                    && let Ok(name) = std::str::from_utf8(&tail[..end])
                {
                    out.insert(name.to_string());
                }
            }
        }
    }
}

fn collect_macho_defined_syms_pure(bytes: &[u8], out: &mut std::collections::BTreeSet<String>) {
    if bytes.len() < 32 || bytes[0..4] != [0xcf, 0xfa, 0xed, 0xfe] {
        return;
    }
    let read_u32 = |off: usize| -> Option<u32> {
        let s = bytes.get(off..off + 4)?;
        Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    };
    let Some(ncmds) = read_u32(16) else {
        return;
    };
    let mut off = 32usize;
    for _ in 0..ncmds {
        let (Some(cmd), Some(cmdsize)) = (read_u32(off), read_u32(off + 4)) else {
            break;
        };
        let cmdsize = cmdsize as usize;
        if cmdsize < 8 || off.saturating_add(cmdsize) > bytes.len() {
            break;
        }
        if cmd == 0x2 {
            let (Some(symoff), Some(nsyms), Some(stroff), Some(strsize)) =
                (read_u32(off + 8), read_u32(off + 12), read_u32(off + 16), read_u32(off + 20))
            else {
                return;
            };
            let Some(strtab) = bytes.get(stroff as usize..(stroff as usize).saturating_add(strsize as usize)) else {
                return;
            };
            for index in 0..nsyms as usize {
                let base = (symoff as usize).saturating_add(index.saturating_mul(16));
                let (Some(strx), Some(&n_type), Some(&n_sect)) = (read_u32(base), bytes.get(base + 4), bytes.get(base + 5)) else {
                    break;
                };
                let external = n_type & 0x01 != 0;
                let stab = n_type & 0xe0 != 0;
                let kind = n_type & 0x0e;
                if stab || !external || n_sect == 0 || !matches!(kind, 0x0e | 0x02) {
                    continue;
                }
                let Some(tail) = strtab.get(strx as usize..) else {
                    continue;
                };
                let end = tail.iter().position(|&c| c == 0).unwrap_or(tail.len());
                if let Ok(name) = std::str::from_utf8(&tail[..end]) {
                    let name = name.strip_prefix('_').unwrap_or(name);
                    if !name.is_empty() {
                        out.insert(name.to_string());
                    }
                }
            }
            return;
        }
        off = off.saturating_add(cmdsize);
    }
}

fn collect_rlib_defined_syms_pure(bytes: &[u8], out: &mut std::collections::BTreeSet<String>) {
    if bytes.len() < 8
        || &bytes[0..8]
            != b"!<arch>
"
    {
        return;
    }
    let mut pos = 8usize;
    while pos + 60 <= bytes.len() {
        let hdr = &bytes[pos..pos + 60];
        let size_str = std::str::from_utf8(&hdr[48..58]).unwrap_or("").trim();
        let Ok(size) = size_str.parse::<usize>() else {
            break;
        };
        let mut data_start = pos + 60;
        let data_end = data_start.saturating_add(size);
        if data_end > bytes.len() {
            break;
        }
        if let Some(rest) = hdr[0..16].strip_prefix(b"#1/")
            && let Ok(name_len) = std::str::from_utf8(rest).unwrap_or("").trim().parse::<usize>()
        {
            data_start = data_start.saturating_add(name_len);
            if data_start > data_end {
                break;
            }
        }
        let member = &bytes[data_start..data_end];
        if member.len() >= 64 && member[0..4] == [0x7f, b'E', b'L', b'F'] {
            collect_elf_defined_syms_pure(member, out);
        } else if member.len() >= 32 && member[0..4] == [0xcf, 0xfa, 0xed, 0xfe] {
            collect_macho_defined_syms_pure(member, out);
        }
        pos = data_end + (data_end & 1);
    }
}

#[derive(Clone, Debug)]
enum V0Path {
    CrateRoot(String),
    Nested {
        ns: u8,
        parent: Box<V0Path>,
        ident: String,
    },
    InherentImpl {
        impl_path: Box<V0Path>,
        self_ty: Box<V0Ty>,
    },
    TraitImpl {
        impl_path: Box<V0Path>,
        self_ty: Box<V0Ty>,
        trait_path: Box<V0Path>,
    },
    TraitDef,
    Generic {
        path: Box<V0Path>,
        args: Vec<V0Arg>,
    },
}

#[derive(Clone, Debug)]
enum V0Arg {
    Lifetime,
    Type(V0Ty),
    Const(Option<u64>),
}

#[derive(Clone, Debug)]
enum V0Ty {
    Prim(u8),
    Array(Box<V0Ty>, Option<u64>),
    Slice(Box<V0Ty>),
    Tuple(Vec<V0Ty>),
    Ref(bool, Box<V0Ty>),
    Ptr(bool, Box<V0Ty>),
    FnPtr(Vec<V0Ty>, Box<V0Ty>),
    Dyn,
    Path(Box<V0Path>),
}

struct V0Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> V0Parser<'a> {
    fn new(sym: &'a str) -> Option<Self> {
        let bytes = sym.as_bytes();
        if bytes.len() < 3 || bytes[0] != b'_' || bytes[1] != b'R' {
            return None;
        }
        let mut pos = 2usize;
        while pos < bytes.len() && bytes[pos].is_ascii_digit() {
            pos += 1;
        }
        Some(Self { bytes, pos })
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next(&mut self) -> Option<u8> {
        let b = self.bytes.get(self.pos).copied()?;
        self.pos += 1;
        Some(b)
    }

    fn parse_base62(&mut self) -> Option<u64> {
        if self.peek() == Some(b'_') {
            self.pos += 1;
            return Some(0);
        }
        let mut val = 0u64;
        let mut any = false;
        while let Some(b) = self.next() {
            if b == b'_' {
                return any.then(|| val.saturating_add(1));
            }
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u64,
                b'a'..=b'z' => (b - b'a' + 10) as u64,
                b'A'..=b'Z' => (b - b'A' + 36) as u64,
                _ => return None,
            };
            val = val.checked_mul(62)?.checked_add(d)?;
            any = true;
        }
        None
    }

    fn parse_disambiguator(&mut self) -> Option<u64> {
        if self.peek() == Some(b's') {
            self.pos += 1;
            self.parse_base62()
        } else {
            Some(0)
        }
    }

    fn parse_ident(&mut self) -> Option<String> {
        let _puny = if self.peek() == Some(b'u') {
            self.pos += 1;
            true
        } else {
            false
        };
        let mut len = 0usize;
        let mut digits = 0usize;
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() {
                len = len.checked_mul(10)?.checked_add((b - b'0') as usize)?;
                self.pos += 1;
                digits += 1;
            } else {
                break;
            }
        }
        if digits == 0 {
            return None;
        }
        if self.peek() == Some(b'_') {
            self.pos += 1;
        }
        let end = self.pos.checked_add(len)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        std::str::from_utf8(slice).ok().map(str::to_string)
    }

    fn parse_backref<T>(&mut self, depth: u32, f: impl FnOnce(&mut Self, u32) -> Option<T>) -> Option<T> {
        if depth > 32 {
            return None;
        }
        let off = self.parse_base62()? as usize;
        let target = 2usize.checked_add(off)?;
        if target >= self.pos || target >= self.bytes.len() {
            return None;
        }
        let saved = self.pos;
        self.pos = target;
        let res = f(self, depth + 1);
        self.pos = saved;
        res
    }

    fn parse_path(&mut self, depth: u32) -> Option<V0Path> {
        if depth > 32 {
            return None;
        }
        match self.next()? {
            b'C' => {
                self.parse_disambiguator()?;
                let ident = self.parse_ident()?;
                Some(V0Path::CrateRoot(ident))
            }
            b'M' => {
                self.parse_disambiguator()?;
                let impl_path = self.parse_path(depth + 1)?;
                let self_ty = self.parse_ty(depth + 1)?;
                Some(V0Path::InherentImpl {
                    impl_path: Box::new(impl_path),
                    self_ty: Box::new(self_ty),
                })
            }
            b'X' => {
                self.parse_disambiguator()?;
                let impl_path = self.parse_path(depth + 1)?;
                let self_ty = self.parse_ty(depth + 1)?;
                let trait_path = self.parse_path(depth + 1)?;
                Some(V0Path::TraitImpl {
                    impl_path: Box::new(impl_path),
                    self_ty: Box::new(self_ty),
                    trait_path: Box::new(trait_path),
                })
            }
            b'Y' => {
                let _self_ty = self.parse_ty(depth + 1)?;
                let _trait_path = self.parse_path(depth + 1)?;
                Some(V0Path::TraitDef)
            }
            b'N' => {
                let ns = self.next()?;
                let parent = self.parse_path(depth + 1)?;
                self.parse_disambiguator()?;
                let ident = self.parse_ident()?;
                Some(V0Path::Nested {
                    ns,
                    parent: Box::new(parent),
                    ident,
                })
            }
            b'I' => {
                let path = self.parse_path(depth + 1)?;
                let mut args = Vec::new();
                while self.peek() != Some(b'E') {
                    args.push(self.parse_arg(depth + 1)?);
                }
                self.next()?;
                Some(V0Path::Generic {
                    path: Box::new(path),
                    args,
                })
            }
            b'B' => self.parse_backref(depth, Self::parse_path),
            _ => None,
        }
    }

    fn parse_arg(&mut self, depth: u32) -> Option<V0Arg> {
        if depth > 32 {
            return None;
        }
        match self.peek()? {
            b'L' => {
                self.next()?;
                self.parse_base62()?;
                Some(V0Arg::Lifetime)
            }
            b'K' => {
                self.next()?;
                Some(V0Arg::Const(self.parse_const(depth + 1)?))
            }
            _ => Some(V0Arg::Type(self.parse_ty(depth + 1)?)),
        }
    }

    fn parse_const(&mut self, depth: u32) -> Option<Option<u64>> {
        if depth > 32 {
            return None;
        }
        if self.peek() == Some(b'B') {
            self.next()?;
            return self.parse_backref(depth, Self::parse_const);
        }
        if self.peek() == Some(b'p') {
            self.next()?;
            return Some(None);
        }
        let _ty = self.parse_ty(depth + 1)?;
        match self.peek()? {
            b'p' => {
                self.next()?;
                Some(None)
            }
            b'n' | b'0'..=b'9' | b'a'..=b'f' => {
                let neg = if self.peek() == Some(b'n') {
                    self.next()?;
                    true
                } else {
                    false
                };
                let mut val = 0u64;
                let mut any = false;
                while let Some(b) = self.next() {
                    if b == b'_' {
                        return Some((any && !neg).then_some(val));
                    }
                    let d = match b {
                        b'0'..=b'9' => (b - b'0') as u64,
                        b'a'..=b'f' => (b - b'a' + 10) as u64,
                        _ => return None,
                    };
                    val = val.wrapping_shl(4) | d;
                    any = true;
                }
                None
            }
            _ => None,
        }
    }

    fn parse_ty(&mut self, depth: u32) -> Option<V0Ty> {
        if depth > 32 {
            return None;
        }
        let b = self.peek()?;
        match b {
            b'a' | b'b' | b'c' | b'd' | b'e' | b'f' | b'h' | b'i' | b'j' | b'l' | b'm' | b'n' | b'o' | b'p' | b's' | b't' | b'u' | b'v'
            | b'x' | b'y' | b'z' => {
                self.next()?;
                Some(V0Ty::Prim(b))
            }
            b'A' => {
                self.next()?;
                let elem = self.parse_ty(depth + 1)?;
                let len = self.parse_const(depth + 1)?;
                Some(V0Ty::Array(Box::new(elem), len))
            }
            b'S' => {
                self.next()?;
                let elem = self.parse_ty(depth + 1)?;
                Some(V0Ty::Slice(Box::new(elem)))
            }
            b'T' => {
                self.next()?;
                let mut elems = Vec::new();
                while self.peek() != Some(b'E') {
                    elems.push(self.parse_ty(depth + 1)?);
                }
                self.next()?;
                Some(V0Ty::Tuple(elems))
            }
            b'R' | b'Q' => {
                self.next()?;
                let is_mut = b == b'Q';
                if self.peek() == Some(b'L') {
                    self.next()?;
                    self.parse_base62()?;
                }
                let inner = self.parse_ty(depth + 1)?;
                Some(V0Ty::Ref(is_mut, Box::new(inner)))
            }
            b'P' | b'O' => {
                self.next()?;
                let is_mut = b == b'O';
                let inner = self.parse_ty(depth + 1)?;
                Some(V0Ty::Ptr(is_mut, Box::new(inner)))
            }
            b'F' => {
                self.next()?;
                if self.peek() == Some(b'G') {
                    self.next()?;
                    self.parse_base62()?;
                }
                if self.peek() == Some(b'U') {
                    self.next()?;
                }
                if self.peek() == Some(b'K') {
                    self.next()?;
                    if self.peek() == Some(b'C') {
                        self.next()?;
                    } else {
                        let _ = self.parse_ident()?;
                    }
                }
                let mut params = Vec::new();
                while self.peek() != Some(b'E') {
                    params.push(self.parse_ty(depth + 1)?);
                }
                self.next()?;
                let ret = self.parse_ty(depth + 1)?;
                Some(V0Ty::FnPtr(params, Box::new(ret)))
            }
            b'D' => {
                self.next()?;
                if self.peek() == Some(b'G') {
                    self.next()?;
                    self.parse_base62()?;
                }
                while self.peek() != Some(b'E') {
                    let _ = self.parse_path(depth + 1)?;
                    while self.peek() == Some(b'p') {
                        self.next()?;
                        let _ = self.parse_ident()?;
                        let _ = self.parse_ty(depth + 1)?;
                    }
                }
                self.next()?;
                if self.peek() == Some(b'L') {
                    self.next()?;
                    self.parse_base62()?;
                }
                Some(V0Ty::Dyn)
            }
            b'B' => {
                self.next()?;
                self.parse_backref(depth, Self::parse_ty)
            }
            _ => Some(V0Ty::Path(Box::new(self.parse_path(depth + 1)?))),
        }
    }
}

fn v0_plain_path_str(path: &V0Path) -> Option<String> {
    match path {
        V0Path::CrateRoot(c) => Some(c.clone()),
        V0Path::Nested { ns, parent, ident } if matches!(*ns, b't' | b'v') => {
            let mut p = v0_plain_path_str(parent)?;
            p.push_str("::");
            p.push_str(ident);
            Some(p)
        }
        V0Path::Generic { path, .. } => v0_plain_path_str(path),
        _ => None,
    }
}

fn v0_ty_head_key(ty: &V0Ty) -> Option<String> {
    match ty {
        V0Ty::Prim(b) => Some(
            match *b {
                b'a' => "i8",
                b'b' => "bool",
                b'c' => "char",
                b'd' => "f64",
                b'e' => "str",
                b'f' => "f32",
                b'h' => "u8",
                b'i' => "isize",
                b'j' => "usize",
                b'l' => "i32",
                b'm' => "u32",
                b'n' => "i128",
                b'o' => "u128",
                b's' => "i16",
                b't' => "u16",
                b'u' => "()",
                b'x' => "i64",
                b'y' => "u64",
                b'z' => "!",
                _ => return None,
            }
            .to_string(),
        ),
        V0Ty::Slice(_) => Some("[_]".to_string()),
        V0Ty::Array(_, _) => Some("[_;_]".to_string()),
        V0Ty::Ref(false, _) => Some("&_".to_string()),
        V0Ty::Ref(true, _) => Some("&mut_".to_string()),
        V0Ty::Ptr(false, _) => Some("*const_".to_string()),
        V0Ty::Ptr(true, _) => Some("*mut_".to_string()),
        V0Ty::Tuple(v) => Some(format!("tuple#{}", v.len())),
        V0Ty::Path(p) => v0_plain_path_str(p),
        _ => None,
    }
}

fn world_ty_head_key(world: &World, crate_name: &str, ty: Ty) -> Option<String> {
    match world.tys.kind(ty) {
        K::Bool => Some("bool".to_string()),
        K::Char => Some("char".to_string()),
        K::I8 => Some("i8".to_string()),
        K::I16 => Some("i16".to_string()),
        K::I32 => Some("i32".to_string()),
        K::I64 => Some("i64".to_string()),
        K::I128 => Some("i128".to_string()),
        K::Isize => Some("isize".to_string()),
        K::U8 => Some("u8".to_string()),
        K::U16 => Some("u16".to_string()),
        K::U32 => Some("u32".to_string()),
        K::U64 => Some("u64".to_string()),
        K::U128 => Some("u128".to_string()),
        K::Usize => Some("usize".to_string()),
        K::F32 => Some("f32".to_string()),
        K::F64 => Some("f64".to_string()),
        K::Str => Some("str".to_string()),
        K::Never => Some("!".to_string()),
        K::Slice => Some("[_]".to_string()),
        K::Array | K::ArrayConst => Some("[_;_]".to_string()),
        K::Ref => Some("&_".to_string()),
        K::RefMut => Some("&mut_".to_string()),
        K::Ptr => Some("*const_".to_string()),
        K::PtrMut => Some("*mut_".to_string()),
        K::Tuple => {
            let n = world.tys.args_of(ty).len();
            if n == 0 {
                Some("()".to_string())
            } else {
                Some(format!("tuple#{n}"))
            }
        }
        K::Adt => {
            let d = world.tys.a(ty);
            Some(world_exported_path(world, crate_name, d))
        }
        _ => None,
    }
}

pub fn export_static_symbol(builder: &mut ExportBuilder, module: &Module, world: &World, crate_name: &str, def: u32, row: u32) {
    if world.foreign_defs.contains(&def)
        && let Some(symbol) = world.extern_symbols.get(&def)
    {
        let key = builder.str(symbol);
        builder.set(ExportSection::DefExtra, row, key as u128);
        return;
    }
    let symbol = static_symbol(world, crate_name, def);
    if let Some(data) = module.data_by_name(&symbol)
        && module.datas[data].linkage == Linkage::Export
    {
        let key = builder.str(&symbol);
        builder.set(ExportSection::DefExtra, row, key as u128);
    }
}

pub(crate) fn static_symbol(world: &World, crate_name: &str, def: u32) -> String {
    let path = world_exported_path(world, crate_name, def);
    format!("nanorust.front.static.{}.{def}", path.replace("::", "."))
}

fn world_exported_path(world: &World, crate_name: &str, def: u32) -> String {
    if def == 0 {
        return crate_name.to_string();
    }
    let raw = world.path(def);
    if let Some(rest) = raw.strip_prefix("crate::") {
        format!("{crate_name}::{rest}")
    } else if raw == "crate" {
        crate_name.to_string()
    } else {
        raw
    }
}

fn resolve_v0_ty(world: &mut World, local_types: &BTreeMap<String, u32>, ty: &V0Ty) -> Option<Ty> {
    match ty {
        V0Ty::Prim(b) => Some(match *b {
            b'a' => Tys::prim(K::I8),
            b'b' => Tys::BOOL,
            b'c' => Tys::CHAR,
            b'd' => Tys::F64,
            b'e' => Tys::STR,
            b'f' => Tys::prim(K::F32),
            b'h' => Tys::U8,
            b'i' => Tys::ISIZE,
            b'j' => Tys::USIZE,
            b'l' => Tys::I32,
            b'm' => Tys::U32,
            b'n' => Tys::prim(K::I128),
            b'o' => Tys::prim(K::U128),
            b's' => Tys::prim(K::I16),
            b't' => Tys::prim(K::U16),
            b'u' => Tys::UNIT,
            b'x' => Tys::prim(K::I64),
            b'y' => Tys::prim(K::U64),
            b'z' => Tys::NEVER,
            _ => return None,
        }),
        V0Ty::Slice(inner) => {
            let it = resolve_v0_ty(world, local_types, inner)?;
            Some(world.tys.slice(it))
        }
        V0Ty::Array(inner, len) => {
            let it = resolve_v0_ty(world, local_types, inner)?;
            let n = u32::try_from((*len)?).ok()?;
            Some(world.tys.array(it, n))
        }
        V0Ty::Tuple(elems) => {
            let mut ts = Vec::with_capacity(elems.len());
            for e in elems {
                ts.push(resolve_v0_ty(world, local_types, e)?);
            }
            Some(world.tys.tuple(&ts))
        }
        V0Ty::Ref(is_mut, inner) => {
            let it = resolve_v0_ty(world, local_types, inner)?;
            Some(world.tys.reference(it, *is_mut))
        }
        V0Ty::Ptr(is_mut, inner) => {
            let it = resolve_v0_ty(world, local_types, inner)?;
            Some(world.tys.ptr(it, *is_mut))
        }
        V0Ty::FnPtr(params, ret) => {
            let mut parts = Vec::with_capacity(params.len() + 1);
            for p in params {
                parts.push(resolve_v0_ty(world, local_types, p)?);
            }
            parts.push(resolve_v0_ty(world, local_types, ret)?);
            Some(world.tys.fn_ptr(&parts, 0))
        }
        V0Ty::Path(p) => {
            let (base_path, raw_args) = match p.as_ref() {
                V0Path::Generic { path, args } => (v0_plain_path_str(path)?, args.as_slice()),
                other => (v0_plain_path_str(other)?, &[][..]),
            };
            let def = local_types.get(&base_path).copied().or_else(|| world.path_def(&base_path))?;
            if !matches!(world.kind(def), DefKind::Struct | DefKind::Enum | DefKind::Union) {
                return None;
            }
            let expected = world.def_params[def as usize] as usize;
            let mut args = Vec::with_capacity(expected);
            for a in raw_args {
                match a {
                    V0Arg::Lifetime => args.push(Tys::REGION),
                    V0Arg::Type(t) => args.push(resolve_v0_ty(world, local_types, t)?),
                    V0Arg::Const(Some(n)) => args.push(world.tys.const_int(u32::try_from(*n).ok()?)),
                    V0Arg::Const(None) => return None,
                }
            }
            if args.len() < expected
                && let Some(kinds) = world.param_kinds(def)
            {
                let leading_lt = kinds.iter().take_while(|&&k| k == schema::PARAM_LIFETIME).count();
                if leading_lt > 0 && args.len() + leading_lt == expected {
                    let mut padded = vec![Tys::REGION; leading_lt];
                    padded.extend(args);
                    args = padded;
                }
            }
            if args.len() != expected {
                return None;
            }
            Some(world.tys.adt(def, &args))
        }
        V0Ty::Dyn => None,
    }
}

fn unify_v0_pattern(world: &World, pat: Ty, concrete: Ty, binds: &mut [Ty]) -> bool {
    if pat.is_none() || concrete.is_none() {
        return false;
    }
    match world.tys.kind(pat) {
        K::Param => {
            let idx = world.tys.a(pat) as usize;
            if idx >= binds.len() {
                return false;
            }
            if binds[idx].is_none() {
                binds[idx] = concrete;
                true
            } else {
                binds[idx] == concrete
            }
        }
        K::Region => world.tys.kind(concrete) == K::Region,
        pk => {
            if pk != world.tys.kind(concrete) {
                return false;
            }
            match pk {
                K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice => {
                    unify_v0_pattern(world, world.tys.inner(pat), world.tys.inner(concrete), binds)
                }
                K::Array => {
                    world.tys.b(pat) == world.tys.b(concrete)
                        && unify_v0_pattern(world, world.tys.inner(pat), world.tys.inner(concrete), binds)
                }
                K::ArrayConst => {
                    unify_v0_pattern(world, world.tys.inner(pat), world.tys.inner(concrete), binds)
                        && unify_v0_pattern(world, Ty(world.tys.b(pat)), Ty(world.tys.b(concrete)), binds)
                }
                K::Adt => {
                    if world.tys.a(pat) != world.tys.a(concrete) {
                        return false;
                    }
                    let pa = world.tys.args_of(pat);
                    let ca = world.tys.args_of(concrete);
                    if pa.len() != ca.len() {
                        return false;
                    }
                    pa.iter().zip(ca.iter()).all(|(&a, &b)| unify_v0_pattern(world, a, b, binds))
                }
                K::Tuple | K::FnPtr => {
                    let pa = world.tys.args_of(pat);
                    let ca = world.tys.args_of(concrete);
                    if pa.len() != ca.len() {
                        return false;
                    }
                    pa.iter().zip(ca.iter()).all(|(&a, &b)| unify_v0_pattern(world, a, b, binds))
                }
                _ => pat == concrete,
            }
        }
    }
}

type RlibMono = (u32, Vec<Ty>, String, Signature, Vec<Pass>, Pass);
type ImplFnCand = (String, u32, u32);

fn match_rlib_v0_monos(world: &mut World, crate_name: &str, rlib_bytes: &[u8], extra_rlib_bytes: &[&[u8]]) -> Vec<RlibMono> {
    let mut primary_syms = std::collections::BTreeSet::new();
    if !rlib_bytes.is_empty() {
        collect_rlib_defined_syms_pure(rlib_bytes, &mut primary_syms);
    }
    let mut extra_syms = std::collections::BTreeSet::new();
    for extra in extra_rlib_bytes {
        if !extra.is_empty() {
            collect_rlib_defined_syms_pure(extra, &mut extra_syms);
        }
    }
    if primary_syms.is_empty() && extra_syms.is_empty() {
        return Vec::new();
    }
    let mut syms: Vec<String> = Vec::with_capacity(primary_syms.len() + extra_syms.len());
    for s in &primary_syms {
        syms.push(s.clone());
    }
    for s in extra_syms {
        if !primary_syms.contains(&s) {
            syms.push(s);
        }
    }

    let total_defs = world.def_kind.len();
    let mut local_types: BTreeMap<String, u32> = BTreeMap::new();
    let mut free_fns: BTreeMap<String, u32> = BTreeMap::new();
    let mut inherent_fns: BTreeMap<(String, String), Vec<ImplFnCand>> = BTreeMap::new();
    let mut trait_fns: BTreeMap<(String, String, String), Vec<ImplFnCand>> = BTreeMap::new();

    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        match world.kind(def_u32) {
            DefKind::Struct | DefKind::Enum | DefKind::Union => {
                local_types.insert(world_exported_path(world, crate_name, def_u32), def_u32);
            }
            DefKind::Fn => {
                if !world.def_ty[def].is_none() {
                    free_fns.insert(world_exported_path(world, crate_name, def_u32), def_u32);
                }
            }
            DefKind::AssocFn => {
                if world.def_ty[def].is_none() {
                    continue;
                }
                let parent = world.def_parent[def];
                if parent == NONE || world.kind(parent) != DefKind::Impl {
                    continue;
                }
                let Some(&self_ty) = world.impl_self.get(&parent) else {
                    continue;
                };
                let Some(self_key) = world_ty_head_key(world, crate_name, self_ty) else {
                    continue;
                };
                let mod_parent = world.def_parent[parent as usize];
                let mod_path = if mod_parent != NONE {
                    world_exported_path(world, crate_name, mod_parent)
                } else {
                    crate_name.to_string()
                };
                let mname = world.name(def_u32).to_string();
                if let Some((tdef, _)) = world.impl_trait.get(&parent) {
                    let tpath = world_exported_path(world, crate_name, *tdef);
                    trait_fns
                        .entry((self_key, tpath, mname))
                        .or_default()
                        .push((mod_path, parent, def_u32));
                } else {
                    inherent_fns.entry((self_key, mname)).or_default().push((mod_path, parent, def_u32));
                }
            }
            _ => {}
        }
    }

    let mut out: Vec<RlibMono> = Vec::new();
    let mut seen_mono_keys: FastSet<(u32, Vec<Ty>)> = FastSet::default();
    for sym in syms {
        let Some(mut parser) = V0Parser::new(&sym) else {
            continue;
        };
        let Some(top_path) = parser.parse_path(0) else {
            continue;
        };
        let (target_path, top_args) = match top_path {
            V0Path::Generic { path, args } => (*path, args),
            other => (other, Vec::new()),
        };
        let V0Path::Nested { ns: b'v', parent, ident } = target_path else {
            continue;
        };

        let matched: Option<(u32, Vec<Ty>)> = match parent.as_ref() {
            V0Path::CrateRoot(_) | V0Path::Nested { .. } => {
                let mut full = match v0_plain_path_str(&parent) {
                    Some(p) => p,
                    None => continue,
                };
                full.push_str("::");
                full.push_str(&ident);
                let Some(&fn_def) = free_fns.get(&full) else {
                    continue;
                };
                let expected = world.def_params[fn_def as usize] as usize;
                let mut margs = Vec::with_capacity(expected);
                let mut ok = true;
                for a in &top_args {
                    match a {
                        V0Arg::Lifetime => margs.push(Tys::REGION),
                        V0Arg::Type(t) => match resolve_v0_ty(world, &local_types, t) {
                            Some(rt) => margs.push(rt),
                            None => {
                                ok = false;
                                break;
                            }
                        },
                        V0Arg::Const(Some(n)) => match u32::try_from(*n) {
                            Ok(v) => margs.push(world.tys.const_int(v)),
                            Err(_) => {
                                ok = false;
                                break;
                            }
                        },
                        V0Arg::Const(None) => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok
                    && margs.len() < expected
                    && let Some(kinds) = world.def_param_kinds.get(&fn_def)
                {
                    let leading_lt = kinds.iter().take_while(|&&k| k == schema::PARAM_LIFETIME).count();
                    if leading_lt > 0 && margs.len() + leading_lt == expected {
                        let mut padded = vec![Tys::REGION; leading_lt];
                        padded.extend(margs);
                        margs = padded;
                    }
                }
                (ok && margs.len() == expected).then_some((fn_def, margs))
            }
            V0Path::InherentImpl { impl_path, self_ty } => {
                let Some(skey) = v0_ty_head_key(self_ty) else {
                    continue;
                };
                let Some(cands) = inherent_fns.get(&(skey, ident)) else {
                    continue;
                };
                let want_mod = v0_plain_path_str(impl_path);
                let resolved_self = resolve_v0_ty(world, &local_types, self_ty);
                let mut chosen: Option<(u32, Vec<Ty>)> = None;
                for &(ref mpath, impl_def, fn_def) in cands {
                    if let Some(ref wm) = want_mod
                        && cands.len() > 1
                        && mpath != wm
                    {
                        continue;
                    }
                    let expected = world.def_params[fn_def as usize] as usize;
                    let impl_params = world.def_params[impl_def as usize] as usize;
                    let mut binds = vec![Ty::NONE; expected];
                    if impl_params > 0 {
                        let Some(rself) = resolved_self else {
                            continue;
                        };
                        let Some(&pat_self) = world.impl_self.get(&impl_def) else {
                            continue;
                        };
                        if !unify_v0_pattern(world, pat_self, rself, &mut binds) {
                            continue;
                        }
                    }
                    let mut ok = true;
                    for (method_idx, a) in (impl_params..).zip(top_args.iter()) {
                        if method_idx >= expected {
                            ok = false;
                            break;
                        }
                        match a {
                            V0Arg::Lifetime => binds[method_idx] = Tys::REGION,
                            V0Arg::Type(t) => match resolve_v0_ty(world, &local_types, t) {
                                Some(rt) => binds[method_idx] = rt,
                                None => {
                                    ok = false;
                                    break;
                                }
                            },
                            V0Arg::Const(Some(n)) => match u32::try_from(*n) {
                                Ok(v) => binds[method_idx] = world.tys.const_int(v),
                                Err(_) => {
                                    ok = false;
                                    break;
                                }
                            },
                            V0Arg::Const(None) => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if let Some(kinds) = world.def_param_kinds.get(&fn_def) {
                        for (i, slot) in binds.iter_mut().enumerate() {
                            if slot.is_none() && kinds.get(i).copied() == Some(schema::PARAM_LIFETIME) {
                                *slot = Tys::REGION;
                            }
                        }
                    }
                    if ok && binds.iter().all(|b| !b.is_none()) {
                        chosen = Some((fn_def, binds));
                        break;
                    }
                }
                chosen
            }
            V0Path::TraitImpl {
                impl_path,
                self_ty,
                trait_path,
            } => {
                let Some(skey) = v0_ty_head_key(self_ty) else {
                    continue;
                };
                let Some(tkey) = v0_plain_path_str(trait_path) else {
                    continue;
                };
                let Some(cands) = trait_fns.get(&(skey, tkey, ident)) else {
                    continue;
                };
                let want_mod = v0_plain_path_str(impl_path);
                let resolved_self = resolve_v0_ty(world, &local_types, self_ty);
                let v0_trait_args_raw: &[V0Arg] = match trait_path.as_ref() {
                    V0Path::Generic { args, .. } => args.as_slice(),
                    _ => &[],
                };
                let mut resolved_targs: Option<Vec<Ty>> = Some(Vec::with_capacity(v0_trait_args_raw.len()));
                for a in v0_trait_args_raw {
                    match a {
                        V0Arg::Lifetime => {
                            if let Some(ref mut v) = resolved_targs {
                                v.push(Tys::REGION);
                            }
                        }
                        V0Arg::Type(t) => match resolve_v0_ty(world, &local_types, t) {
                            Some(rt) => {
                                if let Some(ref mut v) = resolved_targs {
                                    v.push(rt);
                                }
                            }
                            None => {
                                resolved_targs = None;
                                break;
                            }
                        },
                        V0Arg::Const(Some(n)) => match u32::try_from(*n) {
                            Ok(val) => {
                                let ct = world.tys.const_int(val);
                                if let Some(ref mut v) = resolved_targs {
                                    v.push(ct);
                                }
                            }
                            Err(_) => {
                                resolved_targs = None;
                                break;
                            }
                        },
                        V0Arg::Const(None) => {
                            resolved_targs = None;
                            break;
                        }
                    }
                }
                let mut chosen: Option<(u32, Vec<Ty>)> = None;
                for &(ref mpath, impl_def, fn_def) in cands {
                    if let Some(ref wm) = want_mod
                        && cands.len() > 1
                        && mpath != wm
                    {
                        continue;
                    }
                    let expected = world.def_params[fn_def as usize] as usize;
                    let impl_params = world.def_params[impl_def as usize] as usize;
                    let mut binds = vec![Ty::NONE; expected];
                    if let Some(&pat_self) = world.impl_self.get(&impl_def) {
                        if let Some(rself) = resolved_self {
                            if !unify_v0_pattern(world, pat_self, rself, &mut binds) {
                                continue;
                            }
                        } else if impl_params > 0 {
                            continue;
                        }
                    }
                    let pat_targs: Vec<Ty> = world.impl_trait.get(&impl_def).map(|(_, ta)| ta.clone()).unwrap_or_default();
                    let pat_non_region: Vec<Ty> = pat_targs.iter().copied().filter(|&t| world.tys.kind(t) != K::Region).collect();
                    if !v0_trait_args_raw.is_empty() {
                        let Some(ref rtargs) = resolved_targs else {
                            continue;
                        };
                        let conc_non_region: Vec<Ty> = rtargs.iter().copied().filter(|&t| world.tys.kind(t) != K::Region).collect();
                        if pat_non_region.len() != conc_non_region.len() {
                            continue;
                        }
                        let mut ta_ok = true;
                        for (&pt, &ct) in pat_non_region.iter().zip(conc_non_region.iter()) {
                            if !unify_v0_pattern(world, pt, ct, &mut binds) {
                                ta_ok = false;
                                break;
                            }
                        }
                        if !ta_ok {
                            continue;
                        }
                    } else if pat_non_region.len() == 1 {
                        if let Some(rself) = resolved_self
                            && !unify_v0_pattern(world, pat_non_region[0], rself, &mut binds)
                        {
                            continue;
                        }
                    } else if !pat_non_region.is_empty() {
                        continue;
                    }
                    let mut ok = true;
                    for (method_idx, a) in (impl_params..).zip(top_args.iter()) {
                        if method_idx >= expected {
                            ok = false;
                            break;
                        }
                        match a {
                            V0Arg::Lifetime => binds[method_idx] = Tys::REGION,
                            V0Arg::Type(t) => match resolve_v0_ty(world, &local_types, t) {
                                Some(rt) => binds[method_idx] = rt,
                                None => {
                                    ok = false;
                                    break;
                                }
                            },
                            V0Arg::Const(Some(n)) => match u32::try_from(*n) {
                                Ok(v) => binds[method_idx] = world.tys.const_int(v),
                                Err(_) => {
                                    ok = false;
                                    break;
                                }
                            },
                            V0Arg::Const(None) => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if let Some(kinds) = world.def_param_kinds.get(&fn_def) {
                        for (i, slot) in binds.iter_mut().enumerate() {
                            if slot.is_none() && kinds.get(i).copied() == Some(schema::PARAM_LIFETIME) {
                                *slot = Tys::REGION;
                            }
                        }
                    }
                    if ok && binds.iter().all(|b| !b.is_none()) {
                        chosen = Some((fn_def, binds));
                        break;
                    }
                }
                chosen
            }
            _ => None,
        };

        let Some((fn_def, margs)) = matched else {
            continue;
        };
        if !seen_mono_keys.insert((fn_def, margs.clone())) {
            continue;
        }
        let raw_sig_ty = world.def_ty[fn_def as usize];
        if raw_sig_ty.is_none() {
            continue;
        }
        let sig_ty = if margs.is_empty() {
            raw_sig_ty
        } else {
            world.subst_ty(raw_sig_ty, &margs)
        };
        if world.tys.has_param(sig_ty) || world.tys.has_infer(sig_ty) {
            continue;
        }
        let sig_parts: Vec<Ty> = world.tys.args_of(sig_ty).to_vec();
        for pty in sig_parts {
            let _ = ensure_sysroot_rustc_layout(world, pty);
        }
        let Ok((mut ir_sig, mut arg_passes, ret_pass)) = fn_abi(world, sig_ty) else {
            continue;
        };
        if world.track_caller_defs.contains(&fn_def) {
            ir_sig.params.push(nanorust_ir::AbiParam {
                ty: nanorust_ir::Type::Ptr,
                kind: nanorust_ir::ParamKind::Plain,
            });
            arg_passes.push(Pass::Direct);
        }
        out.push((fn_def, margs, sym, ir_sig, arg_passes, ret_pass));
    }
    out
}

fn reorder_sysroot_raw_vec_inner(world: &mut World, crate_name: &str) {
    if crate_name == "std" {
        let total = world.def_kind.len();
        for def in 0..total {
            let def_u32 = def as u32;
            if world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != DefKind::Struct {
                continue;
            }
            if world.name(def_u32) == "CommandEnv" && world.path(def_u32).ends_with("process::env::CommandEnv") {
                let raw_sym = world.syms.intern("_raw");
                let raw_ty = world.tys.array(Tys::prim(K::U64), 4);
                world.def_fields[def] = vec![crate::world::Field {
                    def: NONE,
                    name: raw_sym,
                    ty: raw_ty,
                }];
            } else if world.name(def_u32) == "Command" && world.path(def_u32).ends_with("process::unix::common::Command") {
                let env_ty = world.def_fields[def].iter().find(|f| world.syms.str(f.name) == "env").map(|f| f.ty);
                let uid_ty = world.def_fields[def].iter().find(|f| world.syms.str(f.name) == "uid").map(|f| f.ty);
                let gid_ty = world.def_fields[def].iter().find(|f| world.syms.str(f.name) == "gid").map(|f| f.ty);
                let sys_stdio_ty = world.def_fields[def]
                    .iter()
                    .find(|f| world.syms.str(f.name) == "stdin")
                    .and_then(|f| (world.tys.kind(f.ty) == K::Adt && !world.tys.args_of(f.ty).is_empty()).then(|| world.tys.arg(f.ty, 0)));
                let phantom_def = world.path_def("core::marker::PhantomData");
                if let (Some(et), Some(ut), Some(gt)) = (env_ty, uid_ty, gid_ty) {
                    let pre0_sym = world.syms.intern("_pre0");
                    let uid_sym = world.syms.intern("uid");
                    let gid_sym = world.syms.intern("gid");
                    let pre1_sym = world.syms.intern("_pre1");
                    let env_sym = world.syms.intern("env");
                    let post_sym = world.syms.intern("_post");
                    let pre0_ty = world.tys.array(Tys::prim(K::U64), 6);
                    let pre1_ty = world.tys.array(Tys::prim(K::U64), 4);
                    let post_ty = world.tys.array(Tys::prim(K::U64), 9);
                    let mut new_fields = vec![
                        crate::world::Field {
                            def: NONE,
                            name: pre0_sym,
                            ty: pre0_ty,
                        },
                        crate::world::Field {
                            def: NONE,
                            name: uid_sym,
                            ty: ut,
                        },
                        crate::world::Field {
                            def: NONE,
                            name: gid_sym,
                            ty: gt,
                        },
                        crate::world::Field {
                            def: NONE,
                            name: pre1_sym,
                            ty: pre1_ty,
                        },
                        crate::world::Field {
                            def: NONE,
                            name: env_sym,
                            ty: et,
                        },
                        crate::world::Field {
                            def: NONE,
                            name: post_sym,
                            ty: post_ty,
                        },
                    ];
                    if let (Some(pd), Some(st)) = (phantom_def, sys_stdio_ty) {
                        let stdin_sym = world.syms.intern("stdin");
                        let stdin_ty = world.tys.adt(pd, &[st]);
                        new_fields.push(crate::world::Field {
                            def: NONE,
                            name: stdin_sym,
                            ty: stdin_ty,
                        });
                    }
                    world.def_fields[def] = new_fields;
                } else {
                    let raw_sym = world.syms.intern("_raw");
                    let raw_ty = world.tys.array(Tys::prim(K::U64), 30);
                    world.def_fields[def] = vec![crate::world::Field {
                        def: NONE,
                        name: raw_sym,
                        ty: raw_ty,
                    }];
                }
            } else if world.name(def_u32) == "SplitPaths" && world.path(def_u32).ends_with("env::SplitPaths") {
                let raw_sym = world.syms.intern("_raw");
                let raw_ty = world.tys.array(Tys::prim(K::U64), 3);
                world.def_fields[def] = vec![crate::world::Field {
                    def: NONE,
                    name: raw_sym,
                    ty: raw_ty,
                }];
                if world.def_ty[def] == Tys::ERROR {
                    world.def_ty[def] = Ty::NONE;
                }
            } else if world.name(def_u32) == "Instant"
                && world.path(def_u32).ends_with("time::Instant")
                && world.def_fields[def].len() == 2
                && world.syms.str(world.def_fields[def][0].name) == "secs"
                && let Some(sys_st_def) = (0..total).find_map(|d| {
                    let du = d as u32;
                    (!world.ext.def_src.contains_key(&du)
                        && world.kind(du) == DefKind::Struct
                        && world.name(du) == "SystemTime"
                        && world.path(du).ends_with("sys::time::unix::SystemTime"))
                    .then_some(du)
                })
            {
                let z_sym = world.syms.intern("0");
                let sys_st_ty = world.tys.adt(sys_st_def, &[]);
                world.def_fields[def] = vec![crate::world::Field {
                    def: NONE,
                    name: z_sym,
                    ty: sys_st_ty,
                }];
            }
        }
        return;
    }
    if crate_name == "core" {
        let total = world.def_kind.len();
        for def in 0..total {
            let def_u32 = def as u32;
            if world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != DefKind::Struct {
                continue;
            }
            if world.name(def_u32) == "Unique" && world.path(def_u32).ends_with("ptr::unique::Unique") && world.def_fields[def].len() == 2 {
                world.def_fields[def].truncate(1);
            }
        }
        return;
    }
    if crate_name != "alloc" {
        return;
    }
    let total = world.def_kind.len();
    for def in 0..total {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != DefKind::Struct {
            continue;
        }
        let nm = world.name(def_u32);
        if nm == "RawVecInner" && world.path(def_u32).ends_with("raw_vec::RawVecInner") {
            let raw_u8_ptr = world.tys.ptr(Tys::U8, true);
            let fields = &mut world.def_fields[def];
            let ptr_pos = fields.iter().position(|f| world.syms.str(f.name) == "ptr");
            let cap_pos = fields.iter().position(|f| world.syms.str(f.name) == "cap");
            if let Some(pp) = ptr_pos {
                fields[pp].ty = raw_u8_ptr;
            }
            if let (Some(pp), Some(cp)) = (ptr_pos, cap_pos)
                && pp < cp
            {
                fields.swap(pp, cp);
            }
        } else if nm == "IntoIter" && world.path(def_u32).ends_with("vec::into_iter::IntoIter") {
            let fields = &mut world.def_fields[def];
            let cap_pos = fields.iter().position(|f| world.syms.str(f.name) == "cap");
            let ptr_pos = fields.iter().position(|f| world.syms.str(f.name) == "ptr");
            if let (Some(cp), Some(pp)) = (cap_pos, ptr_pos)
                && cp < pp
            {
                fields.swap(cp, pp);
            }
        } else if ((nm == "Box" && world.path(def_u32).ends_with("boxed::Box"))
            || (nm == "BoxRaw" && world.path(def_u32).ends_with("boxed::BoxRaw")))
            && world.def_fields[def].len() == 2
        {
            world.def_fields[def].truncate(1);
        }
    }
}

fn populate_sysroot_known_consts(world: &mut World, crate_name: &str) {
    let total = world.def_kind.len();
    for def in 0..total {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) || !matches!(world.kind(def_u32), DefKind::Const | DefKind::AssocConst) {
            continue;
        }
        let cty = world.def_ty[def];
        if cty.is_none() || world.tys.kind(cty) != K::Adt {
            continue;
        }
        let adt_def = world.tys.a(cty);
        let adt_path = world.path(adt_def);
        let cname = world.name(def_u32);
        if crate_name == "std" && adt_path.ends_with("process::ExitCode") {
            let byte = match cname {
                "SUCCESS" => Some(0u8),
                "FAILURE" => Some(1u8),
                _ => None,
            };
            if let Some(b) = byte {
                std::sync::Arc::make_mut(&mut world.const_values).insert(def_u32, crate::world::ConstVal::RawBytes(vec![b]));
            }
        } else if crate_name == "std" && adt_path.ends_with("time::SystemTime") && cname == "UNIX_EPOCH" {
            std::sync::Arc::make_mut(&mut world.const_values).insert(def_u32, crate::world::ConstVal::RawBytes(vec![0u8; 16]));
        } else if crate_name == "core" && adt_path.ends_with("ip_addr::Ipv4Addr") {
            let octets: Option<[u8; 4]> = match cname {
                "LOCALHOST" => Some([127, 0, 0, 1]),
                "UNSPECIFIED" => Some([0, 0, 0, 0]),
                "BROADCAST" => Some([255, 255, 255, 255]),
                _ => None,
            };
            if let Some(o) = octets {
                std::sync::Arc::make_mut(&mut world.const_values).insert(def_u32, crate::world::ConstVal::RawBytes(o.to_vec()));
            }
        } else if crate_name == "core" && adt_path.ends_with("ip_addr::Ipv6Addr") {
            let octets: Option<[u8; 16]> = match cname {
                "LOCALHOST" => Some([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
                "UNSPECIFIED" => Some([0; 16]),
                _ => None,
            };
            if let Some(o) = octets {
                std::sync::Arc::make_mut(&mut world.const_values).insert(def_u32, crate::world::ConstVal::RawBytes(o.to_vec()));
            }
        } else if crate_name == "core" && adt_path.ends_with("time::Duration") {
            let pair: Option<(u64, u32)> = match cname {
                "ZERO" => Some((0, 0)),
                "MAX" => Some((u64::MAX, 999_999_999)),
                "NANOSECOND" => Some((0, 1)),
                "MICROSECOND" => Some((0, 1_000)),
                "MILLISECOND" => Some((0, 1_000_000)),
                "SECOND" => Some((1, 0)),
                "MINUTE" => Some((60, 0)),
                "HOUR" => Some((3600, 0)),
                "DAY" => Some((86_400, 0)),
                "WEEK" => Some((604_800, 0)),
                _ => None,
            };
            if let Some((secs, nanos)) = pair
                && let Ok(lid) = crate::layout::layout(world, cty)
            {
                let lay = world.layouts[lid as usize].clone();
                if lay.size == 16 && lay.offsets.len() == 2 {
                    let fields = world.def_fields[adt_def as usize].clone();
                    let mut buf = vec![0u8; 16];
                    let mut wrote = 0usize;
                    for (idx, f) in fields.iter().enumerate() {
                        let off = lay.offsets[idx] as usize;
                        match world.syms.str(f.name) {
                            "secs" if off + 8 <= 16 => {
                                buf[off..off + 8].copy_from_slice(&secs.to_le_bytes());
                                wrote += 1;
                            }
                            "nanos" if off + 4 <= 16 => {
                                buf[off..off + 4].copy_from_slice(&nanos.to_le_bytes());
                                wrote += 1;
                            }
                            _ => {}
                        }
                    }
                    if wrote == 2 {
                        std::sync::Arc::make_mut(&mut world.const_values).insert(def_u32, crate::world::ConstVal::RawBytes(buf));
                    }
                }
            }
        }
    }
}

fn has_usize_no_high_bit_at_zero(world: &mut World, ty: Ty, depth: u32) -> bool {
    if depth > 12 || ty.is_none() || world.tys.kind(ty) != K::Adt {
        return false;
    }
    let def = world.tys.a(ty);
    if world.name(def) == "UsizeNoHighBit" {
        return true;
    }
    if world.kind(def) != DefKind::Struct {
        return false;
    }
    world.load_adt(def);
    let args: Vec<Ty> = world.tys.args_of(ty).to_vec();
    let fields = world.def_fields[def as usize].clone();
    if fields.is_empty() {
        return false;
    }
    let path = world.path(def);
    let first_idx = if path.ends_with("process::Output") {
        fields.iter().position(|f| world.syms.str(f.name) == "stdout").unwrap_or(0)
    } else {
        0
    };
    let raw_fty = fields[first_idx].ty;
    let fty = if args.is_empty() { raw_fty } else { world.subst_ty(raw_fty, &args) };
    let fty = world.normalize_deep(fty);
    has_usize_no_high_bit_at_zero(world, fty, depth + 1)
}

fn has_2var_u8_tag_at_zero(world: &mut World, ty: Ty, depth: u32) -> bool {
    if depth > 12 || ty.is_none() {
        return false;
    }
    let ty = world.normalize_deep(ty);
    if world.tys.kind(ty) == K::Bool {
        return true;
    }
    if world.tys.kind(ty) != K::Adt {
        return false;
    }
    let def = world.tys.a(ty);
    let kind = world.kind(def);
    if kind == DefKind::Enum {
        if let Ok(lid) = crate::layout::layout(world, ty) {
            let lay = &world.layouts[lid as usize];
            if let Some((sc, 0, Encoding::Direct)) = lay.tag
                && sc.prim == Prim::I8
                && sc.valid_lo == 0
                && sc.valid_hi == 1
            {
                return true;
            }
        }
        return false;
    }
    if kind != DefKind::Struct {
        return false;
    }
    world.load_adt(def);
    let args: Vec<Ty> = world.tys.args_of(ty).to_vec();
    let fields = world.def_fields[def as usize].clone();
    if fields.is_empty() {
        return false;
    }
    let zero_idx = ensure_sysroot_rustc_layout(world, ty)
        .and_then(|lid| world.layouts[lid as usize].offsets.iter().position(|&off| off == 0))
        .unwrap_or(0);
    let raw_fty = fields[zero_idx].ty;
    let fty = if args.is_empty() { raw_fty } else { world.subst_ty(raw_fty, &args) };
    has_2var_u8_tag_at_zero(world, fty, depth + 1)
}

fn has_nonnull_ptr_field_at_zero(world: &mut World, ty: Ty, depth: u32) -> bool {
    if depth > 12 || ty.is_none() {
        return false;
    }
    let ty = world.normalize_deep(ty);
    if has_nonnull_scalar_at_zero(world, ty, 0).is_some() {
        return true;
    }
    if world.tys.kind(ty) != K::Adt {
        return false;
    }
    let def = world.tys.a(ty);
    if world.kind(def) != DefKind::Struct {
        return false;
    }
    world.load_adt(def);
    let args: Vec<Ty> = world.tys.args_of(ty).to_vec();
    let fields = world.def_fields[def as usize].clone();
    let Some(first) = fields.first() else {
        return false;
    };
    let fty = if args.is_empty() {
        first.ty
    } else {
        world.subst_ty(first.ty, &args)
    };
    has_nonnull_ptr_field_at_zero(world, fty, depth + 1)
}

fn has_nonnull_scalar_at_zero(world: &mut World, ty: Ty, depth: u32) -> Option<Scalar> {
    if depth > 12 || ty.is_none() {
        return None;
    }
    let ty = world.normalize_deep(ty);
    match world.tys.kind(ty) {
        K::FnPtr => Some(Scalar {
            prim: Prim::Ptr,
            signed: false,
            valid_lo: 1,
            valid_hi: u64::MAX as u128,
        }),
        K::Ref | K::RefMut => {
            let inner = world.tys.inner(ty);
            if !matches!(world.tys.kind(inner), K::Str | K::Slice | K::Dyn) {
                return Some(Scalar {
                    prim: Prim::Ptr,
                    signed: false,
                    valid_lo: 1,
                    valid_hi: u64::MAX as u128,
                });
            }
            None
        }
        K::Adt => {
            let def = world.tys.a(ty);
            let nm = world.name(def);
            if nm == "NonNull" || world.lang_items.get("owned_box").copied() == Some(def) {
                let args: Vec<Ty> = world.tys.args_of(ty).to_vec();
                if let Some(&inner) = args.first()
                    && !matches!(world.tys.kind(inner), K::Str | K::Slice | K::Dyn)
                {
                    return Some(Scalar {
                        prim: Prim::Ptr,
                        signed: false,
                        valid_lo: 1,
                        valid_hi: u64::MAX as u128,
                    });
                }
                return None;
            }
            if world.kind(def) != DefKind::Struct {
                return None;
            }
            world.load_adt(def);
            let args: Vec<Ty> = world.tys.args_of(ty).to_vec();
            let fields = world.def_fields[def as usize].clone();
            let mut single: Option<Ty> = None;
            for f in fields {
                let ft = if args.is_empty() { f.ty } else { world.subst_ty(f.ty, &args) };
                let ft = world.normalize_deep(ft);
                let Ok(fid) = crate::layout::layout(world, ft) else {
                    return None;
                };
                if world.layouts[fid as usize].size == 0 {
                    continue;
                }
                if single.is_some() {
                    return None;
                }
                single = Some(ft);
            }
            let st = single?;
            has_nonnull_scalar_at_zero(world, st, depth + 1)
        }
        _ => None,
    }
}

fn has_nonnull_fat_pair_at_zero(world: &mut World, ty: Ty, depth: u32) -> Option<(Scalar, Scalar)> {
    if depth > 12 || ty.is_none() {
        return None;
    }
    let ty = world.normalize_deep(ty);
    match world.tys.kind(ty) {
        K::Ref | K::RefMut => {
            let lid = crate::layout::layout(world, ty).ok()?;
            let lay = &world.layouts[lid as usize];
            if lay.size == 16
                && let Repr::Pair(sa, sb) = lay.repr
                && sa.prim == Prim::Ptr
            {
                return Some((
                    Scalar {
                        prim: Prim::Ptr,
                        signed: false,
                        valid_lo: 1,
                        valid_hi: u64::MAX as u128,
                    },
                    sb,
                ));
            }
            None
        }
        K::Adt => {
            let def = world.tys.a(ty);
            let nm = world.name(def);
            if nm == "NonNull" || world.lang_items.get("owned_box").copied() == Some(def) {
                let lid = crate::layout::layout(world, ty).ok()?;
                let lay = &world.layouts[lid as usize];
                if lay.size == 16
                    && let Repr::Pair(sa, sb) = lay.repr
                    && sa.prim == Prim::Ptr
                {
                    return Some((
                        Scalar {
                            prim: Prim::Ptr,
                            signed: false,
                            valid_lo: 1,
                            valid_hi: u64::MAX as u128,
                        },
                        sb,
                    ));
                }
                return None;
            }
            if world.kind(def) != DefKind::Struct {
                return None;
            }
            world.load_adt(def);
            let args: Vec<Ty> = world.tys.args_of(ty).to_vec();
            let fields = world.def_fields[def as usize].clone();
            let mut single: Option<Ty> = None;
            for f in fields {
                let ft = if args.is_empty() { f.ty } else { world.subst_ty(f.ty, &args) };
                let ft = world.normalize_deep(ft);
                let Ok(fid) = crate::layout::layout(world, ft) else {
                    return None;
                };
                if world.layouts[fid as usize].size == 0 {
                    continue;
                }
                if single.is_some() {
                    return None;
                }
                single = Some(ft);
            }
            let st = single?;
            has_nonnull_fat_pair_at_zero(world, st, depth + 1)
        }
        _ => None,
    }
}

fn ensure_sysroot_rustc_layout(world: &mut World, raw_ty: Ty) -> Option<u32> {
    if raw_ty.is_none() || world.tys.has_param(raw_ty) || world.tys.has_infer(raw_ty) {
        return None;
    }
    let ty = world.normalize_deep(raw_ty);
    if world.tys.kind(ty) != K::Adt {
        return crate::layout::layout(world, ty).ok();
    }
    let def = world.tys.a(ty);
    let kind = world.kind(def);
    if kind == DefKind::Struct {
        let path = world.path(def);
        if path.ends_with("process::Output") {
            world.load_adt(def);
            let fields = world.def_fields[def as usize].clone();
            if fields.len() == 3 {
                let mut offsets = vec![0u64; 3];
                for (idx, f) in fields.iter().enumerate() {
                    offsets[idx] = match world.syms.str(f.name) {
                        "stdout" => 0,
                        "stderr" => 24,
                        "status" => 48,
                        _ => return crate::layout::layout(world, ty).ok(),
                    };
                }
                let lay = Layout {
                    size: 56,
                    align: 8,
                    repr: Repr::Memory,
                    offsets,
                    variant: NONE,
                    tag: None,
                    variants: Vec::new(),
                    flags: None,
                };
                let id = world.layouts.len() as u32;
                world.layouts.push(std::sync::Arc::new(lay));
                world.set_layout_id(ty, id);
                if raw_ty != ty {
                    world.set_layout_id(raw_ty, id);
                }
                return Some(id);
            }
        }
        if path.ends_with("fs::unix::FileAttr") {
            world.load_adt(def);
            let fields = world.def_fields[def as usize].clone();
            if fields.len() == 2 {
                let mut offsets = vec![0u64; 2];
                for (idx, f) in fields.iter().enumerate() {
                    offsets[idx] = match world.syms.str(f.name) {
                        "stat" => 32,
                        "statx_extra_fields" => 0,
                        _ => return crate::layout::layout(world, ty).ok(),
                    };
                }
                let lay = Layout {
                    size: 176,
                    align: 8,
                    repr: Repr::Memory,
                    offsets,
                    variant: NONE,
                    tag: None,
                    variants: Vec::new(),
                    flags: None,
                };
                let id = world.layouts.len() as u32;
                world.layouts.push(std::sync::Arc::new(lay));
                world.set_layout_id(ty, id);
                if raw_ty != ty {
                    world.set_layout_id(raw_ty, id);
                }
                return Some(id);
            }
        }
        if path.ends_with("thread::builder::Builder") {
            world.load_adt(def);
            let fields = world.def_fields[def as usize].clone();
            if fields.len() == 3 {
                let mut offsets = vec![0u64; 3];
                let mut matched = true;
                for (idx, f) in fields.iter().enumerate() {
                    offsets[idx] = match world.syms.str(f.name) {
                        "stack_size" => 0,
                        "name" => 16,
                        "no_hooks" => 40,
                        _ => {
                            matched = false;
                            break;
                        }
                    };
                }
                if matched {
                    let lay = Layout {
                        size: 48,
                        align: 8,
                        repr: Repr::Memory,
                        offsets,
                        variant: NONE,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let id = world.layouts.len() as u32;
                    world.layouts.push(std::sync::Arc::new(lay));
                    world.set_layout_id(ty, id);
                    if raw_ty != ty {
                        world.set_layout_id(raw_ty, id);
                    }
                    return Some(id);
                }
            }
        }
        if path.ends_with("process::unix::common::Command") {
            world.load_adt(def);
            let fields = world.def_fields[def as usize].clone();
            if fields.len() >= 6 {
                let mut offsets = vec![0u64; fields.len()];
                let mut matched = true;
                for (idx, f) in fields.iter().enumerate() {
                    offsets[idx] = match world.syms.str(f.name) {
                        "_pre0" => 0,
                        "uid" => 48,
                        "gid" => 56,
                        "_pre1" => 64,
                        "env" => 96,
                        "_post" => 128,
                        "stdin" => 200,
                        _ => {
                            matched = false;
                            break;
                        }
                    };
                }
                if matched {
                    let lay = Layout {
                        size: 200,
                        align: 8,
                        repr: Repr::Memory,
                        offsets,
                        variant: NONE,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let id = world.layouts.len() as u32;
                    world.layouts.push(std::sync::Arc::new(lay));
                    world.set_layout_id(ty, id);
                    if raw_ty != ty {
                        world.set_layout_id(raw_ty, id);
                    }
                    return Some(id);
                }
            }
        }
        if cfg!(target_os = "linux") && path.ends_with("fs::unix::DirEntry") {
            world.load_adt(def);
            let fields = world.def_fields[def as usize].clone();
            if fields.len() == 3 {
                let mut offsets = vec![0u64; 3];
                let mut matched = true;
                for (idx, f) in fields.iter().enumerate() {
                    offsets[idx] = match world.syms.str(f.name) {
                        "dir" => 0,
                        "name" => 8,
                        "entry" => 24,
                        _ => {
                            matched = false;
                            break;
                        }
                    };
                }
                if matched {
                    let lay = Layout {
                        size: 40,
                        align: 8,
                        repr: Repr::Memory,
                        offsets,
                        variant: NONE,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let id = world.layouts.len() as u32;
                    world.layouts.push(std::sync::Arc::new(lay));
                    world.set_layout_id(ty, id);
                    if raw_ty != ty {
                        world.set_layout_id(raw_ty, id);
                    }
                    return Some(id);
                }
            }
        }
        if path.ends_with("fs::unix::InnerReadDir") {
            world.load_adt(def);
            let fields = world.def_fields[def as usize].clone();
            if fields.len() == 2 {
                let mut offsets = vec![0u64; 2];
                let mut matched = true;
                for (idx, f) in fields.iter().enumerate() {
                    offsets[idx] = match world.syms.str(f.name) {
                        "root" => 0,
                        "dirp" => 24,
                        _ => {
                            matched = false;
                            break;
                        }
                    };
                }
                if matched {
                    let lay = Layout {
                        size: 32,
                        align: 8,
                        repr: Repr::Memory,
                        offsets,
                        variant: NONE,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let id = world.layouts.len() as u32;
                    world.layouts.push(std::sync::Arc::new(lay));
                    world.set_layout_id(ty, id);
                    if raw_ty != ty {
                        world.set_layout_id(raw_ty, id);
                    }
                    return Some(id);
                }
            }
        }
        if path.ends_with("fs::Metadata")
            || path.ends_with("fs::DirEntry")
            || path.ends_with("fs::ReadDir")
            || path.ends_with("thread::thread::Inner")
        {
            world.load_adt(def);
            let fields = world.def_fields[def as usize].clone();
            for f in fields {
                let _ = ensure_sysroot_rustc_layout(world, f.ty);
            }
        }
        return crate::layout::layout(world, ty).ok();
    }
    if kind != DefKind::Enum {
        return crate::layout::layout(world, ty).ok();
    }
    world.load_adt(def);
    let variants = world.def_variants[def as usize].clone();
    let args: Vec<Ty> = world.tys.args_of(ty).to_vec();
    if variants.len() < 2 {
        return crate::layout::layout(world, ty).ok();
    }
    for &vdef in &variants {
        let vfields = world.def_fields[vdef as usize].clone();
        for f in vfields {
            let ft = if args.is_empty() { f.ty } else { world.subst_ty(f.ty, &args) };
            let _ = ensure_sysroot_rustc_layout(world, ft);
        }
    }
    let base_id = crate::layout::layout(world, ty).ok()?;
    let base_lay = (*world.layouts[base_id as usize]).clone();

    if let Some((tag_sc, 0, Encoding::Direct)) = base_lay.tag {
        let tag_bytes = tag_sc.prim.bytes() as u64;
        if base_lay.size == tag_bytes && base_lay.repr == Repr::Memory {
            let mut upgraded = base_lay;
            upgraded.repr = Repr::Scalar(tag_sc);
            let id = world.layouts.len() as u32;
            world.layouts.push(std::sync::Arc::new(upgraded));
            world.set_layout_id(ty, id);
            if raw_ty != ty {
                world.set_layout_id(raw_ty, id);
            }
            return Some(id);
        }
    }

    if variants.len() != 2 {
        return Some(base_id);
    }

    let mut v_single_ty: [Option<Ty>; 2] = [None, None];
    let mut v_size: [u64; 2] = [0, 0];
    let mut v_align: [u32; 2] = [1, 1];
    let mut v_valid = true;
    for vi in 0..2 {
        let vfields = world.def_fields[variants[vi] as usize].clone();
        if vfields.is_empty() {
            continue;
        }
        if vfields.len() != 1 {
            v_valid = false;
            break;
        }
        let ft = if args.is_empty() {
            vfields[0].ty
        } else {
            world.subst_ty(vfields[0].ty, &args)
        };
        let ft = world.normalize_deep(ft);
        let Some(fid) = ensure_sysroot_rustc_layout(world, ft) else {
            v_valid = false;
            break;
        };
        let fl = &world.layouts[fid as usize];
        v_size[vi] = fl.size;
        v_align[vi] = fl.align;
        if fl.size > 0 {
            v_single_ty[vi] = Some(ft);
        }
    }
    if !v_valid {
        return Some(base_id);
    }

    for z in 0..2 {
        let p = 1 - z;
        if v_size[z] == 0
            && let Some(pty) = v_single_ty[p]
            && let Some(nn_sc) = has_nonnull_scalar_at_zero(world, pty, 0)
            && v_size[p] == nn_sc.prim.bytes() as u64
        {
            let full_sc = Scalar {
                prim: nn_sc.prim,
                signed: nn_sc.signed,
                valid_lo: 0,
                valid_hi: nn_sc.valid_hi,
            };
            let v_layouts: Vec<u32> = (0..2)
                .map(|vi| {
                    let vl = Layout {
                        size: v_size[p],
                        align: v_align[p],
                        repr: Repr::Memory,
                        offsets: if vi == p { vec![0] } else { Vec::new() },
                        variant: vi as u32,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let vid = world.layouts.len() as u32;
                    world.layouts.push(std::sync::Arc::new(vl));
                    vid
                })
                .collect();
            let lay = Layout {
                size: v_size[p],
                align: v_align[p],
                repr: Repr::Scalar(full_sc),
                offsets: vec![0],
                variant: NONE,
                tag: Some((
                    full_sc,
                    0,
                    Encoding::Niche {
                        untagged: p as u32,
                        lo: z as u32,
                        hi: z as u32,
                        start: 0,
                    },
                )),
                variants: v_layouts,
                flags: None,
            };
            let id = world.layouts.len() as u32;
            world.layouts.push(std::sync::Arc::new(lay));
            world.set_layout_id(ty, id);
            if raw_ty != ty {
                world.set_layout_id(raw_ty, id);
            }
            return Some(id);
        }
        if v_size[z] == 0
            && v_size[p] == 16
            && v_align[p] == 8
            && let Some(pty) = v_single_ty[p]
            && let Some((nn_sc, sb)) = has_nonnull_fat_pair_at_zero(world, pty, 0)
        {
            let full_sc = Scalar {
                prim: nn_sc.prim,
                signed: nn_sc.signed,
                valid_lo: 0,
                valid_hi: nn_sc.valid_hi,
            };
            let v_layouts: Vec<u32> = (0..2)
                .map(|vi| {
                    let vl = Layout {
                        size: 16,
                        align: 8,
                        repr: Repr::Memory,
                        offsets: if vi == p { vec![0] } else { Vec::new() },
                        variant: vi as u32,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let vid = world.layouts.len() as u32;
                    world.layouts.push(std::sync::Arc::new(vl));
                    vid
                })
                .collect();
            let lay = Layout {
                size: 16,
                align: 8,
                repr: Repr::Pair(full_sc, sb),
                offsets: vec![0],
                variant: NONE,
                tag: Some((
                    full_sc,
                    0,
                    Encoding::Niche {
                        untagged: p as u32,
                        lo: z as u32,
                        hi: z as u32,
                        start: 0,
                    },
                )),
                variants: v_layouts,
                flags: None,
            };
            let id = world.layouts.len() as u32;
            world.layouts.push(std::sync::Arc::new(lay));
            world.set_layout_id(ty, id);
            if raw_ty != ty {
                world.set_layout_id(raw_ty, id);
            }
            return Some(id);
        }
    }

    for n in 0..2 {
        let o = 1 - n;
        if let Some(nty) = v_single_ty[n]
            && v_size[n] >= 24
            && v_align[n] == 8
            && v_size[o] <= v_size[n] - 8
            && has_usize_no_high_bit_at_zero(world, nty, 0)
        {
            let tag_sc = Scalar::int(Prim::I64, false);
            let sz = v_size[n];
            let v_layouts: Vec<u32> = (0..2)
                .map(|vi| {
                    let offs = if vi == n {
                        vec![0]
                    } else if v_size[o] > 0 {
                        vec![8]
                    } else {
                        Vec::new()
                    };
                    let vl = Layout {
                        size: sz,
                        align: 8,
                        repr: Repr::Memory,
                        offsets: offs,
                        variant: vi as u32,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let vid = world.layouts.len() as u32;
                    world.layouts.push(std::sync::Arc::new(vl));
                    vid
                })
                .collect();
            let lay = Layout {
                size: sz,
                align: 8,
                repr: Repr::Memory,
                offsets: vec![0],
                variant: NONE,
                tag: Some((
                    tag_sc,
                    0,
                    Encoding::Niche {
                        untagged: n as u32,
                        lo: o as u32,
                        hi: o as u32,
                        start: u64::MAX as u128,
                    },
                )),
                variants: v_layouts,
                flags: None,
            };
            let id = world.layouts.len() as u32;
            world.layouts.push(std::sync::Arc::new(lay));
            world.set_layout_id(ty, id);
            if raw_ty != ty {
                world.set_layout_id(raw_ty, id);
            }
            return Some(id);
        }
    }

    for n in 0..2 {
        let o = 1 - n;
        if let Some(nty) = v_single_ty[n]
            && v_size[n] >= 16
            && v_align[n] == 8
            && v_size[o] <= v_size[n] - 8
            && has_2var_u8_tag_at_zero(world, nty, 0)
        {
            let tag_sc = Scalar {
                prim: Prim::I8,
                signed: false,
                valid_lo: 0,
                valid_hi: 2,
            };
            let sz = v_size[n];
            let v_layouts: Vec<u32> = (0..2)
                .map(|vi| {
                    let offs = if vi == n {
                        vec![0]
                    } else if v_size[o] > 0 {
                        vec![8]
                    } else {
                        Vec::new()
                    };
                    let vl = Layout {
                        size: sz,
                        align: 8,
                        repr: Repr::Memory,
                        offsets: offs,
                        variant: vi as u32,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let vid = world.layouts.len() as u32;
                    world.layouts.push(std::sync::Arc::new(vl));
                    vid
                })
                .collect();
            let lay = Layout {
                size: sz,
                align: 8,
                repr: Repr::Memory,
                offsets: vec![0],
                variant: NONE,
                tag: Some((
                    tag_sc,
                    0,
                    Encoding::Niche {
                        untagged: n as u32,
                        lo: o as u32,
                        hi: o as u32,
                        start: 2,
                    },
                )),
                variants: v_layouts,
                flags: None,
            };
            let id = world.layouts.len() as u32;
            world.layouts.push(std::sync::Arc::new(lay));
            world.set_layout_id(ty, id);
            if raw_ty != ty {
                world.set_layout_id(raw_ty, id);
            }
            return Some(id);
        }
    }

    for n in 0..2 {
        let o = 1 - n;
        if let Some(nty) = v_single_ty[n]
            && v_size[n] >= 24
            && v_align[n] == 8
            && v_size[o] <= v_size[n] - 8
            && has_nonnull_ptr_field_at_zero(world, nty, 0)
        {
            let tag_sc = Scalar {
                prim: Prim::Ptr,
                signed: false,
                valid_lo: 0,
                valid_hi: u64::MAX as u128,
            };
            let sz = v_size[n];
            let v_layouts: Vec<u32> = (0..2)
                .map(|vi| {
                    let offs = if vi == n {
                        vec![0]
                    } else if v_size[o] > 0 {
                        vec![8]
                    } else {
                        Vec::new()
                    };
                    let vl = Layout {
                        size: sz,
                        align: 8,
                        repr: Repr::Memory,
                        offsets: offs,
                        variant: vi as u32,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let vid = world.layouts.len() as u32;
                    world.layouts.push(std::sync::Arc::new(vl));
                    vid
                })
                .collect();
            let lay = Layout {
                size: sz,
                align: 8,
                repr: Repr::Memory,
                offsets: vec![0],
                variant: NONE,
                tag: Some((
                    tag_sc,
                    0,
                    Encoding::Niche {
                        untagged: n as u32,
                        lo: o as u32,
                        hi: o as u32,
                        start: 0,
                    },
                )),
                variants: v_layouts,
                flags: None,
            };
            let id = world.layouts.len() as u32;
            world.layouts.push(std::sync::Arc::new(lay));
            world.set_layout_id(ty, id);
            if raw_ty != ty {
                world.set_layout_id(raw_ty, id);
            }
            return Some(id);
        }
    }

    for n in 0..2 {
        let o = 1 - n;
        if let Some(nty) = v_single_ty[n]
            && v_size[n] == 16
            && v_align[n] == 8
            && v_size[o] <= 8
            && world.tys.kind(nty) == K::Adt
        {
            let np = world.path(world.tys.a(nty));
            let pair_niche: Option<(Scalar, Scalar, u128)> = if np.ends_with("fs::ReadDir") {
                Some((
                    Scalar {
                        prim: Prim::Ptr,
                        signed: false,
                        valid_lo: 0,
                        valid_hi: u64::MAX as u128,
                    },
                    Scalar {
                        prim: Prim::I8,
                        signed: false,
                        valid_lo: 0,
                        valid_hi: 2,
                    },
                    2,
                ))
            } else if np.ends_with("time::SystemTime") {
                Some((
                    Scalar::int(Prim::I64, false),
                    Scalar {
                        prim: Prim::I32,
                        signed: false,
                        valid_lo: 0,
                        valid_hi: u32::MAX as u128,
                    },
                    u32::MAX as u128,
                ))
            } else {
                None
            };
            if let Some((first_sc, tag_sc, start)) = pair_niche {
                let v_layouts: Vec<u32> = (0..2)
                    .map(|vi| {
                        let offs = if vi == n || v_size[o] > 0 { vec![0] } else { Vec::new() };
                        let vl = Layout {
                            size: 16,
                            align: 8,
                            repr: Repr::Memory,
                            offsets: offs,
                            variant: vi as u32,
                            tag: None,
                            variants: Vec::new(),
                            flags: None,
                        };
                        let vid = world.layouts.len() as u32;
                        world.layouts.push(std::sync::Arc::new(vl));
                        vid
                    })
                    .collect();
                let lay = Layout {
                    size: 16,
                    align: 8,
                    repr: Repr::Pair(first_sc, tag_sc),
                    offsets: vec![0],
                    variant: NONE,
                    tag: Some((
                        tag_sc,
                        8,
                        Encoding::Niche {
                            untagged: n as u32,
                            lo: o as u32,
                            hi: o as u32,
                            start,
                        },
                    )),
                    variants: v_layouts,
                    flags: None,
                };
                let id = world.layouts.len() as u32;
                world.layouts.push(std::sync::Arc::new(lay));
                world.set_layout_id(ty, id);
                if raw_ty != ty {
                    world.set_layout_id(raw_ty, id);
                }
                return Some(id);
            }
        }
    }

    if v_size[0] == 8
        && v_size[1] == 8
        && v_align[0] == 8
        && v_align[1] == 8
        && let (Some(t0), Some(t1)) = (v_single_ty[0], v_single_ty[1])
        && let (Some(l0), Some(l1)) = (world.layout_id(t0), world.layout_id(t1))
        && let (Repr::Scalar(s0), Repr::Scalar(s1)) = (world.layouts[l0 as usize].repr, world.layouts[l1 as usize].repr)
        && s0.prim.bytes() == 8
        && s1.prim.bytes() == 8
    {
        let tag_sc = Scalar {
            prim: Prim::I64,
            signed: false,
            valid_lo: 0,
            valid_hi: 1,
        };
        let payload_sc = Scalar {
            prim: if s0.prim == Prim::Ptr || s1.prim == Prim::Ptr {
                Prim::Ptr
            } else {
                Prim::I64
            },
            signed: false,
            valid_lo: 0,
            valid_hi: u64::MAX as u128,
        };
        let v_layouts: Vec<u32> = (0..2)
            .map(|vi| {
                let vl = Layout {
                    size: 16,
                    align: 8,
                    repr: Repr::Memory,
                    offsets: vec![8],
                    variant: vi as u32,
                    tag: None,
                    variants: Vec::new(),
                    flags: None,
                };
                let vid = world.layouts.len() as u32;
                world.layouts.push(std::sync::Arc::new(vl));
                vid
            })
            .collect();
        let lay = Layout {
            size: 16,
            align: 8,
            repr: Repr::Pair(tag_sc, payload_sc),
            offsets: vec![0],
            variant: NONE,
            tag: Some((tag_sc, 0, Encoding::Direct)),
            variants: v_layouts,
            flags: None,
        };
        let id = world.layouts.len() as u32;
        world.layouts.push(std::sync::Arc::new(lay));
        world.set_layout_id(ty, id);
        if raw_ty != ty {
            world.set_layout_id(raw_ty, id);
        }
        return Some(id);
    }

    Some(base_id)
}

fn collect_sysroot_abi_tys(world: &mut World, crate_name: &str, rlib_monos: &[RlibMono]) -> Vec<Ty> {
    let mut out = Vec::new();
    for (mdef, margs, _, _, _, _) in rlib_monos {
        let raw_sig = world.def_ty[*mdef as usize];
        if raw_sig.is_none() {
            continue;
        }
        let sig = if margs.is_empty() {
            raw_sig
        } else {
            world.subst_ty(raw_sig, margs)
        };
        let sig = world.normalize_deep(sig);
        if world.tys.has_param(sig) || world.tys.has_infer(sig) {
            continue;
        }
        let parts: Vec<Ty> = world.tys.args_of(sig).to_vec();
        for p in parts {
            out.push(p);
        }
    }
    let opt_def = world.path_def("core::option::Option");
    let res_def = world.path_def("core::result::Result");
    if crate_name == "core" {
        if let (Some(rd), Some(fe)) = (res_def, world.path_def("core::fmt::Error")) {
            let fe_ty = world.tys.adt(fe, &[]);
            out.push(world.tys.adt(rd, &[Tys::UNIT, fe_ty]));
        }
        if let Some(od) = opt_def {
            let ref_str = world.tys.reference(Tys::STR, false);
            let u8_slice = world.tys.slice(Tys::U8);
            let ref_u8_slice = world.tys.reference(u8_slice, false);
            out.push(world.tys.adt(od, &[ref_str]));
            out.push(world.tys.adt(od, &[ref_u8_slice]));
        }
    }
    if crate_name == "alloc" {
        let u8_slice = world.tys.slice(Tys::U8);
        if let Some(cd) = world.path_def("alloc::borrow::Cow") {
            out.push(world.tys.adt(cd, &[Tys::REGION, Tys::STR]));
            out.push(world.tys.adt(cd, &[Tys::REGION, u8_slice]));
        }
        if let (Some(od), Some(sd)) = (opt_def, world.path_def("alloc::string::String")) {
            let s_ty = world.tys.adt(sd, &[]);
            out.push(world.tys.adt(od, &[s_ty]));
        }
        if let (Some(od), Some(vd), Some(gd)) = (opt_def, world.path_def("alloc::vec::Vec"), world.path_def("alloc::alloc::Global")) {
            let g_ty = world.tys.adt(gd, &[]);
            let v_ty = world.tys.adt(vd, &[Tys::U8, g_ty]);
            out.push(world.tys.adt(od, &[v_ty]));
        }
        if let (Some(od), Some(bd), Some(gd)) = (opt_def, world.path_def("alloc::boxed::Box"), world.path_def("alloc::alloc::Global")) {
            let g_ty = world.tys.adt(gd, &[]);
            let box_str = world.tys.adt(bd, &[Tys::STR, g_ty]);
            let box_u8s = world.tys.adt(bd, &[u8_slice, g_ty]);
            out.push(world.tys.adt(od, &[box_str]));
            out.push(world.tys.adt(od, &[box_u8s]));
        }
        if let (Some(od), Some(csd)) = (opt_def, world.path_def("alloc::ffi::c_str::CString")) {
            let cs_ty = world.tys.adt(csd, &[]);
            out.push(world.tys.adt(od, &[cs_ty]));
        }
    }
    if crate_name == "std" {
        let io_err = world
            .path_def("std::io::error::Error")
            .or_else(|| world.path_def("core::io::error::Error"))
            .map(|d| world.tys.adt(d, &[]));
        let os_str = world.path_def("std::ffi::os_str::OsString").map(|d| world.tys.adt(d, &[]));
        let path_buf = world.path_def("std::path::PathBuf").map(|d| world.tys.adt(d, &[]));
        let string_ty = world.path_def("alloc::string::String").map(|d| world.tys.adt(d, &[]));
        let vec_u8 = world
            .path_def("alloc::vec::Vec")
            .zip(world.path_def("alloc::alloc::Global"))
            .map(|(vd, gd)| {
                let g = world.tys.adt(gd, &[]);
                world.tys.adt(vd, &[Tys::U8, g])
            });
        let output_ty = world.path_def("std::process::Output").map(|d| world.tys.adt(d, &[]));
        let status_ty = world.path_def("std::process::ExitStatus").map(|d| world.tys.adt(d, &[]));
        let file_ty = world.path_def("std::fs::File").map(|d| world.tys.adt(d, &[]));
        let meta_ty = world.path_def("std::fs::Metadata").map(|d| world.tys.adt(d, &[]));
        let file_attr_ty = world.path_def("std::sys::fs::unix::FileAttr").map(|d| world.tys.adt(d, &[]));
        let read_dir_ty = world.path_def("std::fs::ReadDir").map(|d| world.tys.adt(d, &[]));
        let dir_entry_ty = world.path_def("std::fs::DirEntry").map(|d| world.tys.adt(d, &[]));
        let sys_time_ty = world.path_def("std::time::SystemTime").map(|d| world.tys.adt(d, &[]));
        let ref_path = world.path_def("std::path::Path").map(|d| {
            let p = world.tys.adt(d, &[]);
            world.tys.reference(p, false)
        });
        let ref_os_str = world.path_def("std::ffi::os_str::OsStr").map(|d| {
            let o = world.tys.adt(d, &[]);
            world.tys.reference(o, false)
        });
        let strip_err = world.path_def("std::path::StripPrefixError").map(|d| world.tys.adt(d, &[]));
        let thread_name_ty = world
            .path_def("std::thread::thread::thread_name_string::ThreadNameString")
            .map(|d| world.tys.adt(d, &[]));
        let thread_inner_ty = world.path_def("std::thread::thread::Inner").map(|d| world.tys.adt(d, &[]));
        let sys_cmd_ty = world
            .path_def("std::sys::process::unix::common::Command")
            .map(|d| world.tys.adt(d, &[]));
        for t in [
            output_ty,
            file_attr_ty,
            meta_ty,
            read_dir_ty,
            dir_entry_ty,
            sys_time_ty,
            thread_inner_ty,
            sys_cmd_ty,
        ]
        .into_iter()
        .flatten()
        {
            out.push(t);
        }
        if let Some(od) = opt_def {
            for t in [
                os_str,
                path_buf,
                string_ty,
                vec_u8,
                meta_ty,
                sys_time_ty,
                ref_path,
                ref_os_str,
                thread_name_ty,
            ]
            .into_iter()
            .flatten()
            {
                out.push(world.tys.adt(od, &[t]));
            }
        }
        if let (Some(rd), Some(rp), Some(se)) = (res_def, ref_path, strip_err) {
            out.push(world.tys.adt(rd, &[rp, se]));
        }
        if let (Some(rd), Some(ie)) = (res_def, io_err) {
            out.push(world.tys.adt(rd, &[Tys::UNIT, ie]));
            out.push(world.tys.adt(rd, &[Tys::USIZE, ie]));
            for t in [
                string_ty,
                vec_u8,
                os_str,
                path_buf,
                output_ty,
                status_ty,
                file_ty,
                meta_ty,
                read_dir_ty,
                dir_entry_ty,
                sys_time_ty,
            ]
            .into_iter()
            .flatten()
            {
                out.push(world.tys.adt(rd, &[t, ie]));
            }
        }
    }
    out
}

pub fn export_sysroot_libc_shim(core_static: &'static [u8], cfg: &[(String, Option<String>)]) -> Result<Vec<u8>, String> {
    let src = r#"
pub use core::ffi::c_void;
pub type c_char = i8;
pub type c_schar = i8;
pub type c_uchar = u8;
pub type c_short = i16;
pub type c_ushort = u16;
pub type c_int = i32;
pub type c_uint = u32;
pub type c_long = i64;
pub type c_ulong = u64;
pub type c_longlong = i64;
pub type c_ulonglong = u64;
pub type c_float = f32;
pub type c_double = f64;
pub type size_t = usize;
pub type ssize_t = isize;
pub type ptrdiff_t = isize;
pub type intptr_t = isize;
pub type uintptr_t = usize;
pub type off_t = i64;
pub type off64_t = i64;
pub type loff_t = i64;
pub type mode_t = u32;
pub type uid_t = u32;
pub type gid_t = u32;
pub type pid_t = i32;
pub type dev_t = u64;
pub type ino_t = u64;
pub type ino64_t = u64;
pub type nlink_t = u64;
pub type blksize_t = i64;
pub type blkcnt_t = i64;
pub type blkcnt64_t = i64;
pub type time_t = i64;
pub type suseconds_t = i64;
pub type clockid_t = i32;
pub type socklen_t = u32;
pub type sa_family_t = u16;
pub type in_port_t = u16;
pub type in_addr_t = u32;
pub type pthread_t = u64;
pub type nfds_t = u64;
pub type rlim_t = u64;
pub type rlim64_t = u64;
pub type id_t = u32;
pub type lwpid_t = i32;
pub type fsblkcnt_t = u64;
pub type fsfilcnt_t = u64;
#[repr(C)]
pub struct timespec { pub tv_sec: time_t, pub tv_nsec: c_long }
#[repr(C)]
pub struct timeval { pub tv_sec: time_t, pub tv_usec: suseconds_t }
#[repr(C)]
pub struct iovec { pub iov_base: *mut c_void, pub iov_len: size_t }
#[repr(C)]
pub struct statx_timestamp { pub tv_sec: i64, pub tv_nsec: u32, pub __statx_timestamp_pad1: [i32; 1] }
#[repr(C)]
pub struct stat {
    pub st_dev: dev_t,
    pub st_ino: ino_t,
    pub st_nlink: nlink_t,
    pub st_mode: mode_t,
    pub st_uid: uid_t,
    pub st_gid: gid_t,
    pub __pad0: c_int,
    pub st_rdev: dev_t,
    pub st_size: off_t,
    pub st_blksize: blksize_t,
    pub st_blocks: blkcnt_t,
    pub st_atime: time_t,
    pub st_atime_nsec: i64,
    pub st_mtime: time_t,
    pub st_mtime_nsec: i64,
    pub st_ctime: time_t,
    pub st_ctime_nsec: i64,
    pub __unused: [i64; 3],
}
pub type stat64 = stat;
#[repr(C)]
pub struct statx {
    pub stx_mask: u32,
    pub stx_blksize: u32,
    pub stx_attributes: u64,
    pub stx_nlink: u32,
    pub stx_uid: u32,
    pub stx_gid: u32,
    pub stx_mode: u16,
    pub __statx_pad1: [u16; 1],
    pub stx_ino: u64,
    pub stx_size: u64,
    pub stx_blocks: u64,
    pub stx_attributes_mask: u64,
    pub stx_atime: statx_timestamp,
    pub stx_btime: statx_timestamp,
    pub stx_ctime: statx_timestamp,
    pub stx_mtime: statx_timestamp,
    pub stx_rdev_major: u32,
    pub stx_rdev_minor: u32,
    pub stx_dev_major: u32,
    pub stx_dev_minor: u32,
    pub stx_mnt_id: u64,
    pub stx_dio_mem_align: u32,
    pub stx_dio_offset_align: u32,
    pub __statx_pad3: [u64; 12],
}
#[repr(C)]
pub struct sockaddr { pub sa_family: sa_family_t, pub sa_data: [c_char; 14] }
#[repr(C)]
pub struct sockaddr_storage { pub ss_family: sa_family_t, pub __ss_padding: [u8; 118], pub __ss_align: size_t }
#[repr(C)]
pub struct sockaddr_un { pub sun_family: sa_family_t, pub sun_path: [c_char; 108] }
#[repr(C)]
pub struct in_addr { pub s_addr: in_addr_t }
#[repr(C)]
pub struct in6_addr { pub s6_addr: [u8; 16] }
#[repr(C)]
pub struct sockaddr_in { pub sin_family: sa_family_t, pub sin_port: in_port_t, pub sin_addr: in_addr, pub sin_zero: [u8; 8] }
#[repr(C)]
pub struct sockaddr_in6 { pub sin6_family: sa_family_t, pub sin6_port: in_port_t, pub sin6_flowinfo: u32, pub sin6_addr: in6_addr, pub sin6_scope_id: u32 }
#[repr(C)]
pub struct dirent64 { pub d_ino: ino64_t, pub d_off: off64_t, pub d_reclen: c_ushort, pub d_type: c_uchar, pub d_name: [c_char; 256] }
pub enum DIR {}
#[repr(C)]
pub struct sigset_t { pub __val: [c_ulong; 16] }
#[repr(C)]
pub struct stack_t { pub ss_sp: *mut c_void, pub ss_flags: c_int, pub ss_size: size_t }
#[repr(C)]
pub struct ucred { pub pid: pid_t, pub uid: uid_t, pub gid: gid_t }
#[repr(C)]
pub struct flock { pub l_type: c_short, pub l_whence: c_short, pub l_start: off_t, pub l_len: off_t, pub l_pid: pid_t }
#[repr(C)]
pub struct pthread_attr_t { pub __size: [u64; 7] }
#[repr(C)]
pub struct posix_spawn_file_actions_t { pub __allocated: c_int, pub __used: c_int, pub __actions: *mut c_void, pub __pad: [c_int; 16] }
#[repr(C)]
pub struct posix_spawnattr_t { pub __flags: c_short, pub __pgrp: pid_t, pub __sd: sigset_t, pub __ss: sigset_t, pub __sp: c_int, pub __policy: c_int, pub __pad: [c_int; 16] }
pub const STDIN_FILENO: c_int = 0;
pub const STDOUT_FILENO: c_int = 1;
pub const STDERR_FILENO: c_int = 2;
pub const EXIT_SUCCESS: c_int = 0;
pub const EXIT_FAILURE: c_int = 1;
pub const AF_UNIX: c_int = 1;
pub const AF_INET: c_int = 2;
pub const AF_INET6: c_int = 10;
pub const SOL_SOCKET: c_int = 1;
pub const IPPROTO_TCP: c_int = 6;
pub const MSG_PEEK: c_int = 2;
pub const MSG_NOSIGNAL: c_int = 0x4000;
pub const SO_LINGER: c_int = 13;
pub const SO_PEERCRED: c_int = 17;
pub const SCM_RIGHTS: c_int = 1;
pub const AT_FDCWD: c_int = -100;
pub const CLOCK_MONOTONIC: clockid_t = 1;
pub const EBADF: c_int = 9;
pub const EINVAL: c_int = 22;
pub const ENOSYS: c_int = 38;
pub const EOPNOTSUPP: c_int = 95;
pub const EOVERFLOW: c_int = 75;
pub const EPERM: c_int = 1;
pub const EXDEV: c_int = 18;
pub const SIGPIPE: c_int = 13;
"#;
    let empty_env = crate::macros::MacroEnv::default();
    let root_sf = expand_file_with_library("<libc>", src, nanorust_syntax::Edition::E2021, true, Some(cfg), &empty_env, None);
    let mut load = |_p: &str, _m: &str, _ep: &str| -> Option<SourceFile> { None };
    let config = ColdConfig {
        crate_name: "libc".to_string(),
        cfg: Some(cfg.to_vec()),
        overflow_checks: true,
        panic_symbols: BTreeMap::new(),
        workspace_deps: Vec::new(),
    };
    let empty_aliases = BTreeMap::new();
    let mut built =
        build_crate_signatures_only(root_sf, &mut load, vec![core_static], config, &empty_aliases).map_err(|e| format!("libc: {e:?}"))?;
    Ok(emit_sysroot_nrx(&mut built, "libc", &[], &[]))
}

fn collect_sysroot_runtime_shims(rlib_bytes: &[u8], extra_rlib_bytes: &[&[u8]]) -> Vec<String> {
    let mut syms = std::collections::BTreeSet::new();
    if !rlib_bytes.is_empty() {
        collect_rlib_defined_syms_pure(rlib_bytes, &mut syms);
    }
    for extra in extra_rlib_bytes {
        if !extra.is_empty() {
            collect_rlib_defined_syms_pure(extra, &mut syms);
        }
    }
    syms.into_iter()
        .filter(|s| {
            s.ends_with("11___rdl_alloc")
                || s.ends_with("13___rdl_dealloc")
                || s.ends_with("13___rdl_realloc")
                || s.ends_with("18___rdl_alloc_zeroed")
                || s.ends_with("12___rust_alloc")
                || s.ends_with("14___rust_dealloc")
                || s.ends_with("14___rust_realloc")
                || s.ends_with("19___rust_alloc_zeroed")
                || s.ends_with("9panicking12catch_unwind7cleanup")
                || s.ends_with("10rust_panic")
                || s.ends_with("12___rust_abort")
                || s.ends_with("25___rdl_alloc_error_handler")
        })
        .collect()
}
