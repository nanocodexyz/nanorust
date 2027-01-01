use nanorust_syntax::builtin::{ArgRef, Count, Piece, concat_piece, parse_template, string_literal, unescape};
use nanorust_syntax::{Edition, File, N, T};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::path::Path;
use std::sync::OnceLock;

pub type FileReader<'a> = &'a dyn Fn(&str) -> Option<Vec<u8>>;

#[derive(Default)]
pub struct MacroEnv<'a> {
    pub env: Option<&'a BTreeMap<String, String>>,
    pub read_file: Option<FileReader<'a>>,
}

pub fn expand(
    source: &str,
    path: &str,
    edition: Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
) -> (String, File) {
    expand_with_env(source, path, edition, overflow_checks, cfg, &MacroEnv::default())
}

pub fn expand_with_env(
    source: &str,
    path: &str,
    edition: Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    menv: &MacroEnv<'_>,
) -> (String, File) {
    expand_inner(source, path, edition, overflow_checks, cfg, menv, None)
}

pub fn expand_only(
    source: &str,
    path: &str,
    edition: Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    only_fns: &BTreeSet<&str>,
) -> (String, File) {
    expand_inner(source, path, edition, overflow_checks, cfg, &MacroEnv::default(), Some(only_fns))
}

pub fn expand_parsed(
    mut current: String,
    mut file: File,
    path: &str,
    edition: Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
) -> (String, File) {
    let menv = MacroEnv::default();
    for _pass in 0..6 {
        let edits = collect_edits(&current, &file, path, overflow_checks, cfg, &menv, None);
        if edits.is_empty() {
            break;
        }
        let (next, need_more) = apply_edits(&current, edits);
        let mut next_file = File::default();
        if next_file.parse(&next, edition).is_some() {
            break;
        }
        current = next;
        file = next_file;
        if !need_more {
            break;
        }
    }
    if is_standalone_mode(&current, cfg) {
        for _rw in 0..3 {
            let Some(rewritten) = rewrite_standalone_exprs(&current, &file) else {
                break;
            };
            let mut next_file = File::default();
            if next_file.parse(&rewritten, edition).is_some() {
                break;
            }
            current = rewritten;
            file = next_file;
        }
        if let Some(injected) = inject_standalone_prelude(&current, &file, path, cfg) {
            let mut next_file = File::default();
            if next_file.parse(&injected, edition).is_none() {
                current = injected;
                file = next_file;
            }
        }
    }
    (current, file)
}

pub fn expand_only_parsed(
    mut current: String,
    mut file: File,
    path: &str,
    edition: Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    only_fns: &BTreeSet<&str>,
) -> (String, File) {
    let menv = MacroEnv::default();
    for _pass in 0..6 {
        let edits = collect_edits(&current, &file, path, overflow_checks, cfg, &menv, Some(only_fns));
        if edits.is_empty() {
            break;
        }
        let (next, need_more) = apply_edits(&current, edits);
        let mut next_file = File::default();
        if next_file.parse(&next, edition).is_some() {
            break;
        }
        current = next;
        file = next_file;
        if !need_more {
            break;
        }
    }
    (current, file)
}

fn load_macro_use_mod_text(base_dir: &Path, mod_name: &str, reader: FileReader<'_>) -> Option<String> {
    let c1 = base_dir.join(format!("{mod_name}.rs"));
    if let Some(s) = c1.to_str()
        && let Some(bytes) = reader(s)
        && let Ok(text) = String::from_utf8(bytes)
    {
        return Some(text);
    }
    let c2 = base_dir.join(mod_name).join("mod.rs");
    if let Some(s) = c2.to_str()
        && let Some(bytes) = reader(s)
        && let Ok(text) = String::from_utf8(bytes)
    {
        return Some(text);
    }
    None
}

fn normalize_nested_path_macro_rep(source: &str) -> Option<String> {
    if !source.contains("macro_rules!") || !source.contains(")::+") {
        return None;
    }
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len());
    let mut i = 0usize;
    let mut changed = false;
    while i < bytes.len() {
        if i + 3 < bytes.len() && bytes[i] == b'$' && bytes[i + 1] == b'(' && bytes[i + 2] == b'$' {
            let id_start = i + 3;
            let mut j = id_start;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            if j > id_start {
                let ident = &source[id_start..j];
                if source[j..].starts_with(":ident)::+") {
                    out.push('$');
                    out.push_str(ident);
                    out.push_str(":path");
                    i = j + ":ident)::+".len();
                    changed = true;
                    continue;
                }
                if source[j..].starts_with(")::+") {
                    out.push('$');
                    out.push_str(ident);
                    i = j + ")::+".len();
                    changed = true;
                    continue;
                }
            }
        }
        let ch = source[i..].chars().next().unwrap_or(' ');
        out.push(ch);
        i += ch.len_utf8();
    }
    changed.then_some(out)
}

pub(crate) fn expand_macro_use_mods(
    source: &str,
    path: &str,
    edition: Edition,
    cfg: Option<&[(String, Option<String>)]>,
    menv: &MacroEnv<'_>,
) -> Option<String> {
    if !crate::program::has_macro_invocation(source) {
        return None;
    }
    let norm_src = normalize_nested_path_macro_rep(source);
    let working = norm_src.as_deref().unwrap_or(source);
    let cfg_pairs: Vec<(&str, Option<&str>)> = cfg.unwrap_or(&[]).iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect();
    let env_pairs: Vec<(&str, &str)> = menv
        .env
        .map(|m| m.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect())
        .unwrap_or_default();
    let env_opt = (!env_pairs.is_empty()).then_some(env_pairs.as_slice());
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    if let Some(reader) = menv.read_file
        && let Some(parent) = Path::new(path).parent()
    {
        let stem = Path::new(path).file_stem().and_then(|s| s.to_str()).unwrap_or("");
        let mut loaded_keys = BTreeSet::new();
        let mut add_mods_from = |dir: &Path, text: &str, lib: &mut nanorust_syntax::expand::Library| {
            let before = Path::new(path)
                .strip_prefix(dir)
                .ok()
                .and_then(|p| p.iter().next())
                .and_then(|p| Path::new(p).file_stem())
                .and_then(OsStr::to_str);
            let mut pending = crate::program::macro_use_modules(text, edition, cfg, before)
                .into_iter()
                .map(|name| (dir.to_path_buf(), name))
                .collect::<Vec<_>>();
            while let Some((parent, name)) = pending.pop() {
                let subdir = parent.join(&name);
                if !loaded_keys.insert(subdir.clone()) {
                    continue;
                }
                let Some(mod_text) = load_macro_use_mod_text(&parent, &name, reader) else {
                    continue;
                };
                if mod_text.contains("macro_rules!") {
                    let n = normalize_nested_path_macro_rep(&mod_text);
                    lib.add_local_source("", n.as_deref().unwrap_or(&mod_text), edition, &cfg_pairs);
                }
                for child in crate::program::macro_use_modules(&mod_text, edition, cfg, None) {
                    pending.push((subdir.clone(), child));
                }
            }
        };
        let own_dir = if matches!(stem, "lib" | "main" | "mod") {
            parent.to_path_buf()
        } else {
            parent.join(stem)
        };
        const MAX_MACRO_SCOPE_DEPTH: usize = 32;
        let manifest_dir = menv.env.and_then(|env| env.get("CARGO_MANIFEST_DIR")).map(Path::new);
        let mut ancestors = Vec::new();
        for dir in parent.ancestors().take(MAX_MACRO_SCOPE_DEPTH) {
            if manifest_dir.is_some_and(|root| !dir.starts_with(root)) {
                break;
            }
            let mut hit_root = false;
            for (cand, is_root) in [
                (dir.join("mod.rs"), false),
                (dir.with_extension("rs"), false),
                (dir.join("lib.rs"), true),
                (dir.join("main.rs"), true),
            ] {
                if manifest_dir.is_some_and(|root| !cand.starts_with(root)) {
                    continue;
                }
                let Some(cs) = cand.to_str() else { continue };
                if cs == path {
                    hit_root |= is_root;
                } else if let Some(bytes) = reader(cs)
                    && let Ok(text) = String::from_utf8(bytes)
                {
                    ancestors.push((dir, cand, text));
                    hit_root |= is_root;
                }
            }
            if hit_root {
                break;
            }
        }
        for (dir, cand, text) in ancestors.into_iter().rev() {
            add_mods_from(dir, &text, &mut macro_lib);
            if !text.contains("macro_rules!") {
                continue;
            }
            let mut scoped = macro_lib.clone();
            let normalized = normalize_nested_path_macro_rep(&text);
            scoped.add_local_source("", normalized.as_deref().unwrap_or(&text), edition, &cfg_pairs);
            let expanded = if scoped.any_invoked_in(&text) {
                let opts = nanorust_syntax::expand::Options {
                    edition,
                    file_name: cand.to_str().unwrap_or_default(),
                    crate_name: "",
                    cfg: &cfg_pairs,
                    env: env_opt,
                    library: Some(&scoped),
                    read: None,
                };
                nanorust_syntax::expand::expand_with(&text, &opts).ok().map(|exp| exp.source)
            } else {
                None
            };
            let rules = expanded.as_deref().unwrap_or(&text);
            let normalized = normalize_nested_path_macro_rep(rules);
            macro_lib.add_local_source("", normalized.as_deref().unwrap_or(rules), edition, &cfg_pairs);
        }
        add_mods_from(&own_dir, working, &mut macro_lib);
    }
    macro_lib.retain_textual_macros();
    let has_lib_hit = !macro_lib.is_empty() && macro_lib.any_invoked_in(working);
    if !has_lib_hit && norm_src.is_none() {
        return None;
    }
    let options = nanorust_syntax::expand::Options {
        edition,
        file_name: path,
        crate_name: "",
        cfg: &cfg_pairs,
        env: env_opt,
        library: (!macro_lib.is_empty()).then_some(&macro_lib),
        read: None,
    };
    let Ok(exp) = nanorust_syntax::expand::expand_with(working, &options) else {
        return None;
    };
    let out = if exp.source.contains("__nanorust_format_args__") {
        exp.source.replace("__nanorust_format_args__", "format_args!")
    } else {
        exp.source
    };
    (out != source).then_some(out)
}

fn expand_inner(
    source: &str,
    path: &str,
    edition: Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    menv: &MacroEnv<'_>,
    only_fns: Option<&BTreeSet<&str>>,
) -> (String, File) {
    let mut current = if only_fns.is_none()
        && let Some(expanded) = expand_macro_use_mods(source, path, edition, cfg, menv)
    {
        expanded
    } else {
        source.to_string()
    };
    let mut file = File::default();
    if file.parse(&current, edition).is_some() {
        return (current, file);
    }
    for _pass in 0..6 {
        let edits = collect_edits(&current, &file, path, overflow_checks, cfg, menv, only_fns);
        if edits.is_empty() {
            break;
        }
        let (next, need_more) = apply_edits(&current, edits);
        let mut next_file = File::default();
        if next_file.parse(&next, edition).is_some() {
            break;
        }
        current = next;
        file = next_file;
        if !need_more {
            break;
        }
    }
    if only_fns.is_none() && is_standalone_mode(&current, cfg) {
        for _rw in 0..3 {
            let Some(rewritten) = rewrite_standalone_exprs(&current, &file) else {
                break;
            };
            let mut next_file = File::default();
            if next_file.parse(&rewritten, edition).is_some() {
                break;
            }
            current = rewritten;
            file = next_file;
        }
        if let Some(injected) = inject_standalone_prelude(&current, &file, path, cfg) {
            let mut next_file = File::default();
            if next_file.parse(&injected, edition).is_none() {
                current = injected;
                file = next_file;
            }
        }
    }
    (current, file)
}

fn apply_edits(source: &str, mut edits: Vec<(usize, usize, String)>) -> (String, bool) {
    edits.sort_by_key(|(start, end, _)| (*start, std::cmp::Reverse(*end)));
    let mut filtered: Vec<(usize, usize, String)> = Vec::with_capacity(edits.len());
    let mut last_end = 0usize;
    let mut need_more = false;
    for (start, end, text) in edits {
        if start < last_end {
            need_more = true;
            continue;
        }
        if !need_more && text.as_bytes().iter().any(|&b| b == b'!' || b == b'#') {
            need_more = true;
        }
        last_end = end;
        filtered.push((start, end, text));
    }
    let mut out = String::with_capacity(source.len() + 256);
    let mut cursor = 0usize;
    for (start, end, text) in filtered {
        out.push_str(&source[cursor..start]);
        let orig_newlines = source[start..end].bytes().filter(|&b| b == b'\n').count();
        let repl_newlines = text.bytes().filter(|&b| b == b'\n').count();
        let must_keep_newlines = text.as_bytes().windows(2).any(|w| w[0] == b'/' && w[1] == b'/')
            || text.contains("\\\n")
            || text.contains("\\\r\n")
            || text.contains("r\"")
            || text.contains("r#\"")
            || repl_newlines > orig_newlines + 4;
        if repl_newlines <= orig_newlines {
            out.push_str(&text);
            for _ in 0..(orig_newlines - repl_newlines) {
                out.push('\n');
            }
        } else if must_keep_newlines {
            out.push_str(&text);
            if !text.ends_with('\n') {
                out.push('\n');
            }
        } else {
            let mut kept = 0usize;
            for ch in text.chars() {
                if ch == '\n' {
                    if kept < orig_newlines {
                        out.push('\n');
                        kept += 1;
                    } else {
                        out.push(' ');
                    }
                } else {
                    out.push(ch);
                }
            }
        }
        cursor = end;
    }
    out.push_str(&source[cursor..]);
    (out, need_more)
}

fn selected_fn_ranges(source: &str, file: &File, only_fns: &BTreeSet<&str>) -> Vec<(u32, u32)> {
    let mut ranges = Vec::new();
    let count = file.ast.kind.len();
    for node in 0..count {
        if file.ast.kind[node] != N::ItemFn {
            continue;
        }
        let lo = file.ast.lo[node] as usize;
        let hi = file.ast.hi[node] as usize;
        if lo >= hi || hi > file.tokens.kind.len() {
            continue;
        }
        let Some(kw) = (lo..hi).find(|&t| file.tokens.kind[t] == T::KwFn) else {
            continue;
        };
        let name_tok = kw + 1;
        if name_tok >= hi || !file.tokens.kind[name_tok].is_ident_like() {
            continue;
        }
        let s = file.tokens.start[name_tok] as usize;
        let e = file.tokens.end[name_tok] as usize;
        let name = source[s..e].strip_prefix("r#").unwrap_or(&source[s..e]);
        if only_fns.contains(name) {
            ranges.push((lo as u32, hi as u32));
        }
    }
    ranges
}

fn collect_edits(
    source: &str,
    file: &File,
    path: &str,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    menv: &MacroEnv<'_>,
    only_fns: Option<&BTreeSet<&str>>,
) -> Vec<(usize, usize, String)> {
    let mut edits = Vec::new();
    let ranges = only_fns.map(|set| selected_fn_ranges(source, file, set));
    let count = file.ast.kind.len();
    let tok_len = file.tokens.kind.len();
    let has_attr = source.contains('#');
    let pound_toks: Vec<u32> = if cfg.is_some() && has_attr && source.contains("cfg") {
        let mut out = Vec::new();
        for i in 0..tok_len.saturating_sub(3) {
            if file.tokens.kind[i] == T::Pound
                && file.tokens.kind[i + 1] == T::OpenBracket
                && file.tokens.kind[i + 3] == T::OpenParen
                && slice_text(source, file, i + 2, i + 3) == "cfg"
            {
                out.push(i as u32);
            }
        }
        out
    } else {
        Vec::new()
    };
    let mut children_buf: Vec<u32> = Vec::new();
    let mut arg_children_buf: Vec<u32> = Vec::new();
    let mut attr_spans_buf: Vec<(usize, usize)> = Vec::new();
    for node in 0..count {
        let kind = file.ast.kind[node];
        if !matches!(
            kind,
            N::ExprMac
                | N::StmtMac
                | N::ItemMacCall
                | N::TyMac
                | N::StmtLet
                | N::Param
                | N::ClosureParam
                | N::ExprCall
                | N::ExprMethod
                | N::ExprArray
                | N::ExprTuple
                | N::Attr
        ) {
            continue;
        }
        if !has_attr && !matches!(kind, N::ExprMac | N::StmtMac | N::ItemMacCall | N::TyMac) {
            continue;
        }
        if kind == N::StmtLet {
            if let Some(cfg_list) = cfg {
                let slo = file.ast.lo[node] as usize;
                let shi = file.ast.hi[node] as usize;
                if slo < shi && shi <= tok_len && file.tokens.kind[slo] == T::Pound {
                    children_buf.clear();
                    file.ast.children(node as u32, &mut children_buf);
                    attr_spans_buf.clear();
                    let mut cfg_disabled = false;
                    for &child in &children_buf {
                        let c = child as usize;
                        if file.ast.kind[c] == N::Attr {
                            let alo = file.ast.lo[c] as usize;
                            let ahi = file.ast.hi[c] as usize;
                            if alo < ahi && ahi <= tok_len {
                                if alo + 4 < ahi
                                    && file.tokens.kind[alo] == T::Pound
                                    && file.tokens.kind[alo + 1] == T::OpenBracket
                                    && slice_text(source, file, alo + 2, alo + 3) == "cfg"
                                    && file.tokens.kind[alo + 3] == T::OpenParen
                                    && let Some(close) = matching_close(&file.tokens.kind, alo + 3, ahi)
                                    && eval_cfg_tokens(source, file, alo + 4, close, cfg_list) == Some(false)
                                {
                                    cfg_disabled = true;
                                }
                                attr_spans_buf.push((file.tokens.start[alo] as usize, file.tokens.end[ahi - 1] as usize));
                            }
                        }
                    }
                    if cfg_disabled {
                        let del_start = file.tokens.start[slo] as usize;
                        let del_end = file.tokens.end[shi - 1] as usize;
                        edits.push((del_start, del_end, String::new()));
                    } else {
                        for &(s, e) in &attr_spans_buf {
                            edits.push((s, e, String::new()));
                        }
                    }
                }
            }
            continue;
        }
        if kind == N::Param || kind == N::ClosureParam {
            let plo = file.ast.lo[node] as usize;
            let phi = file.ast.hi[node] as usize;
            if plo < phi && phi <= tok_len && file.tokens.kind[plo] == T::Pound {
                attr_spans_buf.clear();
                let mut cfg_disabled = false;
                children_buf.clear();
                file.ast.children(node as u32, &mut children_buf);
                for &child in &children_buf {
                    let c = child as usize;
                    if file.ast.kind[c] == N::Attr {
                        let alo = file.ast.lo[c] as usize;
                        let ahi = file.ast.hi[c] as usize;
                        if alo < ahi && ahi <= tok_len {
                            if let Some(cfg_list) = cfg
                                && alo + 4 < ahi
                                && file.tokens.kind[alo] == T::Pound
                                && file.tokens.kind[alo + 1] == T::OpenBracket
                                && slice_text(source, file, alo + 2, alo + 3) == "cfg"
                                && file.tokens.kind[alo + 3] == T::OpenParen
                                && let Some(close) = matching_close(&file.tokens.kind, alo + 3, ahi)
                                && eval_cfg_tokens(source, file, alo + 4, close, cfg_list) == Some(false)
                            {
                                cfg_disabled = true;
                            }
                            attr_spans_buf.push((file.tokens.start[alo] as usize, file.tokens.end[ahi - 1] as usize));
                        }
                    }
                }
                if cfg_disabled {
                    let mut del_start = file.tokens.start[plo] as usize;
                    let mut del_end = file.tokens.end[phi - 1] as usize;
                    if phi < tok_len && file.tokens.kind[phi] == T::Comma {
                        del_end = file.tokens.end[phi] as usize;
                    } else if plo > 0 && file.tokens.kind[plo - 1] == T::Comma {
                        del_start = file.tokens.start[plo - 1] as usize;
                    }
                    edits.push((del_start, del_end, String::new()));
                } else {
                    for &(s, e) in &attr_spans_buf {
                        edits.push((s, e, String::new()));
                    }
                }
            }
            continue;
        }
        if matches!(kind, N::ExprCall | N::ExprMethod | N::ExprArray | N::ExprTuple) {
            if let Some(cfg_list) = cfg
                && !pound_toks.is_empty()
            {
                let clo = file.ast.lo[node] as usize;
                let chi = file.ast.hi[node] as usize;
                let p_idx = pound_toks.partition_point(|&p| (p as usize) < clo);
                if clo < chi && chi <= tok_len && p_idx < pound_toks.len() && (pound_toks[p_idx] as usize) < chi {
                    children_buf.clear();
                    file.ast.children(node as u32, &mut children_buf);
                    let has_receiver = matches!(kind, N::ExprCall | N::ExprMethod);
                    for &arg in children_buf.iter().skip(usize::from(has_receiver)) {
                        let a = arg as usize;
                        let alo_arg = file.ast.lo[a] as usize;
                        let ahi_arg = file.ast.hi[a] as usize;
                        if alo_arg >= ahi_arg || ahi_arg > tok_len || file.tokens.kind[alo_arg] != T::Pound {
                            continue;
                        }
                        arg_children_buf.clear();
                        file.ast.children(arg, &mut arg_children_buf);
                        attr_spans_buf.clear();
                        let mut cfg_disabled = false;
                        for &ac in &arg_children_buf {
                            let c = ac as usize;
                            if file.ast.kind[c] == N::Attr {
                                let alo = file.ast.lo[c] as usize;
                                let ahi = file.ast.hi[c] as usize;
                                if alo < ahi && ahi <= tok_len {
                                    if alo + 4 < ahi
                                        && file.tokens.kind[alo] == T::Pound
                                        && file.tokens.kind[alo + 1] == T::OpenBracket
                                        && slice_text(source, file, alo + 2, alo + 3) == "cfg"
                                        && file.tokens.kind[alo + 3] == T::OpenParen
                                        && let Some(close) = matching_close(&file.tokens.kind, alo + 3, ahi)
                                        && eval_cfg_tokens(source, file, alo + 4, close, cfg_list) == Some(false)
                                    {
                                        cfg_disabled = true;
                                    }
                                    attr_spans_buf.push((file.tokens.start[alo] as usize, file.tokens.end[ahi - 1] as usize));
                                }
                            }
                        }
                        if cfg_disabled {
                            let mut del_start = file.tokens.start[alo_arg] as usize;
                            let mut del_end = file.tokens.end[ahi_arg - 1] as usize;
                            if ahi_arg < tok_len && file.tokens.kind[ahi_arg] == T::Comma {
                                del_end = file.tokens.end[ahi_arg] as usize;
                            } else if has_receiver && alo_arg > 0 && file.tokens.kind[alo_arg - 1] == T::Comma {
                                del_start = file.tokens.start[alo_arg - 1] as usize;
                            }
                            edits.push((del_start, del_end, String::new()));
                        } else {
                            for &(s, e) in &attr_spans_buf {
                                edits.push((s, e, String::new()));
                            }
                        }
                    }
                }
            }
            continue;
        }
        if kind == N::Attr {
            let alo = file.ast.lo[node] as usize;
            let ahi = file.ast.hi[node] as usize;
            if alo < ahi && ahi <= tok_len {
                if let Some(ranges) = &ranges
                    && !ranges.iter().any(|&(rlo, rhi)| (alo as u32) >= rlo && (ahi as u32) <= rhi)
                {
                    continue;
                }
                if let Some(repl) = expand_attr_passthrough(source, file, alo, ahi, cfg) {
                    let s = file.tokens.start[alo] as usize;
                    let e = file.tokens.end[ahi - 1] as usize;
                    edits.push((s, e, repl));
                }
            }
            continue;
        }
        if kind != N::ExprMac && kind != N::StmtMac && kind != N::ItemMacCall && kind != N::TyMac {
            continue;
        }
        let orig_lo = file.ast.lo[node] as usize;
        let mut lo = orig_lo;
        let hi = file.ast.hi[node] as usize;
        if lo >= hi || hi > file.tokens.kind.len() {
            continue;
        }
        if kind == N::StmtMac {
            let src = crate::syn::Src {
                source,
                tokens: &file.tokens,
                ast: &file.ast,
            };
            if crate::collect::cfg_off(&src, cfg, node as u32) {
                edits.push((file.tokens.start[lo] as usize, file.tokens.end[hi - 1] as usize, String::new()));
                continue;
            }
            lo = nanorust_syntax::spans::skip_outer_attrs(&file.tokens, lo as u32, hi as u32) as usize;
        }
        let mut item_cfg_disabled = false;
        let mut item_had_cfg = false;
        if kind == N::ItemMacCall {
            let cfg_list = match cfg {
                Some(c) => c,
                None => default_host_cfg(),
            };
            while lo < hi && file.tokens.kind[lo] == T::Pound {
                lo += 1;
                let is_inner = lo < hi && file.tokens.kind[lo] == T::Bang;
                if is_inner {
                    lo += 1;
                }
                if lo < hi && file.tokens.kind[lo] == T::OpenBracket {
                    let Some(c) = matching_close(&file.tokens.kind, lo, hi) else {
                        break;
                    };
                    if !is_inner
                        && lo + 2 < c
                        && slice_text(source, file, lo + 1, lo + 2) == "cfg"
                        && file.tokens.kind[lo + 2] == T::OpenParen
                        && let Some(pred_close) = matching_close(&file.tokens.kind, lo + 2, c)
                    {
                        item_had_cfg = true;
                        if !eval_cfg_tokens(source, file, lo + 3, pred_close, cfg_list).unwrap_or(false) {
                            item_cfg_disabled = true;
                        }
                    }
                    lo = c + 1;
                }
            }
            if lo >= hi {
                continue;
            }
        }
        if let Some(ranges) = &ranges
            && !ranges.iter().any(|&(rlo, rhi)| (lo as u32) >= rlo && (hi as u32) <= rhi)
        {
            continue;
        }
        let bang = (lo..hi).find(|&tok| file.tokens.kind[tok] == T::Bang);
        let Some(bang) = bang else { continue };
        if bang + 1 >= hi || !file.tokens.kind[bang + 1].is_open() {
            continue;
        }
        let name = macro_name(source, file, lo, bang);
        if kind == N::StmtMac
            && bang > lo + 1
            && matches!(
                name.as_str(),
                "assert" | "assert_eq" | "assert_ne" | "debug_assert" | "debug_assert_eq" | "debug_assert_ne"
            )
        {
            let root = if file.tokens.kind[lo] == T::Colon { lo + 2 } else { lo };
            if bang != root + 4 || !matches!(slice_text(source, file, root, root + 1), "std" | "core") {
                continue;
            }
        }
        let open = bang + 1;
        let Some(close) = matching_close(&file.tokens.kind, open, hi) else {
            continue;
        };
        let is_stmt = kind == N::StmtMac;
        let inner_start = file.tokens.end[open] as usize;
        let inner_end = file.tokens.start[close] as usize;
        if inner_start > inner_end || inner_end > source.len() {
            continue;
        }
        let span_start = file.tokens.start[lo] as usize;
        let span_end = file.tokens.end[hi - 1] as usize;
        if kind == N::ItemMacCall {
            if (name == "cfg_if" || name == "cfg_select") && item_cfg_disabled {
                let full_start = file.tokens.start[orig_lo] as usize;
                edits.push((full_start, span_end, String::new()));
                continue;
            }
            if name == "thread_local"
                && let Some(repl) = expand_thread_local_item(source, file, open + 1, close, span_start)
            {
                edits.push((span_start, span_end, repl));
            } else if name == "cfg_if"
                && let Some(repl) = expand_cfg_if_item(source, file, open + 1, close, cfg, false)
            {
                let edit_start = if item_had_cfg {
                    file.tokens.start[orig_lo] as usize
                } else {
                    span_start
                };
                edits.push((edit_start, span_end, repl));
            } else if name == "cfg_select"
                && let Some(repl) = expand_cfg_select_item(source, file, open + 1, close, cfg, false)
            {
                let edit_start = if item_had_cfg {
                    file.tokens.start[orig_lo] as usize
                } else {
                    span_start
                };
                edits.push((edit_start, span_end, repl));
            } else if name == "include"
                && let Some(repl) = expand_include(source, file, open + 1, close, path, menv)
            {
                edits.push((span_start, span_end, repl));
            } else if name == "bitflags"
                && let Some(repl) = expand_bitflags(source, file, open + 1, close, cfg)
            {
                edits.push((span_start, span_end, repl));
            } else if name == "paste"
                && let Some(repl) = expand_paste(source, file, open + 1, close, menv)
            {
                edits.push((span_start, span_end, repl));
            } else if name == "sol"
                && let Some(repl) = expand_sol_macro(source, file, open + 1, close)
            {
                edits.push((span_start, span_end, repl));
            }
            continue;
        }
        if kind == N::TyMac {
            if name == "cfg_select"
                && let Some(repl) = expand_cfg_select_item(source, file, open + 1, close, cfg, false)
            {
                edits.push((span_start, span_end, repl));
            } else if name == "cfg_if"
                && let Some(repl) = expand_cfg_if_item(source, file, open + 1, close, cfg, false)
            {
                edits.push((span_start, span_end, repl));
            } else if name == "paste"
                && let Some(repl) = expand_paste(source, file, open + 1, close, menv)
            {
                edits.push((span_start, span_end, repl));
            }
            continue;
        }
        if name == "cfg_if"
            && let Some(repl) = expand_cfg_if_item(source, file, open + 1, close, cfg, kind == N::ExprMac)
        {
            edits.push((span_start, span_end, repl));
            continue;
        }
        if name == "cfg_select"
            && let Some(repl) = expand_cfg_select_item(source, file, open + 1, close, cfg, kind == N::ExprMac)
        {
            edits.push((span_start, span_end, repl));
            continue;
        }
        let prefix = macro_path_prefix(source, file, lo, bang);
        let replacement = expand_one(
            name.as_str(),
            prefix.as_str(),
            source,
            file,
            open + 1,
            close,
            inner_start,
            inner_end,
            span_start,
            is_stmt,
            path,
            overflow_checks,
            cfg,
            menv,
        );
        if let Some(mut repl) = replacement {
            if is_stmt && !repl.ends_with(';') && !repl.ends_with('}') {
                repl.push(';');
            }
            edits.push((span_start, span_end, repl));
        }
    }
    edits
}

fn macro_name(source: &str, file: &File, lo: usize, bang: usize) -> String {
    let mut last = String::new();
    for tok in lo..bang {
        if file.tokens.kind[tok].is_ident_like() {
            let s = file.tokens.start[tok] as usize;
            let e = file.tokens.end[tok] as usize;
            last = source[s..e].to_string();
        }
    }
    last
}

fn macro_path_prefix(source: &str, file: &File, lo: usize, bang: usize) -> String {
    let mut last_ident = None;
    for (tok, kind) in file.tokens.kind.iter().enumerate().take(bang).skip(lo) {
        if kind.is_ident_like() {
            last_ident = Some(tok);
        }
    }
    let Some(last) = last_ident else {
        return String::new();
    };
    if last <= lo {
        return String::new();
    }
    let start = file.tokens.start[lo] as usize;
    let end = file.tokens.start[last] as usize;
    if start >= end || end > source.len() {
        return String::new();
    }
    source[start..end].chars().filter(|c| !c.is_whitespace()).collect()
}

fn matching_close(kinds: &[T], open: usize, limit: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, &k) in kinds.iter().enumerate().take(limit).skip(open) {
        if k.is_open() {
            depth += 1;
        } else if k.is_close() {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn split_top_level(kinds: &[T], start: usize, end: usize, sep: T) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut cur = start;
    let mut at = start;
    let mut depth = 0usize;
    let mut generics = 0usize;
    while at < end {
        let k = kinds[at];
        if k.is_open() {
            depth += 1;
        } else if k.is_close() {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && k == T::Lt && (generics > 0 || at >= start + 2 && kinds[at - 2..at] == [T::Colon, T::Colon]) {
            generics += 1;
        } else if depth == 0 && k == T::Gt && at > start && kinds[at - 1] != T::Minus {
            generics = generics.saturating_sub(1);
        } else if depth == 0 && generics == 0 && k == sep {
            out.push((cur, at));
            cur = at + 1;
        }
        at += 1;
    }
    if cur < end {
        out.push((cur, end));
    }
    out
}

fn slice_text<'a>(source: &'a str, file: &File, start: usize, end: usize) -> &'a str {
    if start >= end {
        return "";
    }
    let s = file.tokens.start[start] as usize;
    let e = file.tokens.end[end - 1] as usize;
    source[s..e].trim()
}

fn thread_local_decl_start(kinds: &[T], mut i: usize, hi: usize) -> Option<usize> {
    while i < hi {
        match kinds[i] {
            T::DocOuterLine | T::DocOuterBlock => i += 1,
            T::Pound if i + 1 < hi && kinds[i + 1] == T::OpenBracket => {
                i = matching_close(kinds, i + 1, hi)? + 1;
            }
            _ => break,
        }
    }
    Some(i)
}

fn expand_thread_local(source: &str, file: &File, lo: usize, hi: usize) -> Option<String> {
    let mut out = String::new();
    let mut i = lo;
    let kinds = &file.tokens.kind;
    let starts = &file.tokens.start;
    let ends = &file.tokens.end;
    let mut count = 0usize;
    while i < hi {
        i = thread_local_decl_start(kinds, i, hi)?;
        if i >= hi {
            break;
        }
        if kinds[i] == T::KwPub {
            i += 1;
            if i < hi && kinds[i] == T::OpenParen {
                let c = matching_close(kinds, i, hi)?;
                i = c + 1;
            }
        }
        if i >= hi || kinds[i] != T::KwStatic {
            return None;
        }
        i += 1;
        if i >= hi || !kinds[i].is_ident_like() {
            return None;
        }
        let name = &source[starts[i] as usize..ends[i] as usize];
        i += 1;
        if i >= hi || kinds[i] != T::Colon {
            return None;
        }
        i += 1;
        let ty_lo = i;
        let mut depth = 0i32;
        while i < hi && !(depth == 0 && kinds[i] == T::Eq) {
            if kinds[i].is_open() {
                depth += 1;
            } else if kinds[i].is_close() {
                depth -= 1;
            }
            i += 1;
        }
        if i >= hi || kinds[i] != T::Eq || i <= ty_lo {
            return None;
        }
        let ty_str = &source[starts[ty_lo] as usize..ends[i - 1] as usize];
        i += 1;
        if i < hi && kinds[i] == T::KwConst && i + 1 < hi && kinds[i + 1] == T::OpenBrace {
            i += 1;
        }
        let init_lo = i;
        let mut depth = 0i32;
        while i < hi && !(depth == 0 && kinds[i] == T::Semi) {
            if kinds[i].is_open() {
                depth += 1;
            } else if kinds[i].is_close() {
                depth -= 1;
            }
            i += 1;
        }
        if i <= init_lo {
            return None;
        }
        let init_str = &source[starts[init_lo] as usize..ends[i - 1] as usize];
        if i < hi && kinds[i] == T::Semi {
            i += 1;
        }
        out.push_str(&format!("let {name} = __nr_tls(|| -> {ty_str} {{ {init_str} }});"));
        count += 1;
    }
    if count > 0 { Some(out) } else { None }
}

fn expand_thread_local_item(source: &str, file: &File, lo: usize, hi: usize, span_start: usize) -> Option<String> {
    let mut out = String::new();
    let mut i = lo;
    let kinds = &file.tokens.kind;
    let starts = &file.tokens.start;
    let ends = &file.tokens.end;
    let mut count = 0usize;
    while i < hi {
        i = thread_local_decl_start(kinds, i, hi)?;
        if i >= hi {
            break;
        }
        let vis_lo = i;
        if kinds[i] == T::KwPub {
            i += 1;
            if i < hi && kinds[i] == T::OpenParen {
                let c = matching_close(kinds, i, hi)?;
                i = c + 1;
            }
        }
        let vis_str = if i > vis_lo {
            &source[starts[vis_lo] as usize..ends[i - 1] as usize]
        } else {
            ""
        };
        if i >= hi || kinds[i] != T::KwStatic {
            return None;
        }
        i += 1;
        if i >= hi || !kinds[i].is_ident_like() {
            return None;
        }
        let name = &source[starts[i] as usize..ends[i] as usize];
        i += 1;
        if i >= hi || kinds[i] != T::Colon {
            return None;
        }
        i += 1;
        let ty_lo = i;
        let mut depth = 0i32;
        while i < hi && !(depth == 0 && kinds[i] == T::Eq) {
            if kinds[i].is_open() {
                depth += 1;
            } else if kinds[i].is_close() {
                depth -= 1;
            }
            i += 1;
        }
        if i >= hi || kinds[i] != T::Eq || i <= ty_lo {
            return None;
        }
        let ty_str = &source[starts[ty_lo] as usize..ends[i - 1] as usize];
        i += 1;
        if i < hi && kinds[i] == T::KwConst && i + 1 < hi && kinds[i + 1] == T::OpenBrace {
            i += 1;
        }
        let init_lo = i;
        let mut depth = 0i32;
        while i < hi && !(depth == 0 && kinds[i] == T::Semi) {
            if kinds[i].is_open() {
                depth += 1;
            } else if kinds[i].is_close() {
                depth -= 1;
            }
            i += 1;
        }
        if i <= init_lo {
            return None;
        }
        let init_str = &source[starts[init_lo] as usize..ends[i - 1] as usize];
        if i < hi && kinds[i] == T::Semi {
            i += 1;
        }
        let init_fn = format!("__nr_tls_init_{span_start}_{count}_{name}");
        if vis_str.is_empty() {
            out.push_str(&format!(
                "fn {init_fn}() -> {ty_str} {{ {init_str} }} static {name}: std::thread::LocalKey<{ty_str}> = __nr_tls({init_fn});"
            ));
        } else {
            out.push_str(&format!(
                "fn {init_fn}() -> {ty_str} {{ {init_str} }} {vis_str} static {name}: std::thread::LocalKey<{ty_str}> = __nr_tls({init_fn});"
            ));
        }
        count += 1;
    }
    if count > 0 { Some(out) } else { None }
}

#[allow(clippy::too_many_arguments)]
fn expand_one(
    name: &str,
    prefix: &str,
    source: &str,
    file: &File,
    tok_start: usize,
    tok_end: usize,
    inner_start: usize,
    inner_end: usize,
    span_start: usize,
    is_stmt: bool,
    path: &str,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    menv: &MacroEnv<'_>,
) -> Option<String> {
    let kinds = &file.tokens.kind;
    let inner = source[inner_start..inner_end].trim();
    match name {
        "matches" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            if parts.len() < 2 || parts[1].0 >= parts[1].1 {
                return None;
            }
            let expr = slice_text(source, file, parts[0].0, parts[0].1);
            let pat_start = file.tokens.start[parts[1].0] as usize;
            let last_non_empty = parts[1..].iter().rev().find(|&&(a, b)| a < b)?;
            let pat_end = file.tokens.end[last_non_empty.1 - 1] as usize;
            let pat = source[pat_start..pat_end].trim().trim_end_matches(',');
            if expr.is_empty() || pat.is_empty() {
                return None;
            }
            Some(format!("(match ({expr}) {{ {pat} => true, _ => false }})"))
        }
        "addr_of" if !inner.is_empty() => Some(format!("(&raw const ({inner}))")),
        "addr_of_mut" if !inner.is_empty() => Some(format!("(&raw mut ({inner}))")),
        "pin" if !inner.is_empty() => Some(format!("(unsafe {{ ::core::pin::Pin::new_unchecked(&mut {{ {inner} }}) }})")),
        "ready" if !inner.is_empty() => Some(format!(
            "(match ({inner}) {{ ::core::task::Poll::Ready(t) => t, ::core::task::Poll::Pending => return ::core::task::Poll::Pending }})"
        )),
        "thread_local" if is_stmt => expand_thread_local(source, file, tok_start, tok_end),
        "bitflags" if is_stmt => expand_bitflags(source, file, tok_start, tok_end, cfg),
        "paste" => expand_paste(source, file, tok_start, tok_end, menv),
        "sol" if is_stmt => expand_sol_macro(source, file, tok_start, tok_end),
        "hex" => expand_alloy_hex(source, file, tok_start, tok_end),
        "address" => expand_alloy_fixed_lit(prefix, "Address", Some(20), source, file, tok_start, tok_end),
        "b64" => expand_alloy_fixed_lit(prefix, "B64", Some(8), source, file, tok_start, tok_end),
        "b128" => expand_alloy_fixed_lit(prefix, "B128", Some(16), source, file, tok_start, tok_end),
        "b160" => expand_alloy_fixed_lit(prefix, "B160", Some(20), source, file, tok_start, tok_end),
        "b256" => expand_alloy_fixed_lit(prefix, "B256", Some(32), source, file, tok_start, tok_end),
        "b512" => expand_alloy_fixed_lit(prefix, "B512", Some(64), source, file, tok_start, tok_end),
        "bloom" => expand_alloy_fixed_lit(prefix, "Bloom", Some(256), source, file, tok_start, tok_end),
        "fixed_bytes" => expand_alloy_fixed_lit(prefix, "FixedBytes", None, source, file, tok_start, tok_end),
        "bytes" => expand_alloy_bytes(prefix, source, file, tok_start, tok_end),
        "uint" => expand_ruint_uint(prefix, false, source, file, tok_start, tok_end),
        "uint_with_path" => expand_ruint_uint(prefix, true, source, file, tok_start, tok_end),
        "include" => expand_include(source, file, tok_start, tok_end, path, menv),
        "json" => expand_json_macro(source, file, tok_start, tok_end),
        "vec" => {
            let standalone = is_standalone_mode(source, cfg);
            if tok_start == tok_end {
                return Some(if standalone {
                    "crate::__sa_rt::Vec::new()".to_string()
                } else {
                    "Vec::new()".to_string()
                });
            }
            let semi = split_top_level(kinds, tok_start, tok_end, T::Semi);
            if semi.len() == 2 {
                let elem = slice_text(source, file, semi[0].0, semi[0].1);
                let count = slice_text(source, file, semi[1].0, semi[1].1);
                if elem.is_empty() || count.is_empty() {
                    return None;
                }
                if standalone {
                    return Some(format!(
                        "{{ let __nr_n: usize = ({count}); let mut __nr_v = crate::__sa_rt::Vec::with_capacity(__nr_n); let mut __nr_i: usize = 0; while __nr_i < __nr_n {{ __nr_v.push(({elem})); __nr_i += 1; }} __nr_v }}"
                    ));
                }
                return Some(format!("__nr_vec_elem(({elem}), ({count}))"));
            }
            let elems = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let items: Vec<&str> = elems
                .iter()
                .map(|&(a, b)| slice_text(source, file, a, b))
                .filter(|s| !s.is_empty())
                .collect();
            if items.is_empty() {
                return Some(if standalone {
                    "crate::__sa_rt::Vec::new()".to_string()
                } else {
                    "Vec::new()".to_string()
                });
            }
            let mut out = if standalone {
                format!("{{ let mut __nr_v = crate::__sa_rt::Vec::with_capacity({}usize);", items.len())
            } else {
                "{ let mut __nr_v = Vec::new();".to_string()
            };
            for item in items {
                out.push_str(&format!(" __nr_v.push({item});"));
            }
            out.push_str(" __nr_v }");
            Some(out)
        }
        "assert" | "debug_assert" => {
            if name == "debug_assert" && !overflow_checks {
                return Some("{}".to_string());
            }
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            if parts.is_empty() {
                return None;
            }
            let cond = slice_text(source, file, parts[0].0, parts[0].1);
            if cond.is_empty() {
                return None;
            }
            let standalone = is_standalone_mode(source, cfg);
            if parts.len() == 1 || parts[1..].iter().all(|&(a, b)| slice_text(source, file, a, b).is_empty()) {
                let raw_msg = format!("assertion failed: {cond}");
                if standalone {
                    let abort = standalone_panic_expr(&raw_msg);
                    return Some(format!("{{ if !({cond}) {{ {abort} }} }}"));
                }
                let msg = string_literal(&raw_msg);
                return Some(format!("{{ if !({cond}) {{ __nr_panic({msg}) }} }}"));
            }
            if standalone {
                let abort = expand_standalone_panic_fmt(source, file, &parts[1..])
                    .unwrap_or_else(|| standalone_panic_expr(&format!("assertion failed: {cond}")));
                return Some(format!("{{ if !({cond}) {{ {abort} }} }}"));
            }
            let panic_call = expand_fmt_call("__nr_panic_fmt", source, file, &parts[1..], false)?;
            Some(format!("{{ if !({cond}) {{ {panic_call} }} }}"))
        }
        "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne" => {
            if name.starts_with("debug_") && !overflow_checks {
                return Some("{}".to_string());
            }
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            if parts.len() < 2 {
                return None;
            }
            let lhs = slice_text(source, file, parts[0].0, parts[0].1);
            let rhs = slice_text(source, file, parts[1].0, parts[1].1);
            if lhs.is_empty() || rhs.is_empty() {
                return None;
            }
            let is_eq = name.ends_with("_eq");
            let op = if is_eq { "==" } else { "!=" };
            let standalone = is_standalone_mode(source, cfg);
            if standalone {
                let fail = if parts.len() == 2 || parts[2..].iter().all(|&(a, b)| slice_text(source, file, a, b).is_empty()) {
                    standalone_panic_expr(&format!("assertion failed: {lhs} {op} {rhs}"))
                } else {
                    expand_standalone_panic_fmt(source, file, &parts[2..])
                        .unwrap_or_else(|| standalone_panic_expr(&format!("assertion failed: {lhs} {op} {rhs}")))
                };
                let both_int_lits = is_plain_int_lit(kinds, parts[0]) && is_plain_int_lit(kinds, parts[1]);
                let lhs_str_lit = is_str_lit(kinds, parts[0]);
                let rhs_str_lit = is_str_lit(kinds, parts[1]);
                let eq_call = if both_int_lits {
                    "(*__nr_l == *__nr_r)".to_string()
                } else if rhs_str_lit && !lhs_str_lit {
                    "crate::__sa_rt::SaStrEq::sa_str_eq(__nr_l, *__nr_r)".to_string()
                } else if lhs_str_lit && !rhs_str_lit {
                    "crate::__sa_rt::SaStrEq::sa_str_eq(__nr_r, *__nr_l)".to_string()
                } else {
                    "crate::__sa_rt::SaEq::sa_eq(__nr_l, __nr_r)".to_string()
                };
                let cond_expr = if is_eq { eq_call } else { format!("!{eq_call}") };
                return Some(format!(
                    "{{ match (&({lhs}), &({rhs})) {{ (__nr_l, __nr_r) => {{ if !{cond_expr} {{ {fail} }} }} }} }}"
                ));
            }
            let fail = if parts.len() == 2 || parts[2..].iter().all(|&(a, b)| slice_text(source, file, a, b).is_empty()) {
                let msg = string_literal(&format!("assertion failed: {lhs} {op} {rhs}"));
                format!("__nr_panic({msg})")
            } else {
                expand_fmt_call("__nr_panic_fmt", source, file, &parts[2..], false)?
            };
            Some(format!(
                "{{ match (&({lhs}), &({rhs})) {{ (__nr_l, __nr_r) => {{ if !(*__nr_l {op} *__nr_r) {{ {fail} }} }} }} }}"
            ))
        }
        "panic" | "unreachable" | "todo" | "unimplemented" => {
            let default_msg = match name {
                "unreachable" => "internal error: entered unreachable code",
                "todo" => "not yet implemented",
                "unimplemented" => "not implemented",
                _ => "explicit panic",
            };
            let standalone = is_standalone_mode(source, cfg);
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let non_empty: Vec<(usize, usize)> = parts
                .into_iter()
                .filter(|&(a, b)| !slice_text(source, file, a, b).is_empty())
                .collect();
            if non_empty.is_empty() {
                if standalone {
                    return Some(standalone_panic_expr(default_msg));
                }
                return Some(format!("__nr_panic({})", string_literal(default_msg)));
            }
            if non_empty.len() == 1 && non_empty[0].1 == non_empty[0].0 + 1 && matches!(kinds[non_empty[0].0], T::Str | T::RawStr) {
                let lit = slice_text(source, file, non_empty[0].0, non_empty[0].1);
                if let Some(un) = unescape(lit)
                    && !un.contains('{')
                    && !un.contains('}')
                {
                    let msg = if name == "unreachable" {
                        format!("internal error: entered unreachable code: {un}")
                    } else if name == "todo" || name == "unimplemented" {
                        format!("not yet implemented: {un}")
                    } else {
                        un
                    };
                    if standalone {
                        return Some(standalone_panic_expr(&msg));
                    }
                    return Some(format!("__nr_panic({})", string_literal(&msg)));
                }
            }
            if standalone {
                return Some(expand_standalone_panic_fmt(source, file, &non_empty).unwrap_or_else(|| standalone_panic_expr(default_msg)));
            }
            expand_fmt_call("__nr_panic_fmt", source, file, &non_empty, false)
        }
        "format" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let non_empty: Vec<(usize, usize)> = parts
                .into_iter()
                .filter(|&(a, b)| !slice_text(source, file, a, b).is_empty())
                .collect();
            if is_standalone_mode(source, cfg) {
                return expand_standalone_format(source, file, &non_empty, false);
            }
            expand_fmt_call("__nr_format", source, file, &non_empty, false)
        }
        "format_args" | "format_args_nl" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let non_empty: Vec<(usize, usize)> = parts
                .into_iter()
                .filter(|&(a, b)| !slice_text(source, file, a, b).is_empty())
                .collect();
            expand_fmt_call("__nr_format_args", source, file, &non_empty, name == "format_args_nl")
        }
        "offset_of" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let non_empty: Vec<(usize, usize)> = parts
                .into_iter()
                .filter(|&(a, b)| !slice_text(source, file, a, b).is_empty())
                .collect();
            if non_empty.len() != 2 {
                return None;
            }
            let ty_str = slice_text(source, file, non_empty[0].0, non_empty[0].1);
            let field_str = slice_text(source, file, non_empty[1].0, non_empty[1].1);
            if ty_str.is_empty() || field_str.is_empty() {
                return None;
            }
            Some(format!(
                "unsafe {{ (&(*(0usize as *const {ty_str})).{field_str}) as *const _ as usize }}"
            ))
        }
        "module_path" => Some(string_literal("")),
        "dbg" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let non_empty: Vec<(usize, usize)> = parts
                .into_iter()
                .filter(|&(a, b)| !slice_text(source, file, a, b).is_empty())
                .collect();
            let line = source[..span_start].bytes().filter(|&b| b == b'\n').count() + 1;
            let col = match source[..span_start].rfind('\n') {
                Some(pos) => source[pos + 1..span_start].chars().count() + 1,
                None => source[..span_start].chars().count() + 1,
            };
            let standalone = is_standalone_mode(source, cfg);
            if non_empty.is_empty() {
                let msg = string_literal(&format!("[{path}:{line}:{col}]\n"));
                if standalone {
                    return Some(format!("crate::__sa_rt::sa_write_err({msg})"));
                }
                return Some(format!("__nr_eprint({msg})"));
            }
            if non_empty.len() == 1 {
                let expr = slice_text(source, file, non_empty[0].0, non_empty[0].1);
                if standalone {
                    let prefix = string_literal(&format!("[{path}:{line}:{col}] {expr} = "));
                    return Some(format!(
                        "{{ let __nr_dbg = ({expr}); let mut __nr_ds = crate::__sa_rt::String::from({prefix}); crate::__sa_rt::SaDebug::sa_fmt_debug(&__nr_dbg, &mut __nr_ds); __nr_ds.push('\\n'); crate::__sa_rt::sa_write_err(__nr_ds.as_str()); __nr_ds.free(); __nr_dbg }}"
                    ));
                }
                let tpl = string_literal(&format!("[{path}:{line}:{col}] {expr} = {{:#?}}\n"));
                return Some(format!("{{ let __nr_dbg = ({expr}); __nr_eprint({tpl}, &__nr_dbg); __nr_dbg }}"));
            }
            let mut block = String::from("{ (");
            for (idx, &(a, b)) in non_empty.iter().enumerate() {
                let expr = slice_text(source, file, a, b);
                let tpl = string_literal(&format!("[{path}:{line}:{col}] {expr} = {{:#?}}\n"));
                if idx > 0 {
                    block.push_str(", ");
                }
                block.push_str(&format!("{{ let __nr_dbg = ({expr}); __nr_eprint({tpl}, &__nr_dbg); __nr_dbg }}"));
            }
            block.push_str(") }");
            Some(block)
        }
        "print" | "println" | "eprint" | "eprintln" => {
            let newline = name.ends_with("ln");
            let is_err = name.starts_with('e');
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let non_empty: Vec<(usize, usize)> = parts
                .into_iter()
                .filter(|&(a, b)| !slice_text(source, file, a, b).is_empty())
                .collect();
            if is_standalone_mode(source, cfg) {
                let writer_fn = if is_err {
                    "crate::__sa_rt::sa_write_err"
                } else {
                    "crate::__sa_rt::sa_write_out"
                };
                if non_empty.is_empty() {
                    return Some(if newline {
                        format!("{writer_fn}(\"\\n\")")
                    } else {
                        "{}".to_string()
                    });
                }
                return expand_standalone_print(writer_fn, source, file, &non_empty, newline);
            }
            let helper = if is_err { "__nr_eprint" } else { "__nr_print" };
            if non_empty.is_empty() {
                let tpl = if newline { "\"\\n\"" } else { "\"\"" };
                return Some(format!("{helper}({tpl})"));
            }
            expand_fmt_call(helper, source, file, &non_empty, newline)
        }
        "write" | "writeln" => {
            let newline = name == "writeln";
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let non_empty: Vec<(usize, usize)> = parts
                .into_iter()
                .filter(|&(a, b)| !slice_text(source, file, a, b).is_empty())
                .collect();
            if non_empty.is_empty() {
                return None;
            }
            let writer = slice_text(source, file, non_empty[0].0, non_empty[0].1);
            if is_standalone_mode(source, cfg) {
                if non_empty.len() == 1 {
                    if newline {
                        return Some(format!("({writer}).write_str(\"\\n\")"));
                    }
                    return None;
                }
                let formatted = expand_standalone_format(source, file, &non_empty[1..], newline)?;
                return Some(format!(
                    "{{ let __nr_ws = {formatted}; let __nr_result = ({writer}).write_str(__nr_ws.as_str()); __nr_ws.free(); __nr_result }}"
                ));
            }
            if non_empty.len() == 1 {
                if newline {
                    return Some(format!("__nr_write(({writer}), \"\\n\")"));
                }
                return None;
            }
            let FmtArgs {
                bindings,
                template: tpl,
                args: fmt_args,
            } = expand_fmt_args(source, file, &non_empty[1..], newline)?;
            let call = if fmt_args.is_empty() {
                format!("__nr_write(({writer}), {})", string_literal(&tpl))
            } else {
                format!("__nr_write(({writer}), {}, {})", string_literal(&tpl), fmt_args.join(", "))
            };
            if bindings.is_empty() {
                Some(call)
            } else {
                let mut block = String::from("{ ");
                for (var, val) in bindings {
                    block.push_str(&format!("let {var} = {val}; "));
                }
                block.push_str(&call);
                block.push_str(" }");
                Some(block)
            }
        }
        "asm" | "naked_asm" => expand_asm(source, file, tok_start, tok_end, name == "naked_asm"),
        "stringify" => Some(string_literal(inner)),
        "line" => {
            let line = source[..span_start].bytes().filter(|&b| b == b'\n').count() + 1;
            Some(format!("{line}u32"))
        }
        "column" => {
            let col = match source[..span_start].rfind('\n') {
                Some(pos) => source[pos + 1..span_start].chars().count() + 1,
                None => source[..span_start].chars().count() + 1,
            };
            Some(format!("{col}u32"))
        }
        "file" => Some(string_literal(path)),
        "cfg" => {
            let cfg = cfg?;
            let val = eval_cfg_tokens(source, file, tok_start, tok_end, cfg)?;
            Some(if val { "true".to_string() } else { "false".to_string() })
        }
        "is_x86_feature_detected" => {
            let feat = inner.trim();
            let feat = feat.strip_prefix('"').and_then(|s| s.strip_suffix('"'))?;
            let has = cfg.is_some_and(|c| c.iter().any(|(k, v)| k == "target_feature" && v.as_deref() == Some(feat)));
            Some(if has { "true".to_string() } else { "false".to_string() })
        }
        "concat" => {
            let joined = eval_concat_tokens_env(source, file, tok_start, tok_end, path, menv)?;
            Some(string_literal(&joined))
        }
        "env" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let first = parts.first().copied()?;
            let key = eval_str_expr(source, file, first.0, first.1, path, menv)?;
            let val = resolve_env_value(&key, menv)?;
            Some(string_literal(&val))
        }
        "option_env" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let first = parts.first().copied()?;
            let key = eval_str_expr(source, file, first.0, first.1, path, menv)?;
            match menv.env.and_then(|e| e.get(&key)).cloned().or_else(|| std::env::var(&key).ok()) {
                Some(val) => Some(format!("::core::option::Option::Some({})", string_literal(&val))),
                None => Some("::core::option::Option::None::<&'static str>".to_string()),
            }
        }
        "include_str" | "include_bytes" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let first = parts.first().copied()?;
            let rel = eval_str_expr(source, file, first.0, first.1, path, menv)?;
            let bytes = read_macro_file(path, &rel, menv)?;
            if name == "include_str" {
                let text = String::from_utf8(bytes).ok()?;
                Some(string_literal(&text))
            } else {
                Some(byte_string_literal(&bytes))
            }
        }
        "try" if !inner.is_empty() => Some(format!("(({inner})?)")),
        _ => None,
    }
}

fn env_indicates_standalone() -> bool {
    static CACHED: OnceLock<bool> = OnceLock::new();
    *CACHED.get_or_init(|| {
        if std::env::var("NANORUST_STANDALONE")
            .ok()
            .is_some_and(|v| matches!(v.as_str(), "1" | "true" | "TRUE" | "yes"))
        {
            return true;
        }
        for arg in std::env::args_os() {
            if arg == OsStr::new("--standalone") || arg == OsStr::new("--no-sysroot") {
                return true;
            }
        }
        if std::env::var_os("PATH").as_deref() == Some(OsStr::new("/nonexistent")) {
            let has_export = std::env::var_os("NANORUST_HOME")
                .map(|h| Path::new(&h).join("sysroot-export").is_dir())
                .unwrap_or(false)
                || std::env::var_os("HOME")
                    .map(|h| {
                        let p = Path::new(&h);
                        p.join(".nanorust/sysroot-export").is_dir() || p.join(".cache/nanorust/sysroot-export").is_dir()
                    })
                    .unwrap_or(false);
            if !has_export {
                return true;
            }
        }
        false
    })
}

pub(crate) fn is_standalone_mode(_source: &str, cfg: Option<&[(String, Option<String>)]>) -> bool {
    cfg.is_some_and(|c| c.iter().any(|(k, _)| k == "nanorust_standalone")) || env_indicates_standalone()
}

fn is_plain_int_lit(kinds: &[T], span: (usize, usize)) -> bool {
    let (a, b) = span;
    (b == a + 1 && kinds[a] == T::Int) || (b == a + 2 && kinds[a] == T::Minus && kinds[a + 1] == T::Int)
}

fn is_str_lit(kinds: &[T], span: (usize, usize)) -> bool {
    let (a, b) = span;
    b == a + 1 && matches!(kinds[a], T::Str | T::RawStr)
}

fn standalone_panic_expr(msg: &str) -> String {
    let lit = string_literal(msg);
    format!("crate::__sa_rt::sa_panic_str({lit})")
}

type StandaloneFmtStep = (Option<String>, Option<String>);
type StandaloneFmtSteps = (Vec<(String, String)>, Vec<StandaloneFmtStep>);

fn parse_standalone_fmt_pieces(source: &str, file: &File, parts: &[(usize, usize)], newline: bool) -> Option<StandaloneFmtSteps> {
    let &(t0, t1) = parts.first()?;
    let mut template = if t1 == t0 + 1 && matches!(file.tokens.kind[t0], T::Str | T::RawStr) {
        unescape(slice_text(source, file, t0, t1))?
    } else if t1 > t0 + 3
        && file.tokens.kind[t0].is_ident_like()
        && slice_text(source, file, t0, t0 + 1) == "concat"
        && file.tokens.kind[t0 + 1] == T::Bang
        && file.tokens.kind[t0 + 2].is_open()
        && let Some(close) = matching_close(&file.tokens.kind, t0 + 2, t1)
        && close + 1 == t1
    {
        eval_concat_tokens(source, file, t0 + 3, close)?
    } else {
        return None;
    };
    if newline {
        template.push('\n');
    }
    let pieces = parse_template(&template)?;
    let mut positional: Vec<String> = Vec::new();
    let mut named: Vec<(String, String)> = Vec::new();
    for &(a, b) in &parts[1..] {
        if a >= b {
            continue;
        }
        if b > a + 1
            && file.tokens.kind[a].is_ident_like()
            && file.tokens.kind[a + 1] == T::Eq
            && !(b > a + 2 && file.tokens.kind[a + 2] == T::Eq)
        {
            let key = slice_text(source, file, a, a + 1).to_string();
            let val = slice_text(source, file, a + 2, b).to_string();
            named.push((key, val));
        } else {
            if !named.is_empty() {
                return None;
            }
            positional.push(slice_text(source, file, a, b).to_string());
        }
    }
    let total = positional.len() + named.len();
    let mut use_count = vec![0usize; total];
    let mut next_pos = 0usize;
    for piece in &pieces {
        if let Piece::Argument(arg_ref, _) = piece {
            match arg_ref {
                ArgRef::Next => {
                    if next_pos >= positional.len() {
                        return None;
                    }
                    use_count[next_pos] += 1;
                    next_pos += 1;
                }
                ArgRef::Index(idx) => {
                    if *idx >= positional.len() {
                        return None;
                    }
                    use_count[*idx] += 1;
                }
                ArgRef::Name(name) => {
                    if let Some(pos) = named.iter().position(|(k, _)| k == name) {
                        use_count[positional.len() + pos] += 1;
                    }
                }
            }
        }
    }
    let mut bindings: Vec<(String, String)> = Vec::new();
    let mut bound_names: Vec<Option<String>> = vec![None; total];
    for (idx, &count) in use_count.iter().enumerate() {
        let expr_str = if idx < positional.len() {
            &positional[idx]
        } else {
            &named[idx - positional.len()].1
        };
        if count > 1 && !is_simple_ident(expr_str) {
            let var = format!("__nr_fa{}", bindings.len());
            bindings.push((var.clone(), format!("&({expr_str})")));
            bound_names[idx] = Some(var);
        }
    }
    let mut steps: Vec<StandaloneFmtStep> = Vec::with_capacity(pieces.len());
    next_pos = 0;
    for piece in pieces {
        match piece {
            Piece::Literal(lit) => {
                if !lit.is_empty() {
                    steps.push((Some(lit), None));
                }
            }
            Piece::Argument(arg_ref, spec) => {
                let expr = match arg_ref {
                    ArgRef::Next => {
                        let idx = next_pos;
                        next_pos += 1;
                        bound_names[idx].clone().unwrap_or_else(|| format!("&({})", positional[idx]))
                    }
                    ArgRef::Index(idx) => bound_names[idx].clone().unwrap_or_else(|| format!("&({})", positional[idx])),
                    ArgRef::Name(name) => {
                        if let Some(pos) = named.iter().position(|(k, _)| k == &name) {
                            let uidx = positional.len() + pos;
                            bound_names[uidx].clone().unwrap_or_else(|| format!("&({})", named[pos].1))
                        } else {
                            format!("&({name})")
                        }
                    }
                };
                let stmt = if matches!(spec.ty.as_str(), "x" | "X") && (spec.alternate || spec.zero || matches!(spec.width, Count::Is(_))) {
                    let upper = spec.ty == "X";
                    let alt = spec.alternate;
                    let zero = spec.zero;
                    let width: usize = match &spec.width {
                        Count::Is(s) => s.parse().unwrap_or(0),
                        _ => 0,
                    };
                    format!("crate::__sa_rt::SaHex::sa_fmt_hex_with({expr}, {upper}, {alt}, {zero}, {width}usize, &mut __nr_fs); ")
                } else {
                    let call = match spec.ty.as_str() {
                        "?" | "x?" | "X?" => "SaDebug::sa_fmt_debug",
                        "x" => "SaHex::sa_fmt_hex",
                        "X" => "SaHex::sa_fmt_upper_hex",
                        _ => "SaFmt::sa_fmt_display",
                    };
                    format!("crate::__sa_rt::{call}({expr}, &mut __nr_fs); ")
                };
                steps.push((None, Some(stmt)));
            }
        }
    }
    Some((bindings, steps))
}

fn expand_standalone_format(source: &str, file: &File, parts: &[(usize, usize)], newline: bool) -> Option<String> {
    let (bindings, steps) = parse_standalone_fmt_pieces(source, file, parts, newline)?;
    let has_args = steps.iter().any(|(_, a)| a.is_some());
    if !has_args {
        let mut lit = String::new();
        for (l, _) in &steps {
            if let Some(s) = l {
                lit.push_str(s);
            }
        }
        return Some(format!("crate::__sa_rt::String::from({})", string_literal(&lit)));
    }
    let mut block = String::from("{ ");
    for (var, val) in bindings {
        block.push_str(&format!("let {var} = {val}; "));
    }
    block.push_str("let mut __nr_fs = crate::__sa_rt::String::new(); ");
    for (lit, arg) in steps {
        if let Some(s) = lit {
            block.push_str(&format!("__nr_fs.push_str({}); ", string_literal(&s)));
        }
        if let Some(stmt) = arg {
            block.push_str(&stmt);
        }
    }
    block.push_str("__nr_fs }");
    Some(block)
}

fn expand_standalone_print(writer_fn: &str, source: &str, file: &File, parts: &[(usize, usize)], newline: bool) -> Option<String> {
    let (bindings, steps) = parse_standalone_fmt_pieces(source, file, parts, newline)?;
    let has_args = steps.iter().any(|(_, a)| a.is_some());
    if !has_args {
        let mut lit = String::new();
        for (l, _) in &steps {
            if let Some(s) = l {
                lit.push_str(s);
            }
        }
        return Some(format!("{writer_fn}({})", string_literal(&lit)));
    }
    let mut block = String::from("{ ");
    for (var, val) in bindings {
        block.push_str(&format!("let {var} = {val}; "));
    }
    block.push_str("let mut __nr_fs = crate::__sa_rt::String::new(); ");
    for (lit, arg) in steps {
        if let Some(s) = lit {
            block.push_str(&format!("__nr_fs.push_str({}); ", string_literal(&s)));
        }
        if let Some(stmt) = arg {
            block.push_str(&stmt);
        }
    }
    block.push_str(&format!("{writer_fn}(__nr_fs.as_str()); __nr_fs.free(); }}"));
    Some(block)
}

fn expand_standalone_panic_fmt(source: &str, file: &File, parts: &[(usize, usize)]) -> Option<String> {
    let (bindings, steps) = parse_standalone_fmt_pieces(source, file, parts, false)?;
    let has_args = steps.iter().any(|(_, a)| a.is_some());
    if !has_args {
        let mut lit = String::new();
        for (l, _) in &steps {
            if let Some(s) = l {
                lit.push_str(s);
            }
        }
        return Some(standalone_panic_expr(&lit));
    }
    let mut block = String::from("{ ");
    for (var, val) in bindings {
        block.push_str(&format!("let {var} = {val}; "));
    }
    block.push_str("let mut __nr_fs = crate::__sa_rt::String::new(); ");
    for (lit, arg) in steps {
        if let Some(s) = lit {
            block.push_str(&format!("__nr_fs.push_str({}); ", string_literal(&s)));
        }
        if let Some(stmt) = arg {
            block.push_str(&stmt);
        }
    }
    block.push_str("crate::__sa_rt::sa_panic_str(__nr_fs.as_str()) }");
    Some(block)
}

fn is_standalone_crate_root(path: &str, source: &str) -> bool {
    let p = Path::new(path);
    let fname = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if matches!(fname, "lib.rs" | "main.rs") || fname.starts_with("test_") {
        return true;
    }
    if let Some(parent) = p.parent() {
        let pname = parent.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if matches!(pname, "tests" | "bin" | "examples" | "benches") {
            return true;
        }
        if !parent.join("lib.rs").is_file() && !parent.join("main.rs").is_file() {
            return true;
        }
    }
    source.contains("fn main(")
}

fn source_needs_standalone_prelude(source: &str) -> bool {
    source.contains("crate::__sa_rt")
        || source.contains("Vec")
        || source.contains("Box")
        || source.contains("String")
        || source.contains("Option")
        || source.contains("Default")
        || source.contains("::default")
        || source.contains(".parse")
        || source.contains(".contains(")
        || source.contains(".write_str(")
        || source.contains("Result")
        || source.contains("Some(")
        || source.contains("None")
        || source.contains("Ok(")
        || source.contains("Err(")
        || source.contains("std::")
        || source.contains("ExitCode")
        || source.contains(".wrapping_mul(")
        || source.contains(".wrapping_add(")
        || source.contains(".wrapping_sub(")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SaVarKind {
    Vec,
    VecRef,
    Box,
    BoxRef,
}

fn sa_node_children(file: &File, node: usize) -> Vec<usize> {
    let ast = &file.ast;
    let first = (node + 1).saturating_sub(ast.size[node] as usize);
    let mut kids = Vec::new();
    let mut cur = node;
    while cur > first {
        let child = cur - 1;
        kids.push(child);
        cur = (child + 1).saturating_sub(ast.size[child] as usize);
    }
    kids.reverse();
    kids
}

fn sa_node_span(file: &File, node: usize) -> Option<(usize, usize)> {
    let lo = file.ast.lo[node] as usize;
    let hi = file.ast.hi[node] as usize;
    if lo < hi && hi <= file.tokens.kind.len() {
        Some((file.tokens.start[lo] as usize, file.tokens.end[hi - 1] as usize))
    } else {
        None
    }
}

fn sa_classify_type_text(raw: &str) -> Option<SaVarKind> {
    let mut s = raw.trim();
    let mut is_ref = false;
    if let Some(rest) = s.strip_prefix('&') {
        is_ref = true;
        s = rest.trim_start();
        if s.starts_with('\'') {
            let after_lt = s.find(|c: char| !c.is_alphanumeric() && c != '_' && c != '\'').unwrap_or(s.len());
            s = s[after_lt..].trim_start();
        }
        if let Some(after_mut) = s.strip_prefix("mut")
            && after_mut.starts_with(|c: char| c.is_whitespace() || c == '(')
        {
            s = after_mut.trim_start();
        }
    }
    for prefix in [
        "crate::__sa_rt::",
        "self::__sa_rt::",
        "std::vec::",
        "alloc::vec::",
        "std::boxed::",
        "alloc::boxed::",
    ] {
        if let Some(rest) = s.strip_prefix(prefix) {
            s = rest;
        }
    }
    if s == "Vec" || s.starts_with("Vec<") {
        return Some(if is_ref { SaVarKind::VecRef } else { SaVarKind::Vec });
    }
    if s == "Box" || s.starts_with("Box<") {
        return Some(if is_ref { SaVarKind::BoxRef } else { SaVarKind::Box });
    }
    None
}

fn sa_classify_expr(
    source: &str,
    file: &File,
    node: usize,
    vars: &BTreeMap<String, SaVarKind>,
    fn_rets: &BTreeMap<String, SaVarKind>,
    fields: &BTreeMap<String, Option<SaVarKind>>,
) -> Option<SaVarKind> {
    let ast = &file.ast;
    let kind = ast.kind[node];
    match kind {
        N::ExprParen => {
            let kids = sa_node_children(file, node);
            kids.first().and_then(|&c| sa_classify_expr(source, file, c, vars, fn_rets, fields))
        }
        N::ExprPath => {
            let (s, e) = sa_node_span(file, node)?;
            let txt = source[s..e].trim();
            vars.get(txt).copied()
        }
        N::ExprField => {
            let (s, e) = sa_node_span(file, node)?;
            let txt = source[s..e].trim();
            let field = txt.rsplit('.').next()?.trim();
            fields.get(field).copied().flatten()
        }
        N::ExprCall => {
            let kids = sa_node_children(file, node);
            let callee = *kids.first()?;
            let (s, e) = sa_node_span(file, callee)?;
            let ctxt = source[s..e].trim();
            if ctxt.starts_with("Vec::new")
                || ctxt.starts_with("Vec::with_capacity")
                || ctxt.starts_with("crate::__sa_rt::Vec::new")
                || ctxt.starts_with("crate::__sa_rt::Vec::with_capacity")
            {
                return Some(SaVarKind::Vec);
            }
            if ctxt.starts_with("Box::new")
                || ctxt.starts_with("Box::from_raw")
                || ctxt.starts_with("crate::__sa_rt::Box::new")
                || ctxt.starts_with("crate::__sa_rt::Box::from_raw")
            {
                return Some(SaVarKind::Box);
            }
            let base = ctxt.split("::<").next().unwrap_or(ctxt);
            let fn_name = base.rsplit("::").next().unwrap_or(base).trim();
            fn_rets.get(fn_name).copied()
        }
        N::ExprBlock => {
            let (s, e) = sa_node_span(file, node)?;
            let txt = source[s..e].trim();
            if txt.contains("crate::__sa_rt::Vec::with_capacity(") && txt.ends_with("__nr_v }") {
                return Some(SaVarKind::Vec);
            }
            None
        }
        N::ExprMethod => {
            let (s, e) = sa_node_span(file, node)?;
            let txt = source[s..e].trim();
            if txt.ends_with(".clone()") {
                let kids = sa_node_children(file, node);
                return kids.first().and_then(|&c| sa_classify_expr(source, file, c, vars, fn_rets, fields));
            }
            None
        }
        N::ExprRef => {
            let kids = sa_node_children(file, node);
            match kids.first().and_then(|&c| sa_classify_expr(source, file, c, vars, fn_rets, fields)) {
                Some(SaVarKind::Vec) => Some(SaVarKind::VecRef),
                Some(SaVarKind::Box) => Some(SaVarKind::BoxRef),
                _ => None,
            }
        }
        N::ExprUnary => {
            let lo = ast.lo[node] as usize;
            if lo < file.tokens.kind.len() && file.tokens.kind[lo] == T::Star {
                let kids = sa_node_children(file, node);
                match kids.first().and_then(|&c| sa_classify_expr(source, file, c, vars, fn_rets, fields)) {
                    Some(SaVarKind::BoxRef) => Some(SaVarKind::Box),
                    Some(SaVarKind::VecRef) => Some(SaVarKind::Vec),
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn sa_is_mut_context(file: &File, parents: &[usize], mut node: usize) -> bool {
    let ast = &file.ast;
    for _ in 0..8 {
        let p = parents[node];
        if p == usize::MAX {
            return false;
        }
        match ast.kind[p] {
            N::ExprAssign | N::ExprAssignOp => {
                let kids = sa_node_children(file, p);
                return kids.first().copied() == Some(node);
            }
            N::ExprRef => {
                let lo = ast.lo[p] as usize;
                let hi = ast.hi[p] as usize;
                let end = (lo + 3).min(hi).min(file.tokens.kind.len());
                return (lo..end).any(|t| file.tokens.kind[t] == T::KwMut);
            }
            N::ExprParen | N::ExprField | N::ExprIndex => {
                let kids = sa_node_children(file, p);
                if kids.first().copied() == Some(node) {
                    node = p;
                    continue;
                }
                return false;
            }
            _ => return false,
        }
    }
    false
}

fn sa_extract_pat_ident(source: &str, file: &File, pat: usize) -> Option<String> {
    let lo = file.ast.lo[pat] as usize;
    let hi = file.ast.hi[pat] as usize;
    let mut last_ident = None;
    for t in lo..hi.min(file.tokens.kind.len()) {
        let k = file.tokens.kind[t];
        if k == T::Ident {
            let s = file.tokens.start[t] as usize;
            let e = file.tokens.end[t] as usize;
            last_ident = Some(source[s..e].to_string());
        }
    }
    last_ident
}

fn standalone_str_comparison(source: &str, file: &File, node: usize) -> Option<String> {
    let children = sa_node_children(file, node);
    let &[left, right] = children.as_slice() else { return None };
    let span = |expr: usize| (file.ast.lo[expr] as usize, file.ast.hi[expr] as usize);
    let (lhs, rhs) = (span(left), span(right));
    let kinds = &file.tokens.kind;
    let negate = match kinds.get(lhs.1..rhs.0)? {
        [T::Eq, T::Eq] => "",
        [T::Bang, T::Eq] => "!",
        _ => return None,
    };
    let (value, literal) = if is_str_lit(kinds, rhs) {
        (lhs, rhs)
    } else if is_str_lit(kinds, lhs) {
        (rhs, lhs)
    } else {
        return None;
    };
    let value = slice_text(source, file, value.0, value.1);
    let literal = slice_text(source, file, literal.0, literal.1);
    Some(format!("({negate}crate::__sa_rt::SaStrEq::sa_str_eq(&({value}), {literal}))"))
}

fn rewrite_standalone_exprs(source: &str, file: &File) -> Option<String> {
    let compare = source.contains('"') && (source.contains("==") || source.contains("!="));
    if (!source.contains('[') && !source.contains('*') && !compare) || source.contains("mod __sa_rt") {
        return None;
    }
    let ast = &file.ast;
    let n = ast.kind.len();
    if n == 0 {
        return None;
    }
    let mut parents = vec![usize::MAX; n];
    for node in 0..n {
        for child in sa_node_children(file, node) {
            parents[child] = node;
        }
    }
    let mut fn_rets: BTreeMap<String, SaVarKind> = BTreeMap::new();
    let mut fields: BTreeMap<String, Option<SaVarKind>> = BTreeMap::new();
    for node in 0..n {
        if ast.kind[node] == N::ItemFn {
            let lo = ast.lo[node] as usize;
            let hi = ast.hi[node] as usize;
            if let Some(kw) = (lo..hi.min(file.tokens.kind.len())).find(|&t| file.tokens.kind[t] == T::KwFn)
                && kw + 1 < hi
                && file.tokens.kind[kw + 1] == T::Ident
            {
                let fname = source[file.tokens.start[kw + 1] as usize..file.tokens.end[kw + 1] as usize].to_string();
                for child in sa_node_children(file, node) {
                    if ast.kind[child] == N::RetTy
                        && let Some((rs, re)) = sa_node_span(file, child)
                    {
                        let rtxt = source[rs..re].trim().strip_prefix("->").unwrap_or(&source[rs..re]).trim();
                        if let Some(k) = sa_classify_type_text(rtxt) {
                            fn_rets.insert(fname, k);
                        }
                        break;
                    }
                }
            }
        } else if ast.kind[node] == N::NamedField {
            let lo = ast.lo[node] as usize;
            let hi = ast.hi[node] as usize;
            if let Some(colon) = (lo..hi.min(file.tokens.kind.len())).find(|&t| file.tokens.kind[t] == T::Colon)
                && colon > lo
                && file.tokens.kind[colon - 1] == T::Ident
            {
                let name = source[file.tokens.start[colon - 1] as usize..file.tokens.end[colon - 1] as usize].to_string();
                let ty_s = file.tokens.end[colon] as usize;
                let ty_e = file.tokens.end[hi - 1] as usize;
                let kind = if ty_s < ty_e {
                    sa_classify_type_text(&source[ty_s..ty_e])
                } else {
                    None
                };
                fields
                    .entry(name)
                    .and_modify(|prev| {
                        if *prev != kind {
                            *prev = None;
                        }
                    })
                    .or_insert(kind);
            }
        }
    }

    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut seen_pos: BTreeSet<(usize, usize)> = BTreeSet::new();

    if compare {
        for (node, &kind) in ast.kind.iter().enumerate().take(n) {
            if kind == N::ExprBinary
                && let Some(replacement) = standalone_str_comparison(source, file, node)
                && let Some((start, end)) = sa_node_span(file, node)
            {
                edits.push((start, end, replacement));
            }
        }
    }

    for fn_node in 0..n {
        if ast.kind[fn_node] != N::ItemFn {
            continue;
        }
        let fn_first = (fn_node + 1).saturating_sub(ast.size[fn_node] as usize);
        let mut vars: BTreeMap<String, SaVarKind> = BTreeMap::new();
        for child in sa_node_children(file, fn_node) {
            if ast.kind[child] == N::Param {
                let pkids = sa_node_children(file, child);
                if pkids.len() >= 2
                    && let Some(pname) = sa_extract_pat_ident(source, file, pkids[0])
                    && let Some((ts, te)) = sa_node_span(file, pkids[1])
                    && let Some(k) = sa_classify_type_text(&source[ts..te])
                {
                    vars.insert(pname, k);
                }
            }
        }

        let mut stmts: Vec<usize> = Vec::new();
        for (sub, &kind) in ast.kind.iter().enumerate().take(fn_node).skip(fn_first) {
            if kind == N::StmtLet {
                stmts.push(sub);
            }
        }
        stmts.sort_by_key(|&s| ast.lo[s]);
        for st in stmts {
            let kids = sa_node_children(file, st);
            let Some(&pat) = kids.first() else {
                continue;
            };
            let Some(vname) = sa_extract_pat_ident(source, file, pat) else {
                continue;
            };
            let mut found = None;
            for &ch in &kids[1..] {
                let ck = ast.kind[ch];
                if ck.category() == nanorust_syntax::Category::Ty
                    && let Some((ts, te)) = sa_node_span(file, ch)
                {
                    found = sa_classify_type_text(&source[ts..te]);
                } else if ck.category() == nanorust_syntax::Category::Expr && found.is_none() {
                    found = sa_classify_expr(source, file, ch, &vars, &fn_rets, &fields);
                }
            }
            if let Some(k) = found {
                vars.insert(vname, k);
            }
        }

        for sub in fn_first..fn_node {
            let k = ast.kind[sub];
            if k == N::ExprIndex {
                let kids = sa_node_children(file, sub);
                if kids.len() >= 2 {
                    let base = kids[0];
                    if matches!(
                        sa_classify_expr(source, file, base, &vars, &fn_rets, &fields),
                        Some(SaVarKind::Vec | SaVarKind::VecRef)
                    ) && let Some((bs, be)) = sa_node_span(file, base)
                    {
                        let btxt = source[bs..be].trim();
                        if !btxt.ends_with(".as_slice()") && !btxt.ends_with(".as_mut_slice()") && seen_pos.insert((be, be)) {
                            let suffix = if sa_is_mut_context(file, &parents, sub) {
                                ".as_mut_slice()"
                            } else {
                                ".as_slice()"
                            };
                            edits.push((be, be, suffix.to_string()));
                        }
                    }
                }
            } else if k == N::ExprUnary {
                let lo = ast.lo[sub] as usize;
                if lo < file.tokens.kind.len() && file.tokens.kind[lo] == T::Star {
                    let kids = sa_node_children(file, sub);
                    if let Some(&inner) = kids.first()
                        && sa_classify_expr(source, file, inner, &vars, &fn_rets, &fields) == Some(SaVarKind::Box)
                        && let Some((is, ie)) = sa_node_span(file, inner)
                    {
                        let itxt = source[is..ie].trim();
                        if !itxt.ends_with(".as_ref()") && !itxt.ends_with(".as_mut()") {
                            let suffix = if sa_is_mut_context(file, &parents, sub) {
                                ".as_mut()"
                            } else {
                                ".as_ref()"
                            };
                            if ast.kind[inner] == N::ExprUnary {
                                if seen_pos.insert((is, ie)) {
                                    edits.push((is, ie, format!("({itxt}){suffix}")));
                                }
                            } else if seen_pos.insert((ie, ie)) {
                                edits.push((ie, ie, suffix.to_string()));
                            }
                        }
                    }
                }
            }
        }
    }

    if edits.is_empty() {
        return None;
    }
    Some(apply_edits(source, edits).0)
}

fn needs_standalone_str(source: &str, file: &File) -> bool {
    file.tokens.kind.windows(2).enumerate().any(|(i, tokens)| {
        matches!(tokens, [T::Dot | T::Colon, T::Ident])
            && matches!(
                slice_text(source, file, i + 1, i + 2),
                "lines" | "trim" | "trim_start" | "trim_end" | "starts_with" | "ends_with" | "is_empty" | "as_bytes" | "len"
            )
    })
}

fn standalone_linux_x86_64(cfg: Option<&[(String, Option<String>)]>) -> bool {
    let target = |key| cfg?.iter().find(|(k, _)| k == key)?.1.as_deref();
    target("target_os").map_or(cfg!(target_os = "linux"), |os| os == "linux")
        && target("target_arch").map_or(cfg!(target_arch = "x86_64"), |arch| arch == "x86_64")
}

fn inject_standalone_prelude(source: &str, file: &File, path: &str, cfg: Option<&[(String, Option<String>)]>) -> Option<String> {
    let str_methods = needs_standalone_str(source, file);
    if source.contains("mod __sa_rt") || (!str_methods && !source_needs_standalone_prelude(source)) {
        return None;
    }
    let is_root = is_standalone_crate_root(path, source);
    let mut mod_inserts: Vec<usize> = Vec::new();
    let ast = &file.ast;
    let toks = &file.tokens;
    for node in 0..ast.kind.len() {
        if ast.kind[node] != N::ItemMod {
            continue;
        }
        let lo = ast.lo[node] as usize;
        let hi = ast.hi[node] as usize;
        if hi == 0 || hi > toks.kind.len() || toks.kind[hi - 1] != T::CloseBrace {
            continue;
        }
        let close_pos = toks.start[hi - 1] as usize;
        let body_start = toks.start[lo] as usize;
        if !source[body_start..close_pos].contains("use crate::__sa_rt::*;") {
            mod_inserts.push(close_pos);
        }
    }
    mod_inserts.sort_unstable();
    mod_inserts.dedup();
    let mut out = String::with_capacity(source.len() + 8192);
    let mut cursor = 0usize;
    for pos in mod_inserts {
        if pos >= cursor && pos <= source.len() {
            out.push_str(&source[cursor..pos]);
            out.push_str(" use crate::__sa_rt::*; ");
            cursor = pos;
        }
    }
    out.push_str(&source[cursor..]);
    if is_root {
        let need_fmt_display = out.contains("SaFmt");
        let need_fmt_debug = out.contains("SaDebug") || out.contains("derive");
        let need_fmt_hex = out.contains("SaHex");
        let need_any_fmt = need_fmt_display || need_fmt_debug || need_fmt_hex;
        let need_str_eq = out.contains("SaStrEq");
        let need_eq = out.contains("SaEq") || need_str_eq || out.contains("derive") || out.contains(".contains(");
        let need_std = out.contains("std::") || out.contains("ExitCode") || out.contains(".write_str(");
        let need_str = str_methods || need_std;
        let need_alloc = out.contains("Vec") || out.contains("Box") || out.contains("String") || need_any_fmt || need_str_eq || need_str;
        out.push_str("\n#[allow(unused_imports)]\nuse self::__sa_rt::*;\n");
        out.push_str("pub mod __sa_rt {\n");
        out.push_str(STANDALONE_CORE_SRC);
        if out.contains(".wrapping_mul(") || out.contains(".wrapping_add(") || out.contains(".wrapping_sub(") {
            out.push_str(STANDALONE_INT_SRC);
        }
        if out.contains("sa_write_out") {
            out.push_str(STANDALONE_WRITE_OUT_SRC);
        }
        if out.contains("sa_write_err") {
            out.push_str(STANDALONE_WRITE_ERR_SRC);
        }
        if need_alloc {
            out.push_str(STANDALONE_ALLOC_SRC);
            if need_str {
                out.push_str(STANDALONE_STR_SRC);
            }
            if out.contains(".ends_with(")
                || out.contains(".contains(")
                || out.contains(".into_bytes(")
                || out.contains("from_utf8(")
                || out.contains(".clear(")
                || out.contains(".truncate(")
                || out.contains(".clone(")
            {
                out.push_str(STANDALONE_STRING_EXTRA_SRC);
            }
        }
        if need_eq {
            out.push_str(STANDALONE_EQ_PRIM_SRC);
            if need_alloc {
                out.push_str(STANDALONE_EQ_ALLOC_SRC);
            }
        }
        if need_any_fmt {
            emit_standalone_fmt(&mut out, need_fmt_display, need_fmt_debug, need_fmt_hex);
        }
        if need_std {
            out.push_str(STANDALONE_STD_SRC);
            if standalone_linux_x86_64(cfg) {
                out.push_str(include_str!("standalone_fs.rs"));
            }
            out.push_str(STANDALONE_STD_END_SRC);
            if need_str_eq {
                out.push_str(STANDALONE_OS_STR_EQ_SRC);
            }
        }
        out.push_str("}\n");
    } else {
        out.push_str("\n#[allow(unused_imports)]\nuse crate::__sa_rt::*;\n");
    }
    Some(out)
}

const STANDALONE_STD_SRC: &str = r#"
fn sa_atomic_bool_load_relaxed(_cell: &self::std::sync::atomic::AtomicBool) -> bool { unsafe { __nanorust_panic_abort() } }
fn sa_atomic_bool_load_acquire(_cell: &self::std::sync::atomic::AtomicBool) -> bool { unsafe { __nanorust_panic_abort() } }
fn sa_atomic_bool_load_seqcst(_cell: &self::std::sync::atomic::AtomicBool) -> bool { unsafe { __nanorust_panic_abort() } }
fn sa_atomic_bool_store_relaxed(_cell: &self::std::sync::atomic::AtomicBool, _value: bool) { unsafe { __nanorust_panic_abort() } }
fn sa_atomic_bool_store_release(_cell: &self::std::sync::atomic::AtomicBool, _value: bool) { unsafe { __nanorust_panic_abort() } }
fn sa_atomic_bool_store_seqcst(_cell: &self::std::sync::atomic::AtomicBool, _value: bool) { unsafe { __nanorust_panic_abort() } }
pub mod std {
    pub mod fmt {
        pub struct Error;
        pub type Result = super::super::Result<(), Error>;
        pub trait Write {
            fn write_str(&mut self, text: &str) -> Result;
        }
        impl Write for super::super::String {
            fn write_str(&mut self, text: &str) -> Result {
                self.push_str(text);
                super::super::Result::Ok(())
            }
        }
    }
    pub mod str {
        pub type Lines<'a> = super::super::SaIter<super::super::SaLines<'a>, &'a str>;
    }
    pub mod sync {
        pub mod atomic {
            use super::super::super::{
                sa_atomic_bool_load_acquire, sa_atomic_bool_load_relaxed, sa_atomic_bool_load_seqcst,
                sa_atomic_bool_store_relaxed, sa_atomic_bool_store_release, sa_atomic_bool_store_seqcst,
                sa_panic_str,
            };

            #[derive(Clone, Copy, PartialEq, Eq)]
            pub enum Ordering { Relaxed, Release, Acquire, AcqRel, SeqCst }

            #[repr(transparent)]
            pub struct AtomicBool(bool);

            impl AtomicBool {
                pub const fn new(value: bool) -> Self { AtomicBool(value) }
                pub fn load(&self, order: Ordering) -> bool {
                    match order {
                        Ordering::Relaxed => sa_atomic_bool_load_relaxed(self),
                        Ordering::Acquire => sa_atomic_bool_load_acquire(self),
                        Ordering::SeqCst => sa_atomic_bool_load_seqcst(self),
                        Ordering::Release | Ordering::AcqRel => sa_panic_str("invalid atomic load ordering"),
                    }
                }
                pub fn store(&self, value: bool, order: Ordering) {
                    match order {
                        Ordering::Relaxed => sa_atomic_bool_store_relaxed(self, value),
                        Ordering::Release => sa_atomic_bool_store_release(self, value),
                        Ordering::SeqCst => sa_atomic_bool_store_seqcst(self, value),
                        Ordering::Acquire | Ordering::AcqRel => sa_panic_str("invalid atomic store ordering"),
                    }
                }
            }
        }
    }
    pub mod iter {
        use super::super::Option;

        pub struct Once<T> {
            value: Option<T>,
        }
        pub fn once<T>(value: T) -> Once<T> {
            Once { value: Option::Some(value) }
        }
        impl<T> Once<T> {
            pub fn next(&mut self) -> Option<T> { self.value.take() }
            pub fn next_back(&mut self) -> Option<T> { self.next() }
            pub fn len(&self) -> usize { if self.value.is_some() { 1 } else { 0 } }
            pub fn chain<const N: usize>(self, tail: [T; N]) -> OnceArrayChain<T, N> {
                let mut rest = [const { Option::None }; N];
                let mut index = 0usize;
                for item in tail {
                    rest[index] = Option::Some(item);
                    index += 1;
                }
                OnceArrayChain { first: self, rest, index: 0 }
            }
        }

        pub struct OnceArrayChain<T, const N: usize> {
            first: Once<T>,
            rest: [Option<T>; N],
            index: usize,
        }
        impl<T, const N: usize> OnceArrayChain<T, N> {
            pub fn next(&mut self) -> Option<T> {
                if let Option::Some(value) = self.first.next() { return Option::Some(value); }
                if self.index == N { return Option::None; }
                let index = self.index;
                self.index += 1;
                self.rest[index].take()
            }
        }
    }
    pub mod num {
        pub use super::super::{IntErrorKind, ParseIntError};
    }
    pub mod process {
        #[derive(Clone, Copy, PartialEq, Eq)]
        pub struct ExitCode(pub u8);
        impl ExitCode {
            pub const SUCCESS: Self = Self(0);
            pub const FAILURE: Self = Self(1);
            pub fn from(code: u8) -> Self { Self(code) }
        }
        #[derive(Clone, Copy, PartialEq, Eq)]
        pub struct ExitStatus(pub i32);
        impl ExitStatus {
            pub fn success(&self) -> bool { self.0 == 0 }
            pub fn code(&self) -> super::super::Option<i32> { super::super::Option::Some(self.0) }
        }
        pub struct Output {
            pub status: ExitStatus,
            pub stdout: super::super::Vec<u8>,
            pub stderr: super::super::Vec<u8>,
        }
        pub struct Command {
            _prog: super::super::String,
        }
        impl Command {
            pub fn new(_prog: &str) -> Self { Self { _prog: super::super::String::new() } }
            pub fn arg(&mut self, _arg: &str) -> &mut Self { self }
            pub fn args(&mut self, _args: &[&str]) -> &mut Self { self }
            pub fn output(&mut self) -> super::super::Result<Output, super::super::String> {
                super::super::Result::Err(super::super::String::new())
            }
            pub fn status(&mut self) -> super::super::Result<ExitStatus, super::super::String> {
                super::super::Result::Err(super::super::String::new())
            }
        }
        pub fn exit(_code: i32) -> ! {
            unsafe { super::super::__nanorust_panic_abort() }
        }
    }
    pub mod path {
        use super::super::{Option, Result, Vec, sa_byte_eq, sa_slice_len, sa_slice_ptr, sa_slice_raw, sa_ptr_add, sa_str_len, sa_str_ptr};
        use super::ffi::OsStr;

        pub trait AsPathBytes {
            fn path_bytes(&self) -> &[u8];
        }
        impl<T: AsPathBytes + ?Sized> AsPathBytes for &T {
            fn path_bytes(&self) -> &[u8] { AsPathBytes::path_bytes(*self) }
        }
        impl AsPathBytes for str {
            fn path_bytes(&self) -> &[u8] { unsafe { sa_slice_raw(sa_str_ptr(self), sa_str_len(self)) } }
        }
        impl AsPathBytes for super::super::String {
            fn path_bytes(&self) -> &[u8] { self.as_bytes() }
        }
        impl AsPathBytes for super::ffi::OsString {
            fn path_bytes(&self) -> &[u8] { self.as_encoded_bytes() }
        }
        impl AsPathBytes for OsStr {
            fn path_bytes(&self) -> &[u8] { self.as_encoded_bytes() }
        }
        impl AsPathBytes for PathBuf {
            fn path_bytes(&self) -> &[u8] { self.inner.as_slice() }
        }
        impl AsPathBytes for Path {
            fn path_bytes(&self) -> &[u8] { unsafe { &*(self as *const Path as *const [u8]) } }
        }
        fn part(bytes: &[u8], start: usize, end: usize) -> &[u8] {
            unsafe { sa_slice_raw(sa_ptr_add(sa_slice_ptr(bytes) as *mut u8, start) as *const u8, end - start) }
        }
        fn component_end(bytes: &[u8], mut end: usize) -> usize {
            while end > 1 {
                if bytes[end - 1] == b'/' {
                    end -= 1;
                } else if bytes[end - 1] == b'.' && bytes[end - 2] == b'/' {
                    end -= 1;
                } else {
                    break;
                }
            }
            end
        }
        fn component_start(bytes: &[u8], mut end: usize) -> usize {
            while end > 0 && bytes[end - 1] != b'/' { end -= 1; }
            end
        }
        fn first_component_len(bytes: &[u8]) -> usize {
            if bytes[0] == b'/' { return 1; }
            let mut end = 1usize;
            while end < sa_slice_len(bytes) && bytes[end] != b'/' { end += 1; }
            end
        }
        fn after_component(bytes: &[u8], mut start: usize) -> &[u8] {
            let len = sa_slice_len(bytes);
            while start < len {
                if bytes[start] == b'/' {
                    start += 1;
                } else if bytes[start] == b'.' && (start + 1 == len || bytes[start + 1] == b'/') {
                    start += 1;
                } else {
                    break;
                }
            }
            part(bytes, start, len)
        }
        #[derive(Clone, Copy, PartialEq, Eq)]
        pub struct StripPrefixError(());
        pub trait IntoPathBytes {
            fn into_path_bytes(self) -> super::super::Vec<u8>;
        }
        impl IntoPathBytes for super::super::String {
            fn into_path_bytes(self) -> super::super::Vec<u8> { self.buf }
        }
        impl IntoPathBytes for super::ffi::OsString {
            fn into_path_bytes(self) -> super::super::Vec<u8> { self.bytes }
        }
        impl IntoPathBytes for &str {
            fn into_path_bytes(self) -> Vec<u8> { Path::new(self).to_path_buf().inner }
        }
        #[repr(transparent)]
        pub struct Path { bytes: [u8] }
        impl Path {
            fn from_bytes(bytes: &[u8]) -> &Path {
                unsafe { &*(bytes as *const [u8] as *const Path) }
            }
            pub fn new<S: AsPathBytes + ?Sized>(s: &S) -> &Path { Path::from_bytes(s.path_bytes()) }
            pub fn is_dir(&self) -> bool { false }
            pub fn is_file(&self) -> bool { false }
            pub fn is_absolute(&self) -> bool {
                let bytes = self.path_bytes();
                sa_slice_len(bytes) > 0 && bytes[0] == b'/'
            }
            pub fn exists(&self) -> bool { false }
            pub fn join(&self, p: &str) -> PathBuf {
                let child = Path::new(p);
                if child.is_absolute() { return child.to_path_buf(); }
                let mut out = self.to_path_buf();
                let len = out.inner.len();
                if len > 0 && out.inner.as_slice()[len - 1] != b'/' { out.inner.push(b'/'); }
                out.inner.extend_from_slice(child.path_bytes());
                out
            }
            pub fn strip_prefix<P: AsPathBytes>(&self, base: P) -> Result<&Path, StripPrefixError> {
                let bytes = self.path_bytes();
                let mut rest = part(bytes, 0, component_end(bytes, sa_slice_len(bytes)));
                let mut prefix = base.path_bytes();
                while sa_slice_len(prefix) > 0 {
                    if sa_slice_len(rest) == 0 { return Result::Err(StripPrefixError(())); }
                    let len = first_component_len(prefix);
                    if first_component_len(rest) != len || !sa_byte_eq(sa_slice_ptr(rest), sa_slice_ptr(prefix), len) {
                        return Result::Err(StripPrefixError(()));
                    }
                    rest = after_component(rest, len);
                    prefix = after_component(prefix, len);
                }
                Result::Ok(Path::from_bytes(rest))
            }
            pub fn ancestors(&self) -> Ancestors<'_> { Ancestors { next: Option::Some(self) } }
            pub fn parent(&self) -> Option<&Path> {
                let bytes = self.path_bytes();
                let end = component_end(bytes, sa_slice_len(bytes));
                let start = component_start(bytes, end);
                if start == end { return Option::None; }
                Option::Some(Path::from_bytes(part(bytes, 0, component_end(bytes, start))))
            }
            pub fn file_name(&self) -> Option<&OsStr> {
                let bytes = self.path_bytes();
                let end = component_end(bytes, sa_slice_len(bytes));
                let start = component_start(bytes, end);
                if start == end || (bytes[start] == b'.' && (end - start == 1 || (end - start == 2 && bytes[start + 1] == b'.'))) {
                    return Option::None;
                }
                Option::Some(OsStr::from_bytes(part(bytes, start, end)))
            }
            pub fn extension(&self) -> super::super::Option<&str> { super::super::Option::None }
            pub fn display(&self) -> &str { self.to_str().unwrap_or("") }
            pub fn to_str(&self) -> Option<&str> { OsStr::from_bytes(self.path_bytes()).to_str() }
            pub fn to_path_buf(&self) -> PathBuf {
                let mut inner = Vec::new();
                inner.extend_from_slice(self.path_bytes());
                PathBuf { inner }
            }
        }
        pub struct Ancestors<'a> {
            next: Option<&'a Path>,
        }
        impl<'a> Ancestors<'a> {
            pub fn next(&mut self) -> Option<&'a Path> {
                if let Option::Some(path) = self.next.take() {
                    self.next = path.parent();
                    return Option::Some(path);
                }
                Option::None
            }
            pub fn find<F: FnMut(&&'a Path) -> bool>(&mut self, mut predicate: F) -> Option<&'a Path> {
                while let Option::Some(path) = self.next() {
                    if predicate(&path) { return Option::Some(path); }
                }
                Option::None
            }
        }
        pub struct PathBuf {
            inner: Vec<u8>,
        }
        impl PathBuf {
            pub fn new() -> Self { Self { inner: Vec::new() } }
            pub fn from<T: IntoPathBytes>(s: T) -> Self { Self { inner: s.into_path_bytes() } }
            pub fn strip_prefix<P: AsPathBytes>(&self, base: P) -> Result<&Path, StripPrefixError> {
                self.as_path().strip_prefix(base)
            }
            pub fn as_path(&self) -> &Path { Path::from_bytes(self.inner.as_slice()) }
        }
    }
    pub mod ffi {
        #[repr(transparent)]
        pub struct OsStr { bytes: [u8] }
        impl OsStr {
            pub(super) fn from_bytes(bytes: &[u8]) -> &OsStr { unsafe { &*(bytes as *const [u8] as *const OsStr) } }
            pub fn as_encoded_bytes(&self) -> &[u8] { unsafe { &*(self as *const OsStr as *const [u8]) } }
            pub fn to_str(&self) -> super::super::Option<&str> {
                let bytes = self.as_encoded_bytes();
                let len = super::super::sa_slice_len(bytes);
                if !super::env::valid_utf8(bytes, len) { return super::super::Option::None; }
                super::super::Option::Some(unsafe { super::super::sa_str_raw(super::super::sa_slice_ptr(bytes), len) })
            }
        }
        pub struct OsString {
            pub(super) bytes: super::super::Vec<u8>,
        }
        impl OsString {
            pub fn as_encoded_bytes(&self) -> &[u8] { self.bytes.as_slice() }
            pub fn len(&self) -> usize { self.bytes.len() }
            pub fn is_empty(&self) -> bool { self.bytes.is_empty() }
        }
    }
    pub mod env {
        fn value_bytes(key: &str) -> super::super::Option<&[u8]> {
            let key_len = super::super::sa_str_len(key);
            let key_ptr = super::super::sa_str_ptr(key);
            let key_bytes = unsafe { super::super::sa_slice_raw(key_ptr, key_len) };
            let mut k = 0usize;
            while k < key_len {
                if key_bytes[k] == 0 || key_bytes[k] == b'=' {
                    return super::super::Option::None;
                }
                k += 1;
            }
            let envp = unsafe { __nanorust_envp() };
            if key_len > 0 && envp as usize != 0 {
                let mut i = 0usize;
                loop {
                    let entry = unsafe { *super::super::sa_ptr_add(envp as *mut *const u8, i) };
                    if entry as usize == 0 { break; }
                    i += 1;
                    let len = unsafe { strlen(entry) };
                    if len <= key_len { continue; }
                    let bytes = unsafe { super::super::sa_slice_raw(entry, len) };
                    if bytes[key_len] != b'=' || !super::super::sa_byte_eq(entry, key_ptr, key_len) { continue; }
                    let value = unsafe { super::super::sa_ptr_add(entry as *mut u8, key_len + 1) as *const u8 };
                    let value_len = len - key_len - 1;
                    return super::super::Option::Some(unsafe { super::super::sa_slice_raw(value, value_len) });
                }
            }
            super::super::Option::None
        }
        pub fn var(key: &str) -> super::super::Result<super::super::String, super::super::String> {
            if let super::super::Option::Some(raw) = value_bytes(key) {
                let len = super::super::sa_slice_len(raw);
                if valid_utf8(raw, len) {
                    let text = unsafe { super::super::sa_str_raw(super::super::sa_slice_ptr(raw), len) };
                    return super::super::Result::Ok(super::super::String::from(text));
                }
            }
            super::super::Result::Err(super::super::String::new())
        }
        pub fn var_os(key: &str) -> super::super::Option<super::ffi::OsString> {
            if let super::super::Option::Some(raw) = value_bytes(key) {
                let mut bytes = super::super::Vec::with_capacity(super::super::sa_slice_len(raw));
                bytes.extend_from_slice(raw);
                return super::super::Option::Some(super::ffi::OsString { bytes });
            }
            super::super::Option::None
        }
        unsafe extern "C" {
            fn __nanorust_envp() -> *const *const u8;
            fn __nanorust_arg(index: usize) -> *const u8;
            fn strlen(ptr: *const u8) -> usize;
        }
        pub struct Args {
            index: usize,
            end: usize,
        }
        pub fn args() -> Args {
            let mut end = 0usize;
            while unsafe { __nanorust_arg(end) as usize } != 0 {
                end += 1;
            }
            Args { index: 0, end }
        }
        impl Args {
            pub fn len(&self) -> usize { self.end - self.index }
            pub fn collect(mut self) -> super::super::Vec<super::super::String> {
                let mut values = super::super::Vec::with_capacity(self.len());
                while let super::super::Option::Some(value) = self.next() {
                    values.push(value);
                }
                values
            }
            pub fn skip(mut self, count: usize) -> Self {
                if count >= self.len() {
                    self.index = self.end;
                } else {
                    self.index += count;
                }
                self
            }
            pub fn next(&mut self) -> super::super::Option<super::super::String> {
                if self.index == self.end {
                    return super::super::Option::None;
                }
                let ptr = unsafe { __nanorust_arg(self.index) };
                self.index += 1;
                let len = unsafe { strlen(ptr) };
                let bytes = unsafe { super::super::sa_slice_raw(ptr, len) };
                if !valid_utf8(bytes, len) {
                    super::super::sa_panic_str("argument is not valid UTF-8");
                }
                let text = unsafe { super::super::sa_str_raw(ptr, len) };
                super::super::Option::Some(super::super::String::from(text))
            }
        }
        pub(super) fn valid_utf8(bytes: &[u8], len: usize) -> bool {
            let mut i = 0usize;
            while i < len {
                let first = bytes[i];
                i += 1;
                if first < 0x80 { continue; }
                if first < 0xc2 || first > 0xf4 { return false; }
                let extra = if first < 0xe0 { 1usize } else if first < 0xf0 { 2usize } else { 3usize };
                if len - i < extra { return false; }
                let second = bytes[i];
                if (first == 0xe0 && second < 0xa0) || (first == 0xed && second >= 0xa0)
                    || (first == 0xf0 && second < 0x90) || (first == 0xf4 && second >= 0x90) {
                    return false;
                }
                let end = i + extra;
                while i < end {
                    if bytes[i] < 0x80 || bytes[i] >= 0xc0 { return false; }
                    i += 1;
                }
            }
            true
        }
        pub fn vars() -> super::super::Vec<(super::super::String, super::super::String)> {
            super::super::Vec::new()
        }
        pub fn current_dir() -> super::super::Result<super::path::PathBuf, super::super::String> {
            super::super::Result::Ok(super::path::PathBuf::new())
        }
    }
    pub mod fs {
        use super::super::{Result, String};

        pub struct DirEntry {
            path: super::path::PathBuf,
        }
        impl DirEntry {
            pub fn path(&self) -> super::path::PathBuf { super::path::PathBuf::new() }
        }
"#;

const STANDALONE_STD_END_SRC: &str = r#"
        pub fn read_dir(_path: &super::path::Path) -> super::super::Result<super::super::Vec<super::super::Result<DirEntry, super::super::String>>, super::super::String> {
            super::super::Result::Ok(super::super::Vec::new())
        }
    }
}
"#;

const STANDALONE_OS_STR_EQ_SRC: &str = r#"
impl SaStrEq for &std::ffi::OsStr {
    fn sa_str_eq(&self, other: &str) -> bool {
        let bytes = self.as_encoded_bytes();
        let len = sa_slice_len(bytes);
        if len != sa_str_len(other) { return false; }
        sa_byte_eq(sa_slice_ptr(bytes), sa_str_ptr(other), len)
    }
}
impl SaStrEq for std::ffi::OsString {
    fn sa_str_eq(&self, other: &str) -> bool {
        let len = self.len();
        if len != sa_str_len(other) { return false; }
        sa_byte_eq(sa_slice_ptr(self.as_encoded_bytes()), sa_str_ptr(other), len)
    }
}
"#;

const STANDALONE_CORE_SRC: &str = r#"
unsafe extern "C" {
    pub fn __nanorust_alloc(size: usize, align: usize) -> *mut u8;
    pub fn __nanorust_alloc_zeroed(size: usize, align: usize) -> *mut u8;
    pub fn __nanorust_realloc(ptr: *mut u8, old_size: usize, align: usize, new_size: usize) -> *mut u8;
    pub fn __nanorust_dealloc(ptr: *mut u8, size: usize, align: usize);
    pub fn __nanorust_write_stdout(ptr: *const u8, len: usize) -> isize;
    pub fn __nanorust_write_stderr(ptr: *const u8, len: usize) -> isize;
    pub fn __nanorust_panic_abort() -> !;
}
pub fn sa_size_of<T>() -> usize { 0 }
pub fn sa_align_of<T>() -> usize { 1 }
pub unsafe fn sa_ptr_read<T>(_p: *const T) -> T { unsafe { __nanorust_panic_abort() } }
pub unsafe fn sa_ptr_write<T>(_p: *mut T, _v: T) {}
pub unsafe fn sa_ptr_add<T>(p: *mut T, _n: usize) -> *mut T { p }
pub unsafe fn sa_slice_raw<'a, T>(_p: *const T, _len: usize) -> &'a [T] { unsafe { __nanorust_panic_abort() } }
pub unsafe fn sa_slice_raw_mut<'a, T>(_p: *mut T, _len: usize) -> &'a mut [T] { unsafe { __nanorust_panic_abort() } }
pub unsafe fn sa_str_raw<'a>(_p: *const u8, _len: usize) -> &'a str { "" }
pub fn sa_str_ptr(_s: &str) -> *const u8 { 0usize as *const u8 }
pub fn sa_str_len(_s: &str) -> usize { 0 }
pub fn sa_slice_ptr<T>(_s: &[T]) -> *const T { 0usize as *const T }
pub fn sa_slice_len<T>(_s: &[T]) -> usize { 0 }
pub fn sa_byte_eq(_a: *const u8, _b: *const u8, _len: usize) -> bool { false }
pub unsafe fn sa_copy_nonoverlapping(_dst: *mut u8, _src: *const u8, _len: usize) {}
pub fn sa_panic_str(msg: &str) -> ! {
    let len = sa_str_len(msg);
    if len > 0 {
        unsafe { __nanorust_write_stdout(sa_str_ptr(msg), len); }
    }
    let nl = b"\n";
    unsafe {
        __nanorust_write_stdout(&nl[0] as *const u8, 1);
        __nanorust_panic_abort()
    }
}
pub enum Option<T> {
    None,
    Some(T),
}
pub use Option::{None, Some};
impl<T> Option<T> {
    pub fn is_some(&self) -> bool {
        match self { Option::Some(_) => true, Option::None => false }
    }
    pub fn is_none(&self) -> bool { !self.is_some() }
    pub fn and_then<U, F: FnOnce(T) -> Option<U>>(self, f: F) -> Option<U> {
        match self { Option::Some(value) => f(value), Option::None => Option::None }
    }
    pub fn is_some_and<F: FnOnce(T) -> bool>(self, f: F) -> bool {
        match self { Option::Some(value) => f(value), Option::None => false }
    }
    pub fn is_none_or<F: FnOnce(T) -> bool>(self, f: F) -> bool {
        match self { Option::Some(value) => f(value), Option::None => true }
    }
    pub fn unwrap(self) -> T {
        match self { Option::Some(v) => v, Option::None => sa_panic_str("called Option::unwrap() on a None value") }
    }
    pub fn expect(self, msg: &str) -> T {
        match self { Option::Some(v) => v, Option::None => sa_panic_str(msg) }
    }
    pub fn unwrap_or(self, default: T) -> T {
        match self { Option::Some(v) => v, Option::None => default }
    }
    pub fn as_ref(&self) -> Option<&T> {
        match self { Option::Some(v) => Option::Some(v), Option::None => Option::None }
    }
    pub fn as_mut(&mut self) -> Option<&mut T> {
        match self { Option::Some(v) => Option::Some(v), Option::None => Option::None }
    }
    pub fn take(&mut self) -> Option<T> {
        let p = self as *mut Option<T>;
        unsafe {
            let old = sa_ptr_read(p as *const Option<T>);
            sa_ptr_write(p, Option::None);
            old
        }
    }
    pub fn ok_or<E>(self, err: E) -> Result<T, E> {
        match self { Option::Some(v) => Result::Ok(v), Option::None => Result::Err(err) }
    }
}
pub enum Result<T, E> {
    Ok(T),
    Err(E),
}
pub use Result::{Err, Ok};
impl<T, E> Result<T, E> {
    pub fn is_ok(&self) -> bool {
        match self { Result::Ok(_) => true, Result::Err(_) => false }
    }
    pub fn is_err(&self) -> bool { !self.is_ok() }
    pub fn is_ok_and<F: FnOnce(T) -> bool>(self, f: F) -> bool {
        match self { Result::Ok(value) => f(value), Result::Err(_) => false }
    }
    pub fn unwrap(self) -> T {
        match self { Result::Ok(v) => v, Result::Err(_) => sa_panic_str("called Result::unwrap() on an Err value") }
    }
    pub fn expect(self, msg: &str) -> T {
        match self { Result::Ok(v) => v, Result::Err(_) => sa_panic_str(msg) }
    }
    pub fn unwrap_err(self) -> E {
        match self { Result::Err(e) => e, Result::Ok(_) => sa_panic_str("called Result::unwrap_err() on an Ok value") }
    }
    pub fn unwrap_or(self, default: T) -> T {
        match self { Result::Ok(v) => v, Result::Err(_) => default }
    }
    pub fn ok(self) -> Option<T> {
        match self { Result::Ok(v) => Option::Some(v), Result::Err(_) => Option::None }
    }
    pub fn err(self) -> Option<E> {
        match self { Result::Err(e) => Option::Some(e), Result::Ok(_) => Option::None }
    }
    pub fn as_ref(&self) -> Result<&T, &E> {
        match self { Result::Ok(v) => Result::Ok(v), Result::Err(e) => Result::Err(e) }
    }
    pub fn as_mut(&mut self) -> Result<&mut T, &mut E> {
        match self { Result::Ok(v) => Result::Ok(v), Result::Err(e) => Result::Err(e) }
    }
}
pub trait Default { fn default() -> Self; }
impl Default for &str { fn default() -> Self { "" } }
impl Default for bool { fn default() -> Self { false } }
impl Default for char { fn default() -> Self { '\0' } }
impl Default for i8 { fn default() -> Self { 0 } }
impl Default for i16 { fn default() -> Self { 0 } }
impl Default for i32 { fn default() -> Self { 0 } }
impl Default for i64 { fn default() -> Self { 0 } }
impl Default for i128 { fn default() -> Self { 0 } }
impl Default for isize { fn default() -> Self { 0 } }
impl Default for u8 { fn default() -> Self { 0 } }
impl Default for u16 { fn default() -> Self { 0 } }
impl Default for u32 { fn default() -> Self { 0 } }
impl Default for u64 { fn default() -> Self { 0 } }
impl Default for u128 { fn default() -> Self { 0 } }
impl Default for usize { fn default() -> Self { 0 } }
impl Default for f32 { fn default() -> Self { 0.0 } }
impl Default for f64 { fn default() -> Self { 0.0 } }
impl<T> Default for Option<T> { fn default() -> Self { Option::None } }
pub enum IntErrorKind { Empty, InvalidDigit, PosOverflow }
pub struct ParseIntError { kind: IntErrorKind }
impl ParseIntError {
    pub fn kind(&self) -> &IntErrorKind { &self.kind }
}
pub trait SaParse {
    fn parse<T: SaFromStr>(&self) -> Result<T, ParseIntError>;
}
impl SaParse for str {
    fn parse<T: SaFromStr>(&self) -> Result<T, ParseIntError> { T::sa_from_str(self) }
}
pub trait SaFromStr {
    fn sa_from_str(s: &str) -> Result<Self, ParseIntError>;
}
impl SaFromStr for u64 {
    fn sa_from_str(s: &str) -> Result<Self, ParseIntError> {
        let len = sa_str_len(s);
        if len == 0 { return Err(ParseIntError { kind: IntErrorKind::Empty }); }
        let bytes = unsafe { sa_slice_raw(sa_str_ptr(s), len) };
        let mut i = if bytes[0] == b'+' { 1usize } else { 0usize };
        if i == len { return Err(ParseIntError { kind: IntErrorKind::InvalidDigit }); }
        let mut value = 0u64;
        while i < len {
            let b = bytes[i];
            if b < b'0' || b > b'9' {
                return Err(ParseIntError { kind: IntErrorKind::InvalidDigit });
            }
            let digit = (b - b'0') as u64;
            if value > (u64::MAX - digit) / 10 {
                return Err(ParseIntError { kind: IntErrorKind::PosOverflow });
            }
            value = value * 10 + digit;
            i += 1;
        }
        Ok(value)
    }
}
impl<T: Default, E> Result<T, E> {
    pub fn unwrap_or_default(self) -> T {
        match self { Result::Ok(v) => v, Result::Err(_) => T::default() }
    }
}
impl<T: Default> Option<T> {
    pub fn unwrap_or_default(self) -> T {
        match self { Option::Some(v) => v, Option::None => T::default() }
    }
}
"#;

const STANDALONE_ALLOC_SRC: &str = r#"
impl Default for String { fn default() -> Self { String::new() } }
impl Option<String> {
    pub fn as_deref(&self) -> Option<&str> {
        match self { Option::Some(s) => Option::Some(s.as_str()), Option::None => Option::None }
    }
}
impl SaParse for String {
    fn parse<T: SaFromStr>(&self) -> Result<T, ParseIntError> { self.as_str().parse::<T>() }
}
impl<T> Default for Vec<T> { fn default() -> Self { Vec::new() } }
pub struct Box<T> {
    ptr: *mut T,
}
impl<T> Box<T> {
    pub fn new(val: T) -> Box<T> {
        let sz = sa_size_of::<T>();
        let al = sa_align_of::<T>();
        let raw = if sz == 0 {
            al as *mut T
        } else {
            let p = unsafe { __nanorust_alloc(sz, al) };
            if (p as usize) == 0 {
                sa_panic_str("memory allocation failed");
            }
            p as *mut T
        };
        unsafe { sa_ptr_write(raw, val); }
        Box { ptr: raw }
    }
    pub fn as_ref(&self) -> &T {
        unsafe { &*self.ptr }
    }
    pub fn as_mut(&mut self) -> &mut T {
        unsafe { &mut *self.ptr }
    }
    pub fn into_inner(self) -> T {
        let v = unsafe { sa_ptr_read(self.ptr as *const T) };
        let sz = sa_size_of::<T>();
        if sz > 0 {
            let al = sa_align_of::<T>();
            unsafe { __nanorust_dealloc(self.ptr as *mut u8, sz, al); }
        }
        v
    }
    pub fn into_raw(self) -> *mut T { self.ptr }
    pub unsafe fn from_raw(ptr: *mut T) -> Box<T> { Box { ptr } }
    pub fn free(self) {
        let sz = sa_size_of::<T>();
        if sz > 0 {
            let al = sa_align_of::<T>();
            unsafe { __nanorust_dealloc(self.ptr as *mut u8, sz, al); }
        }
    }
}
pub struct Vec<T> {
    ptr: *mut T,
    cap: usize,
    len: usize,
}
impl<T> Vec<T> {
    pub fn new() -> Vec<T> {
        let al = sa_align_of::<T>();
        Vec { ptr: al as *mut T, cap: 0, len: 0 }
    }
    pub fn with_capacity(cap: usize) -> Vec<T> {
        let mut v = Vec::new();
        if cap > 0 {
            v.reserve(cap);
        }
        v
    }
    pub fn len(&self) -> usize { self.len }
    pub fn is_empty(&self) -> bool { self.len == 0 }
    pub fn capacity(&self) -> usize { self.cap }
    pub fn as_ptr(&self) -> *const T { self.ptr as *const T }
    pub fn as_mut_ptr(&mut self) -> *mut T { self.ptr }
    pub fn as_slice(&self) -> &[T] {
        unsafe { sa_slice_raw(self.ptr as *const T, self.len) }
    }
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        unsafe { sa_slice_raw_mut(self.ptr, self.len) }
    }
    pub fn reserve(&mut self, additional: usize) {
        let needed = self.len + additional;
        if needed <= self.cap {
            return;
        }
        let sz = sa_size_of::<T>();
        if sz == 0 {
            self.cap = needed;
            return;
        }
        let al = sa_align_of::<T>();
        let mut new_cap = if self.cap == 0 { 4usize } else { self.cap * 2 };
        if new_cap < needed {
            new_cap = needed;
        }
        let new_bytes = new_cap * sz;
        let new_ptr = if self.cap == 0 {
            unsafe { __nanorust_alloc(new_bytes, al) }
        } else {
            unsafe { __nanorust_realloc(self.ptr as *mut u8, self.cap * sz, al, new_bytes) }
        };
        if (new_ptr as usize) == 0 {
            sa_panic_str("memory allocation failed");
        }
        self.ptr = new_ptr as *mut T;
        self.cap = new_cap;
    }
    pub fn push(&mut self, value: T) {
        if self.len == self.cap {
            self.reserve(1);
        }
        unsafe {
            let dst = sa_ptr_add(self.ptr, self.len);
            sa_ptr_write(dst, value);
        }
        self.len += 1;
    }
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return Option::None;
        }
        self.len -= 1;
        let v = unsafe {
            let src = sa_ptr_add(self.ptr, self.len);
            sa_ptr_read(src as *const T)
        };
        Option::Some(v)
    }
    pub fn get(&self, idx: usize) -> Option<&T> {
        if idx < self.len {
            Option::Some(unsafe { &*(sa_ptr_add(self.ptr, idx) as *const T) })
        } else {
            Option::None
        }
    }
    pub fn get_mut(&mut self, idx: usize) -> Option<&mut T> {
        if idx < self.len {
            Option::Some(unsafe { &mut *sa_ptr_add(self.ptr, idx) })
        } else {
            Option::None
        }
    }
    pub fn first(&self) -> Option<&T> { self.get(0) }
    pub fn last(&self) -> Option<&T> {
        if self.len == 0 { Option::None } else { self.get(self.len - 1) }
    }
    pub fn clear(&mut self) { self.len = 0; }
    pub fn truncate(&mut self, new_len: usize) {
        if new_len < self.len { self.len = new_len; }
    }
    pub fn swap_remove(&mut self, idx: usize) -> T {
        if idx >= self.len {
            sa_panic_str("swap_remove index out of bounds");
        }
        let last = self.len - 1;
        let out = unsafe { sa_ptr_read(sa_ptr_add(self.ptr, idx) as *const T) };
        if idx != last {
            unsafe {
                let tail = sa_ptr_read(sa_ptr_add(self.ptr, last) as *const T);
                sa_ptr_write(sa_ptr_add(self.ptr, idx), tail);
            }
        }
        self.len = last;
        out
    }
    pub fn extend_from_slice(&mut self, other: &[T]) {
        let n = sa_slice_len(other);
        if n == 0 {
            return;
        }
        self.reserve(n);
        let sz = sa_size_of::<T>();
        if sz > 0 {
            unsafe {
                let dst = sa_ptr_add(self.ptr, self.len) as *mut u8;
                let src = sa_slice_ptr(other) as *const u8;
                sa_copy_nonoverlapping(dst, src, n * sz);
            }
        }
        self.len += n;
    }
    pub fn free(self) {
        let sz = sa_size_of::<T>();
        if sz > 0 && self.cap > 0 {
            let al = sa_align_of::<T>();
            unsafe { __nanorust_dealloc(self.ptr as *mut u8, self.cap * sz, al); }
        }
    }
}
pub struct String {
    buf: Vec<u8>,
}
impl String {
    pub fn new() -> String { String { buf: Vec::new() } }
    pub fn with_capacity(cap: usize) -> String { String { buf: Vec::with_capacity(cap) } }
    pub fn from(s: &str) -> String {
        let mut out = String::with_capacity(sa_str_len(s));
        out.push_str(s);
        out
    }
    pub fn len(&self) -> usize { self.buf.len() }
    pub fn is_empty(&self) -> bool { self.buf.is_empty() }
    pub fn capacity(&self) -> usize { self.buf.capacity() }
    pub fn as_ptr(&self) -> *const u8 { self.buf.as_ptr() }
    pub fn as_bytes(&self) -> &[u8] { self.buf.as_slice() }
    pub fn as_str(&self) -> &str {
        unsafe { sa_str_raw(self.buf.as_ptr(), self.buf.len()) }
    }
    pub fn push_str(&mut self, s: &str) {
        let len = sa_str_len(s);
        if len == 0 {
            return;
        }
        self.buf.reserve(len);
        unsafe {
            let dst = sa_ptr_add(self.buf.as_mut_ptr(), self.buf.len());
            sa_copy_nonoverlapping(dst, sa_str_ptr(s), len);
        }
        self.buf.len += len;
    }
    pub fn push(&mut self, ch: char) {
        let c = ch as u32;
        if c < 0x80 {
            self.buf.push(c as u8);
        } else if c < 0x800 {
            self.buf.push((0xc0 | (c >> 6)) as u8);
            self.buf.push((0x80 | (c & 0x3f)) as u8);
        } else if c < 0x10000 {
            self.buf.push((0xe0 | (c >> 12)) as u8);
            self.buf.push((0x80 | ((c >> 6) & 0x3f)) as u8);
            self.buf.push((0x80 | (c & 0x3f)) as u8);
        } else {
            self.buf.push((0xf0 | (c >> 18)) as u8);
            self.buf.push((0x80 | ((c >> 12) & 0x3f)) as u8);
            self.buf.push((0x80 | ((c >> 6) & 0x3f)) as u8);
            self.buf.push((0x80 | (c & 0x3f)) as u8);
        }
    }
    pub fn free(self) { self.buf.free(); }
}
"#;

const STANDALONE_WRITE_OUT_SRC: &str = r#"
pub fn sa_write_out(s: &str) {
    let len = sa_str_len(s);
    if len > 0 {
        unsafe { __nanorust_write_stdout(sa_str_ptr(s), len); }
    }
}
"#;

const STANDALONE_WRITE_ERR_SRC: &str = r#"
pub fn sa_write_err(s: &str) {
    let len = sa_str_len(s);
    if len > 0 {
        unsafe { __nanorust_write_stderr(sa_str_ptr(s), len); }
    }
}
"#;

const STANDALONE_STR_SRC: &str = r#"
fn sa_str_part(s: &str, start: usize, end: usize) -> &str {
    unsafe { sa_str_raw(sa_ptr_add(sa_str_ptr(s) as *mut u8, start) as *const u8, end - start) }
}
fn sa_scalar(bytes: &[u8], start: usize) -> u32 {
    let b = bytes[start];
    if b < 0x80 { return b as u32; }
    let mut value = if b < 0xe0 { b & 0x1f } else if b < 0xf0 { b & 0x0f } else { b & 0x07 } as u32;
    let mut end = start + 1;
    while end < sa_slice_len(bytes) && bytes[end] & 0xc0 == 0x80 {
        value = (value << 6) | ((bytes[end] & 0x3f) as u32);
        end += 1;
    }
    value
}
fn sa_whitespace(c: u32) -> bool {
    (c >= 9 && c <= 13) || c == 32 || c == 0x85 || c == 0xa0 || c == 0x1680 ||
        (c >= 0x2000 && c <= 0x200a) || c == 0x2028 || c == 0x2029 || c == 0x202f ||
        c == 0x205f || c == 0x3000
}
fn sa_trim(text: &str, left: bool, right: bool) -> &str {
    let bytes = text.as_bytes();
    let mut start = 0usize;
    let mut end = sa_slice_len(bytes);
    if right {
        while end > 0 {
            let mut last = end - 1;
            while last > 0 && bytes[last] & 0xc0 == 0x80 { last -= 1; }
            if !sa_whitespace(sa_scalar(bytes, last)) { break; }
            end = last;
        }
    }
    if left {
        while start < end && sa_whitespace(sa_scalar(bytes, start)) {
            start += 1;
            while start < end && bytes[start] & 0xc0 == 0x80 { start += 1; }
        }
    }
    sa_str_part(text, start, end)
}
pub trait SaPrefix {
    fn sa_prefix_of(self, text: &str) -> bool;
    fn sa_suffix_of(self, text: &str) -> bool;
}
impl SaPrefix for char {
    fn sa_prefix_of(self, text: &str) -> bool {
        sa_str_len(text) != 0 && sa_scalar(text.as_bytes(), 0) == self as u32
    }
    fn sa_suffix_of(self, text: &str) -> bool {
        let len = sa_str_len(text);
        if len == 0 { return false; }
        let bytes = text.as_bytes();
        let mut last = len - 1;
        while last > 0 && bytes[last] & 0xc0 == 0x80 { last -= 1; }
        sa_scalar(bytes, last) == self as u32
    }
}
impl SaPrefix for &str {
    fn sa_prefix_of(self, text: &str) -> bool {
        let len = sa_str_len(self);
        len <= sa_str_len(text) && sa_byte_eq(sa_str_ptr(text), sa_str_ptr(self), len)
    }
    fn sa_suffix_of(self, text: &str) -> bool {
        let len = sa_str_len(self);
        let tlen = sa_str_len(text);
        if len > tlen { return false; }
        let off = tlen - len;
        sa_byte_eq(unsafe { sa_ptr_add(sa_str_ptr(text) as *mut u8, off) as *const u8 }, sa_str_ptr(self), len)
    }
}
impl SaPrefix for &String {
    fn sa_prefix_of(self, text: &str) -> bool { self.as_str().sa_prefix_of(text) }
    fn sa_suffix_of(self, text: &str) -> bool { self.as_str().sa_suffix_of(text) }
}
pub trait SaStr {
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool;
    fn as_bytes(&self) -> &[u8];
    fn starts_with<P: SaPrefix>(&self, pat: P) -> bool;
    fn ends_with<P: SaPrefix>(&self, pat: P) -> bool;
    fn trim(&self) -> &str;
    fn trim_start(&self) -> &str;
    fn trim_end(&self) -> &str;
    fn lines(&self) -> SaIter<SaLines<'_>, &str>;
}
impl SaStr for str {
    fn len(&self) -> usize { sa_str_len(self) }
    fn is_empty(&self) -> bool { sa_str_len(self) == 0 }
    fn as_bytes(&self) -> &[u8] { unsafe { sa_slice_raw(sa_str_ptr(self), sa_str_len(self)) } }
    fn starts_with<P: SaPrefix>(&self, pat: P) -> bool { pat.sa_prefix_of(self) }
    fn ends_with<P: SaPrefix>(&self, pat: P) -> bool { pat.sa_suffix_of(self) }
    fn trim(&self) -> &str { sa_trim(self, true, true) }
    fn trim_start(&self) -> &str { sa_trim(self, true, false) }
    fn trim_end(&self) -> &str { sa_trim(self, false, true) }
    fn lines(&self) -> SaIter<SaLines<'_>, &str> {
        SaIter { source: SaLines { rest: self }, item: [] }
    }
}
impl String {
    pub fn starts_with<P: SaPrefix>(&self, pat: P) -> bool { pat.sa_prefix_of(self.as_str()) }
    pub fn trim(&self) -> &str { self.as_str().trim() }
    pub fn trim_start(&self) -> &str { self.as_str().trim_start() }
    pub fn trim_end(&self) -> &str { self.as_str().trim_end() }
    pub fn lines(&self) -> SaIter<SaLines<'_>, &str> { self.as_str().lines() }
}
pub struct SaLines<'a> {
    rest: &'a str,
}
pub trait SaNext<T> {
    fn sa_next(&mut self) -> Option<T>;
}
impl<'a> SaNext<&'a str> for SaLines<'a> {
    fn sa_next(&mut self) -> Option<&'a str> {
        let text = self.rest;
        let len = sa_str_len(text);
        if len == 0 { return Option::None; }
        let bytes = text.as_bytes();
        let mut end = 0usize;
        while end < len && bytes[end] != b'\n' { end += 1; }
        if end == len {
            self.rest = "";
            return Option::Some(text);
        }
        self.rest = sa_str_part(text, end + 1, len);
        if end > 0 && bytes[end - 1] == b'\r' { end -= 1; }
        Option::Some(sa_str_part(text, 0, end))
    }
}
pub struct SaIter<S, T> {
    source: S,
    item: [T; 0],
}
impl<S: SaNext<T>, T> SaIter<S, T> {
    pub fn next(&mut self) -> Option<T> { self.source.sa_next() }
    pub fn map<B, F: FnMut(T) -> B>(self, f: F) -> SaIter<SaMap<S, T, F>, B> {
        SaIter { source: SaMap { iter: self, f }, item: [] }
    }
    pub fn filter<P: FnMut(&T) -> bool>(self, predicate: P) -> SaIter<SaFilter<S, T, P>, T> {
        SaIter { source: SaFilter { iter: self, predicate }, item: [] }
    }
    pub fn count(mut self) -> usize {
        let mut n = 0usize;
        while self.next().is_some() { n += 1; }
        n
    }
}
pub struct SaMap<S, T, F> {
    iter: SaIter<S, T>,
    f: F,
}
impl<S: SaNext<T>, T, F: FnMut(T) -> B, B> SaNext<B> for SaMap<S, T, F> {
    fn sa_next(&mut self) -> Option<B> {
        match self.iter.next() {
            Option::Some(value) => Option::Some((self.f)(value)),
            Option::None => Option::None,
        }
    }
}
pub struct SaFilter<S, T, P> {
    iter: SaIter<S, T>,
    predicate: P,
}
impl<S: SaNext<T>, T, P: FnMut(&T) -> bool> SaNext<T> for SaFilter<S, T, P> {
    fn sa_next(&mut self) -> Option<T> {
        while let Option::Some(value) = self.iter.next() {
            if (self.predicate)(&value) { return Option::Some(value); }
        }
        Option::None
    }
}
"#;

const STANDALONE_STRING_EXTRA_SRC: &str = r#"
impl String {
    pub fn clear(&mut self) { self.buf.clear(); }
    pub fn truncate(&mut self, new_len: usize) { self.buf.truncate(new_len); }
    pub fn ends_with(&self, pat: &str) -> bool {
        let pl = sa_str_len(pat);
        if pl > self.len() { return false; }
        let off = self.len() - pl;
        sa_byte_eq(unsafe { sa_ptr_add(self.buf.ptr, off) as *const u8 }, sa_str_ptr(pat), pl)
    }
    pub fn contains(&self, pat: &str) -> bool {
        let pl = sa_str_len(pat);
        let sl = self.len();
        if pl == 0 { return true; }
        if pl > sl { return false; }
        let mut i: usize = 0;
        let limit = sl - pl;
        while i <= limit {
            if sa_byte_eq(unsafe { sa_ptr_add(self.buf.ptr, i) as *const u8 }, sa_str_ptr(pat), pl) {
                return true;
            }
            i += 1;
        }
        false
    }
    pub fn clone(&self) -> String { String::from(self.as_str()) }
    pub fn into_bytes(self) -> Vec<u8> { self.buf }
    pub fn from_utf8(bytes: Vec<u8>) -> Result<String, Vec<u8>> { Result::Ok(String { buf: bytes }) }
}
"#;

const STANDALONE_EQ_PRIM_SRC: &str = r#"
pub trait SaEq {
    fn sa_eq(&self, other: &Self) -> bool;
}
pub trait SaStrEq {
    fn sa_str_eq(&self, other: &str) -> bool;
}
pub trait SaSliceContains<T> {
    fn contains(&self, needle: &T) -> bool;
}
impl<T: SaEq> SaSliceContains<T> for [T] {
    fn contains(&self, needle: &T) -> bool {
        for value in self {
            if SaEq::sa_eq(value, needle) { return true; }
        }
        false
    }
}
impl SaEq for bool { fn sa_eq(&self, other: &bool) -> bool { *self == *other } }
impl SaEq for char { fn sa_eq(&self, other: &char) -> bool { *self == *other } }
impl SaEq for i8 { fn sa_eq(&self, other: &i8) -> bool { *self == *other } }
impl SaEq for i16 { fn sa_eq(&self, other: &i16) -> bool { *self == *other } }
impl SaEq for i32 { fn sa_eq(&self, other: &i32) -> bool { *self == *other } }
impl SaEq for i64 { fn sa_eq(&self, other: &i64) -> bool { *self == *other } }
impl SaEq for isize { fn sa_eq(&self, other: &isize) -> bool { *self == *other } }
impl SaEq for u8 { fn sa_eq(&self, other: &u8) -> bool { *self == *other } }
impl SaEq for u16 { fn sa_eq(&self, other: &u16) -> bool { *self == *other } }
impl SaEq for u32 { fn sa_eq(&self, other: &u32) -> bool { *self == *other } }
impl SaEq for u64 { fn sa_eq(&self, other: &u64) -> bool { *self == *other } }
impl SaEq for usize { fn sa_eq(&self, other: &usize) -> bool { *self == *other } }
impl SaEq for f32 { fn sa_eq(&self, other: &f32) -> bool { *self == *other } }
impl SaEq for f64 { fn sa_eq(&self, other: &f64) -> bool { *self == *other } }
impl SaEq for () { fn sa_eq(&self, _other: &()) -> bool { true } }
impl SaEq for str {
    fn sa_eq(&self, other: &str) -> bool {
        let l = sa_str_len(self);
        if l != sa_str_len(other) { return false; }
        sa_byte_eq(sa_str_ptr(self), sa_str_ptr(other), l)
    }
}
impl SaStrEq for &str {
    fn sa_str_eq(&self, other: &str) -> bool {
        let l = sa_str_len(*self);
        if l != sa_str_len(other) { return false; }
        sa_byte_eq(sa_str_ptr(*self), sa_str_ptr(other), l)
    }
}
impl<T: SaEq> SaEq for &[T] {
    fn sa_eq(&self, other: &&[T]) -> bool {
        let l = sa_slice_len(*self);
        if l != sa_slice_len(*other) { return false; }
        let mut i: usize = 0;
        let ap = sa_slice_ptr(*self) as *mut T;
        let bp = sa_slice_ptr(*other) as *mut T;
        while i < l {
            let a = unsafe { &*(sa_ptr_add(ap, i) as *const T) };
            let b = unsafe { &*(sa_ptr_add(bp, i) as *const T) };
            if !SaEq::sa_eq(a, b) { return false; }
            i += 1;
        }
        true
    }
}
impl<T: SaEq> SaEq for Option<T> {
    fn sa_eq(&self, other: &Option<T>) -> bool {
        match self {
            Option::None => match other { Option::None => true, Option::Some(_) => false },
            Option::Some(a) => match other { Option::Some(b) => SaEq::sa_eq(a, b), Option::None => false },
        }
    }
}
impl<T: SaEq, E: SaEq> SaEq for Result<T, E> {
    fn sa_eq(&self, other: &Result<T, E>) -> bool {
        match self {
            Result::Ok(a) => match other { Result::Ok(b) => SaEq::sa_eq(a, b), Result::Err(_) => false },
            Result::Err(a) => match other { Result::Err(b) => SaEq::sa_eq(a, b), Result::Ok(_) => false },
        }
    }
}
impl<T: SaEq + ?Sized> SaEq for &T {
    fn sa_eq(&self, other: &&T) -> bool { SaEq::sa_eq(*self, *other) }
}
"#;

const STANDALONE_EQ_ALLOC_SRC: &str = r#"
impl SaEq for String {
    fn sa_eq(&self, other: &String) -> bool {
        let l = self.len();
        if l != other.len() { return false; }
        sa_byte_eq(self.as_ptr(), other.as_ptr(), l)
    }
}
impl SaStrEq for &String {
    fn sa_str_eq(&self, other: &str) -> bool { SaStrEq::sa_str_eq(*self, other) }
}
impl SaStrEq for String {
    fn sa_str_eq(&self, other: &str) -> bool {
        let l = self.len();
        if l != sa_str_len(other) { return false; }
        sa_byte_eq(self.as_ptr(), sa_str_ptr(other), l)
    }
}
impl<T: SaEq> SaEq for Box<T> {
    fn sa_eq(&self, other: &Box<T>) -> bool {
        SaEq::sa_eq(self.as_ref(), other.as_ref())
    }
}
impl<T: SaEq> SaEq for Vec<T> {
    fn sa_eq(&self, other: &Vec<T>) -> bool {
        if self.len() != other.len() { return false; }
        let mut i: usize = 0;
        while i < self.len() {
            let a = unsafe { &*(sa_ptr_add(self.ptr, i) as *const T) };
            let b = unsafe { &*(sa_ptr_add(other.ptr, i) as *const T) };
            if !SaEq::sa_eq(a, b) { return false; }
            i += 1;
        }
        true
    }
}
"#;

fn emit_standalone_fmt(out: &mut String, need_display: bool, need_debug: bool, need_hex: bool) {
    if need_display || need_debug {
        out.push_str(STANDALONE_FMT_NUM_SRC);
    }
    if need_display {
        out.push_str(STANDALONE_FMT_DISPLAY_SRC);
    }
    if need_debug {
        out.push_str(STANDALONE_FMT_DEBUG_SRC);
    }
    if need_hex {
        out.push_str(STANDALONE_FMT_HEX_SRC);
    }
}

const STANDALONE_FMT_NUM_SRC: &str = r#"
pub fn sa_push_u64(mut v: u64, out: &mut String) {
    if v == 0 {
        out.push('0');
        return;
    }
    let mut digits = [0u8; 20];
    let mut n: usize = 0;
    while v > 0 {
        digits[n] = b'0' + (v % 10) as u8;
        v /= 10;
        n += 1;
    }
    while n > 0 {
        n -= 1;
        out.buf.push(digits[n]);
    }
}
pub fn sa_push_i64(v: i64, out: &mut String) {
    if v < 0 {
        out.push('-');
        let mag = if v == -9223372036854775807i64 - 1 {
            9223372036854775808u64
        } else {
            (-v) as u64
        };
        sa_push_u64(mag, out);
    } else {
        sa_push_u64(v as u64, out);
    }
}
"#;

const STANDALONE_FMT_DISPLAY_SRC: &str = r#"
pub trait SaFmt {
    fn sa_fmt_display(&self, out: &mut String);
}
impl SaFmt for bool { fn sa_fmt_display(&self, out: &mut String) { out.push_str(if *self { "true" } else { "false" }); } }
impl SaFmt for char { fn sa_fmt_display(&self, out: &mut String) { out.push(*self); } }
impl SaFmt for str { fn sa_fmt_display(&self, out: &mut String) { out.push_str(self); } }
impl SaFmt for String { fn sa_fmt_display(&self, out: &mut String) { out.push_str(self.as_str()); } }
impl SaFmt for i8 { fn sa_fmt_display(&self, out: &mut String) { sa_push_i64(*self as i64, out); } }
impl SaFmt for i16 { fn sa_fmt_display(&self, out: &mut String) { sa_push_i64(*self as i64, out); } }
impl SaFmt for i32 { fn sa_fmt_display(&self, out: &mut String) { sa_push_i64(*self as i64, out); } }
impl SaFmt for i64 { fn sa_fmt_display(&self, out: &mut String) { sa_push_i64(*self, out); } }
impl SaFmt for isize { fn sa_fmt_display(&self, out: &mut String) { sa_push_i64(*self as i64, out); } }
impl SaFmt for u8 { fn sa_fmt_display(&self, out: &mut String) { sa_push_u64(*self as u64, out); } }
impl SaFmt for u16 { fn sa_fmt_display(&self, out: &mut String) { sa_push_u64(*self as u64, out); } }
impl SaFmt for u32 { fn sa_fmt_display(&self, out: &mut String) { sa_push_u64(*self as u64, out); } }
impl SaFmt for u64 { fn sa_fmt_display(&self, out: &mut String) { sa_push_u64(*self, out); } }
impl SaFmt for usize { fn sa_fmt_display(&self, out: &mut String) { sa_push_u64(*self as u64, out); } }
impl<T: SaFmt> SaFmt for Box<T> { fn sa_fmt_display(&self, out: &mut String) { SaFmt::sa_fmt_display(self.as_ref(), out); } }
impl<T: SaFmt + ?Sized> SaFmt for &T { fn sa_fmt_display(&self, out: &mut String) { SaFmt::sa_fmt_display(*self, out); } }
"#;

const STANDALONE_FMT_DEBUG_SRC: &str = r#"
pub trait SaDebug {
    fn sa_fmt_debug(&self, out: &mut String);
}
impl SaDebug for bool { fn sa_fmt_debug(&self, out: &mut String) { out.push_str(if *self { "true" } else { "false" }); } }
impl SaDebug for char { fn sa_fmt_debug(&self, out: &mut String) { out.push('\''); out.push(*self); out.push('\''); } }
impl SaDebug for &str { fn sa_fmt_debug(&self, out: &mut String) { out.push('"'); out.push_str(*self); out.push('"'); } }
impl SaDebug for String { fn sa_fmt_debug(&self, out: &mut String) { out.push('"'); out.push_str(self.as_str()); out.push('"'); } }
impl SaDebug for i8 { fn sa_fmt_debug(&self, out: &mut String) { sa_push_i64(*self as i64, out); } }
impl SaDebug for i16 { fn sa_fmt_debug(&self, out: &mut String) { sa_push_i64(*self as i64, out); } }
impl SaDebug for i32 { fn sa_fmt_debug(&self, out: &mut String) { sa_push_i64(*self as i64, out); } }
impl SaDebug for i64 { fn sa_fmt_debug(&self, out: &mut String) { sa_push_i64(*self, out); } }
impl SaDebug for isize { fn sa_fmt_debug(&self, out: &mut String) { sa_push_i64(*self as i64, out); } }
impl SaDebug for u8 { fn sa_fmt_debug(&self, out: &mut String) { sa_push_u64(*self as u64, out); } }
impl SaDebug for u16 { fn sa_fmt_debug(&self, out: &mut String) { sa_push_u64(*self as u64, out); } }
impl SaDebug for u32 { fn sa_fmt_debug(&self, out: &mut String) { sa_push_u64(*self as u64, out); } }
impl SaDebug for u64 { fn sa_fmt_debug(&self, out: &mut String) { sa_push_u64(*self, out); } }
impl SaDebug for usize { fn sa_fmt_debug(&self, out: &mut String) { sa_push_u64(*self as u64, out); } }
impl<T: SaDebug> SaDebug for Box<T> { fn sa_fmt_debug(&self, out: &mut String) { SaDebug::sa_fmt_debug(self.as_ref(), out); } }
impl<T: SaDebug> SaDebug for Vec<T> {
    fn sa_fmt_debug(&self, out: &mut String) {
        out.push('[');
        let mut i: usize = 0;
        while i < self.len() {
            if i > 0 { out.push_str(", "); }
            let elem = unsafe { &*(sa_ptr_add(self.ptr, i) as *const T) };
            SaDebug::sa_fmt_debug(elem, out);
            i += 1;
        }
        out.push(']');
    }
}
impl<T: SaDebug> SaDebug for Option<T> {
    fn sa_fmt_debug(&self, out: &mut String) {
        match self {
            Option::None => out.push_str("None"),
            Option::Some(v) => { out.push_str("Some("); SaDebug::sa_fmt_debug(v, out); out.push(')'); }
        }
    }
}
impl<T: SaDebug, E: SaDebug> SaDebug for Result<T, E> {
    fn sa_fmt_debug(&self, out: &mut String) {
        match self {
            Result::Ok(v) => { out.push_str("Ok("); SaDebug::sa_fmt_debug(v, out); out.push(')'); }
            Result::Err(e) => { out.push_str("Err("); SaDebug::sa_fmt_debug(e, out); out.push(')'); }
        }
    }
}
impl<T: SaDebug> SaDebug for &T { fn sa_fmt_debug(&self, out: &mut String) { SaDebug::sa_fmt_debug(*self, out); } }
"#;

const STANDALONE_INT_SRC: &str = r#"
fn sa_wrapping_add_u64(a: u64, b: u64) -> u64 {
    let lo = (a & 0xffff_ffffu64) + (b & 0xffff_ffffu64);
    let hi = ((a >> 32) + (b >> 32) + (lo >> 32)) & 0xffff_ffffu64;
    (hi << 32) | (lo & 0xffff_ffffu64)
}
fn sa_wrapping_sub_u64(a: u64, b: u64) -> u64 {
    sa_wrapping_add_u64(a, sa_wrapping_add_u64(!b, 1u64))
}
fn sa_wrapping_mul_u64(a: u64, b: u64) -> u64 {
    let a_lo = a & 0xffff_ffffu64;
    let a_hi = a >> 32;
    let b_lo = b & 0xffff_ffffu64;
    let b_hi = b >> 32;
    let lo = a_lo * b_lo;
    let mid1 = (a_lo * b_hi) & 0xffff_ffffu64;
    let mid2 = (a_hi * b_lo) & 0xffff_ffffu64;
    let hi = ((lo >> 32) + mid1 + mid2) & 0xffff_ffffu64;
    (hi << 32) | (lo & 0xffff_ffffu64)
}
pub trait SaInt {
    fn wrapping_add(self, rhs: Self) -> Self;
    fn wrapping_sub(self, rhs: Self) -> Self;
    fn wrapping_mul(self, rhs: Self) -> Self;
}
impl SaInt for u8 {
    fn wrapping_add(self, rhs: Self) -> Self { ((self as u64) + (rhs as u64)) as u8 }
    fn wrapping_sub(self, rhs: Self) -> Self { ((self as u64) + 0x100u64 - (rhs as u64)) as u8 }
    fn wrapping_mul(self, rhs: Self) -> Self { ((self as u64) * (rhs as u64)) as u8 }
}
impl SaInt for u16 {
    fn wrapping_add(self, rhs: Self) -> Self { ((self as u64) + (rhs as u64)) as u16 }
    fn wrapping_sub(self, rhs: Self) -> Self { ((self as u64) + 0x1_0000u64 - (rhs as u64)) as u16 }
    fn wrapping_mul(self, rhs: Self) -> Self { ((self as u64) * (rhs as u64)) as u16 }
}
impl SaInt for u32 {
    fn wrapping_add(self, rhs: Self) -> Self { ((self as u64) + (rhs as u64)) as u32 }
    fn wrapping_sub(self, rhs: Self) -> Self { ((self as u64) + 0x1_0000_0000u64 - (rhs as u64)) as u32 }
    fn wrapping_mul(self, rhs: Self) -> Self { ((self as u64) * (rhs as u64)) as u32 }
}
impl SaInt for u64 {
    fn wrapping_add(self, rhs: Self) -> Self { sa_wrapping_add_u64(self, rhs) }
    fn wrapping_sub(self, rhs: Self) -> Self { sa_wrapping_sub_u64(self, rhs) }
    fn wrapping_mul(self, rhs: Self) -> Self { sa_wrapping_mul_u64(self, rhs) }
}
impl SaInt for usize {
    fn wrapping_add(self, rhs: Self) -> Self { sa_wrapping_add_u64(self as u64, rhs as u64) as usize }
    fn wrapping_sub(self, rhs: Self) -> Self { sa_wrapping_sub_u64(self as u64, rhs as u64) as usize }
    fn wrapping_mul(self, rhs: Self) -> Self { sa_wrapping_mul_u64(self as u64, rhs as u64) as usize }
}
impl SaInt for i8 {
    fn wrapping_add(self, rhs: Self) -> Self { ((self as u8 as u64) + (rhs as u8 as u64)) as u8 as i8 }
    fn wrapping_sub(self, rhs: Self) -> Self { ((self as u8 as u64) + 0x100u64 - (rhs as u8 as u64)) as u8 as i8 }
    fn wrapping_mul(self, rhs: Self) -> Self { ((self as u8 as u64) * (rhs as u8 as u64)) as u8 as i8 }
}
impl SaInt for i16 {
    fn wrapping_add(self, rhs: Self) -> Self { ((self as u16 as u64) + (rhs as u16 as u64)) as u16 as i16 }
    fn wrapping_sub(self, rhs: Self) -> Self { ((self as u16 as u64) + 0x1_0000u64 - (rhs as u16 as u64)) as u16 as i16 }
    fn wrapping_mul(self, rhs: Self) -> Self { ((self as u16 as u64) * (rhs as u16 as u64)) as u16 as i16 }
}
impl SaInt for i32 {
    fn wrapping_add(self, rhs: Self) -> Self { ((self as u32 as u64) + (rhs as u32 as u64)) as u32 as i32 }
    fn wrapping_sub(self, rhs: Self) -> Self { ((self as u32 as u64) + 0x1_0000_0000u64 - (rhs as u32 as u64)) as u32 as i32 }
    fn wrapping_mul(self, rhs: Self) -> Self { ((self as u32 as u64) * (rhs as u32 as u64)) as u32 as i32 }
}
impl SaInt for i64 {
    fn wrapping_add(self, rhs: Self) -> Self { sa_wrapping_add_u64(self as u64, rhs as u64) as i64 }
    fn wrapping_sub(self, rhs: Self) -> Self { sa_wrapping_sub_u64(self as u64, rhs as u64) as i64 }
    fn wrapping_mul(self, rhs: Self) -> Self { sa_wrapping_mul_u64(self as u64, rhs as u64) as i64 }
}
impl SaInt for isize {
    fn wrapping_add(self, rhs: Self) -> Self { sa_wrapping_add_u64(self as usize as u64, rhs as usize as u64) as usize as isize }
    fn wrapping_sub(self, rhs: Self) -> Self { sa_wrapping_sub_u64(self as usize as u64, rhs as usize as u64) as usize as isize }
    fn wrapping_mul(self, rhs: Self) -> Self { sa_wrapping_mul_u64(self as usize as u64, rhs as usize as u64) as usize as isize }
}
"#;

const STANDALONE_FMT_HEX_SRC: &str = r#"
pub fn sa_push_hex_fmt(mut v: u64, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) {
    let alpha = if upper { b'A' } else { b'a' };
    let mut digits = [0u8; 16];
    let mut n: usize = 0;
    if v == 0 {
        digits[0] = b'0';
        n = 1;
    } else {
        while v > 0 {
            let d = (v & 0xf) as u8;
            digits[n] = if d < 10 { b'0' + d } else { alpha + (d - 10) };
            v >>= 4;
            n += 1;
        }
    }
    let plen: usize = if alt { 2 } else { 0 };
    let pad: usize = if width > plen + n { width - plen - n } else { 0 };
    if !zero {
        let mut p: usize = 0;
        while p < pad {
            out.buf.push(b' ');
            p += 1;
        }
    }
    if alt {
        out.buf.push(b'0');
        out.buf.push(if upper { b'X' } else { b'x' });
    }
    if zero {
        let mut p: usize = 0;
        while p < pad {
            out.buf.push(b'0');
            p += 1;
        }
    }
    while n > 0 {
        n -= 1;
        out.buf.push(digits[n]);
    }
}
pub fn sa_push_hex(v: u64, upper: bool, out: &mut String) {
    sa_push_hex_fmt(v, upper, false, false, 0, out);
}
pub trait SaHex {
    fn sa_fmt_hex(&self, out: &mut String);
    fn sa_fmt_upper_hex(&self, out: &mut String);
    fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String);
}
impl SaHex for i8 { fn sa_fmt_hex(&self, out: &mut String) { sa_push_hex(*self as u8 as u64, false, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { sa_push_hex(*self as u8 as u64, true, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { sa_push_hex_fmt(*self as u8 as u64, upper, alt, zero, width, out); } }
impl SaHex for i16 { fn sa_fmt_hex(&self, out: &mut String) { sa_push_hex(*self as u16 as u64, false, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { sa_push_hex(*self as u16 as u64, true, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { sa_push_hex_fmt(*self as u16 as u64, upper, alt, zero, width, out); } }
impl SaHex for i32 { fn sa_fmt_hex(&self, out: &mut String) { sa_push_hex(*self as u32 as u64, false, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { sa_push_hex(*self as u32 as u64, true, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { sa_push_hex_fmt(*self as u32 as u64, upper, alt, zero, width, out); } }
impl SaHex for i64 { fn sa_fmt_hex(&self, out: &mut String) { sa_push_hex(*self as u64, false, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { sa_push_hex(*self as u64, true, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { sa_push_hex_fmt(*self as u64, upper, alt, zero, width, out); } }
impl SaHex for isize { fn sa_fmt_hex(&self, out: &mut String) { sa_push_hex(*self as usize as u64, false, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { sa_push_hex(*self as usize as u64, true, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { sa_push_hex_fmt(*self as usize as u64, upper, alt, zero, width, out); } }
impl SaHex for u8 { fn sa_fmt_hex(&self, out: &mut String) { sa_push_hex(*self as u64, false, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { sa_push_hex(*self as u64, true, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { sa_push_hex_fmt(*self as u64, upper, alt, zero, width, out); } }
impl SaHex for u16 { fn sa_fmt_hex(&self, out: &mut String) { sa_push_hex(*self as u64, false, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { sa_push_hex(*self as u64, true, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { sa_push_hex_fmt(*self as u64, upper, alt, zero, width, out); } }
impl SaHex for u32 { fn sa_fmt_hex(&self, out: &mut String) { sa_push_hex(*self as u64, false, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { sa_push_hex(*self as u64, true, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { sa_push_hex_fmt(*self as u64, upper, alt, zero, width, out); } }
impl SaHex for u64 { fn sa_fmt_hex(&self, out: &mut String) { sa_push_hex(*self, false, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { sa_push_hex(*self, true, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { sa_push_hex_fmt(*self, upper, alt, zero, width, out); } }
impl SaHex for usize { fn sa_fmt_hex(&self, out: &mut String) { sa_push_hex(*self as u64, false, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { sa_push_hex(*self as u64, true, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { sa_push_hex_fmt(*self as u64, upper, alt, zero, width, out); } }
impl<T: SaHex> SaHex for &T { fn sa_fmt_hex(&self, out: &mut String) { SaHex::sa_fmt_hex(*self, out); } fn sa_fmt_upper_hex(&self, out: &mut String) { SaHex::sa_fmt_upper_hex(*self, out); } fn sa_fmt_hex_with(&self, upper: bool, alt: bool, zero: bool, width: usize, out: &mut String) { SaHex::sa_fmt_hex_with(*self, upper, alt, zero, width, out); } }
"#;

fn resolve_relative_path(base_file: &str, rel: &str) -> String {
    if rel.starts_with('/') {
        return rel.to_string();
    }
    match base_file.rsplit_once('/') {
        Some((dir, _)) => format!("{dir}/{rel}"),
        None => rel.to_string(),
    }
}

fn byte_string_literal(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() + 3);
    out.push_str("b\"");
    for &b in bytes {
        match b {
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(b as char),
            _ => {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                out.push_str("\\x");
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0xf) as usize] as char);
            }
        }
    }
    out.push('"');
    out
}

fn expand_fmt_call(helper: &str, source: &str, file: &File, parts: &[(usize, usize)], newline: bool) -> Option<String> {
    let FmtArgs {
        bindings,
        template: tpl,
        args,
    } = expand_fmt_args(source, file, parts, newline)?;
    let call = if args.is_empty() {
        format!("{helper}({})", string_literal(&tpl))
    } else {
        format!("{helper}({}, {})", string_literal(&tpl), args.join(", "))
    };
    if bindings.is_empty() {
        Some(call)
    } else {
        let mut block = String::from("{ ");
        for (var, val) in bindings {
            block.push_str(&format!("let {var} = {val}; "));
        }
        block.push_str(&call);
        block.push_str(" }");
        Some(block)
    }
}

struct FmtArgs {
    bindings: Vec<(String, String)>,
    template: String,
    args: Vec<String>,
}

fn resolve_env_value(key: &str, menv: &MacroEnv<'_>) -> Option<String> {
    if let Some(val) = menv.env.and_then(|e| e.get(key)) {
        return Some(val.clone());
    }
    if let Ok(val) = std::env::var(key) {
        return Some(val);
    }
    if key == "CARGO_PKG_VERSION" {
        return Some("0.1.0".to_string());
    }
    None
}

fn read_macro_file(path: &str, rel: &str, menv: &MacroEnv<'_>) -> Option<Vec<u8>> {
    let resolved = resolve_relative_path(path, rel);
    if let Some(read) = menv.read_file {
        return read(&resolved);
    }
    std::fs::read(&resolved).ok()
}

fn eval_str_expr(source: &str, file: &File, a: usize, b: usize, path: &str, menv: &MacroEnv<'_>) -> Option<String> {
    if a >= b {
        return None;
    }
    let kinds = &file.tokens.kind;
    if b == a + 1 && matches!(kinds[a], T::Str | T::RawStr) {
        return unescape(slice_text(source, file, a, b));
    }
    let bang = (a..b).find(|&t| kinds[t] == T::Bang)?;
    if bang + 1 >= b || !kinds[bang + 1].is_open() {
        return None;
    }
    let open = bang + 1;
    let close = matching_close(kinds, open, b)?;
    if close + 1 != b {
        return None;
    }
    let mname = macro_name(source, file, a, bang);
    match mname.as_str() {
        "concat" => eval_concat_tokens_env(source, file, open + 1, close, path, menv),
        "env" => {
            let parts = split_top_level(kinds, open + 1, close, T::Comma);
            let first = parts.first().copied()?;
            let key = eval_str_expr(source, file, first.0, first.1, path, menv)?;
            resolve_env_value(&key, menv)
        }
        "stringify" => {
            let s = file.tokens.end[open] as usize;
            let e = file.tokens.start[close] as usize;
            if s <= e && e <= source.len() {
                Some(source[s..e].trim().to_string())
            } else {
                None
            }
        }
        "file" => Some(path.to_string()),
        "module_path" => Some(String::new()),
        "line" => {
            let span_start = file.tokens.start[a] as usize;
            let line = source[..span_start].bytes().filter(|&byte| byte == b'\n').count() + 1;
            Some(line.to_string())
        }
        "column" => {
            let span_start = file.tokens.start[a] as usize;
            let col = match source[..span_start].rfind('\n') {
                Some(pos) => source[pos + 1..span_start].chars().count() + 1,
                None => source[..span_start].chars().count() + 1,
            };
            Some(col.to_string())
        }
        _ => None,
    }
}

fn eval_concat_tokens(source: &str, file: &File, tok_start: usize, tok_end: usize) -> Option<String> {
    eval_concat_tokens_env(source, file, tok_start, tok_end, "", &MacroEnv::default())
}

fn eval_concat_tokens_env(source: &str, file: &File, tok_start: usize, tok_end: usize, path: &str, menv: &MacroEnv<'_>) -> Option<String> {
    let kinds = &file.tokens.kind;
    let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
    let mut joined = String::new();
    for (a, b) in parts {
        if a >= b {
            continue;
        }
        let piece = if b == a + 1 {
            concat_piece(kinds[a], slice_text(source, file, a, b), false)?
        } else if b == a + 2 && kinds[a] == T::Minus && matches!(kinds[a + 1], T::Int | T::Float) {
            concat_piece(kinds[a + 1], slice_text(source, file, a + 1, b), true)?
        } else {
            eval_str_expr(source, file, a, b, path, menv)?
        };
        joined.push_str(&piece);
    }
    Some(joined)
}

fn expand_include(source: &str, file: &File, tok_start: usize, tok_end: usize, path: &str, menv: &MacroEnv<'_>) -> Option<String> {
    let kinds = &file.tokens.kind;
    let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
    let first = parts.first().copied()?;
    let rel = eval_str_expr(source, file, first.0, first.1, path, menv)?;
    let bytes = read_macro_file(path, &rel, menv)?;
    String::from_utf8(bytes).ok()
}

fn expand_bitflags(source: &str, file: &File, lo: usize, hi: usize, cfg: Option<&[(String, Option<String>)]>) -> Option<String> {
    let kinds = &file.tokens.kind;
    let mut i = lo;
    let mut out = String::new();
    let mut count = 0usize;
    while i < hi {
        let attrs_start = i;
        while i < hi && kinds[i] == T::Pound {
            i += 1;
            if i < hi && kinds[i] == T::OpenBracket {
                let c = matching_close(kinds, i, hi)?;
                i = c + 1;
            }
        }
        let attrs_txt = if i > attrs_start {
            slice_text(source, file, attrs_start, i)
        } else {
            ""
        };
        let vis_start = i;
        if i < hi && kinds[i] == T::KwPub {
            i += 1;
            if i < hi && kinds[i] == T::OpenParen {
                let c = matching_close(kinds, i, hi)?;
                i = c + 1;
            }
        }
        let vis_txt = if i > vis_start {
            slice_text(source, file, vis_start, i)
        } else {
            ""
        };
        if i >= hi || kinds[i] != T::KwStruct {
            return None;
        }
        i += 1;
        if i >= hi || !kinds[i].is_ident_like() {
            return None;
        }
        let name = slice_text(source, file, i, i + 1);
        i += 1;
        if i >= hi || kinds[i] != T::Colon {
            return None;
        }
        i += 1;
        let ty_start = i;
        while i < hi && kinds[i] != T::OpenBrace {
            i += 1;
        }
        if i >= hi || ty_start >= i {
            return None;
        }
        let repr_ty = slice_text(source, file, ty_start, i).trim();
        let body_close = matching_close(kinds, i, hi)?;
        let mut consts: Vec<(String, String, String)> = Vec::new();
        let mut ci = i + 1;
        while ci < body_close {
            let ca_start = ci;
            let mut enabled = true;
            while ci < body_close && kinds[ci] == T::Pound {
                ci += 1;
                if ci < body_close && kinds[ci] == T::OpenBracket {
                    let c = matching_close(kinds, ci, body_close)?;
                    if let Some(cfg) = cfg
                        && ci + 3 < c
                        && slice_text(source, file, ci + 1, ci + 2) == "cfg"
                        && kinds[ci + 2] == T::OpenParen
                        && eval_cfg_tokens(source, file, ci + 3, c - 1, cfg) == Some(false)
                    {
                        enabled = false;
                    }
                    ci = c + 1;
                }
            }
            let ca_txt = if ci > ca_start {
                slice_text(source, file, ca_start, ci).to_string()
            } else {
                String::new()
            };
            if ci >= body_close {
                break;
            }
            if kinds[ci] != T::KwConst {
                return None;
            }
            ci += 1;
            if ci >= body_close || !kinds[ci].is_ident_like() {
                return None;
            }
            let cname = slice_text(source, file, ci, ci + 1).to_string();
            ci += 1;
            if ci >= body_close || kinds[ci] != T::Eq {
                return None;
            }
            ci += 1;
            let val_start = ci;
            let mut depth = 0usize;
            while ci < body_close {
                if kinds[ci].is_open() {
                    depth += 1;
                } else if kinds[ci].is_close() {
                    depth = depth.saturating_sub(1);
                } else if depth == 0 && kinds[ci] == T::Semi {
                    break;
                }
                ci += 1;
            }
            if ci >= body_close || val_start >= ci {
                return None;
            }
            if enabled {
                let val_txt = slice_text(source, file, val_start, ci).trim().to_string();
                consts.push((ca_txt, cname, val_txt));
            }
            ci += 1;
        }
        let all_expr = if consts.is_empty() {
            "0".to_string()
        } else {
            consts
                .iter()
                .map(|(_, cn, _)| format!("Self::{cn}.0"))
                .collect::<Vec<_>>()
                .join(" | ")
        };
        if !attrs_txt.is_empty() {
            out.push_str(attrs_txt);
            out.push('\n');
        }
        out.push_str(
            "#[repr(transparent)]
",
        );
        if !vis_txt.is_empty() {
            out.push_str(vis_txt);
            out.push(' ');
        }
        out.push_str(&format!(
            "struct {name}({repr_ty});
impl {name} {{
"
        ));
        for (ca, cn, cv) in &consts {
            if !ca.is_empty() {
                out.push_str(ca);
                out.push('\n');
            }
            out.push_str(&format!(
                "    pub const {cn}: Self = Self({cv});
"
            ));
        }
        out.push_str(&format!(
            "    pub const fn empty() -> Self {{ Self(0) }}
             pub const fn all() -> Self {{ Self({all_expr}) }}
             pub const fn bits(&self) -> {repr_ty} {{ self.0 }}
             pub const fn from_bits(bits: {repr_ty}) -> core::option::Option<Self> {{ if (bits & !Self::all().0) == 0 {{ core::option::Option::Some(Self(bits)) }} else {{ core::option::Option::None }} }}
             pub const fn from_bits_truncate(bits: {repr_ty}) -> Self {{ Self(bits & Self::all().0) }}
             pub const fn from_bits_retain(bits: {repr_ty}) -> Self {{ Self(bits) }}
             pub const fn is_empty(&self) -> bool {{ self.0 == 0 }}
             pub const fn is_all(&self) -> bool {{ (self.0 & Self::all().0) == Self::all().0 }}
             pub const fn contains(&self, other: Self) -> bool {{ (self.0 & other.0) == other.0 }}
             pub const fn intersects(&self, other: Self) -> bool {{ (self.0 & other.0) != 0 }}
             pub fn insert(&mut self, other: Self) {{ self.0 |= other.0; }}
             pub fn remove(&mut self, other: Self) {{ self.0 &= !other.0; }}
             pub fn toggle(&mut self, other: Self) {{ self.0 ^= other.0; }}
             pub fn set(&mut self, other: Self, value: bool) {{ if value {{ self.0 |= other.0; }} else {{ self.0 &= !other.0; }} }}
             pub const fn union(self, other: Self) -> Self {{ Self(self.0 | other.0) }}
             pub const fn intersection(self, other: Self) -> Self {{ Self(self.0 & other.0) }}
             pub const fn difference(self, other: Self) -> Self {{ Self(self.0 & !other.0) }}
             pub const fn symmetric_difference(self, other: Self) -> Self {{ Self(self.0 ^ other.0) }}
             pub const fn complement(self) -> Self {{ Self(!self.0 & Self::all().0) }}
             }}
             impl core::ops::BitOr for {name} {{ type Output = Self; fn bitor(self, rhs: Self) -> Self {{ Self(self.0 | rhs.0) }} }}
             impl core::ops::BitOrAssign for {name} {{ fn bitor_assign(&mut self, rhs: Self) {{ self.0 |= rhs.0; }} }}
             impl core::ops::BitAnd for {name} {{ type Output = Self; fn bitand(self, rhs: Self) -> Self {{ Self(self.0 & rhs.0) }} }}
             impl core::ops::BitAndAssign for {name} {{ fn bitand_assign(&mut self, rhs: Self) {{ self.0 &= rhs.0; }} }}
             impl core::ops::BitXor for {name} {{ type Output = Self; fn bitxor(self, rhs: Self) -> Self {{ Self(self.0 ^ rhs.0) }} }}
             impl core::ops::BitXorAssign for {name} {{ fn bitxor_assign(&mut self, rhs: Self) {{ self.0 ^= rhs.0; }} }}
             impl core::ops::Sub for {name} {{ type Output = Self; fn sub(self, rhs: Self) -> Self {{ Self(self.0 & !rhs.0) }} }}
             impl core::ops::SubAssign for {name} {{ fn sub_assign(&mut self, rhs: Self) {{ self.0 &= !rhs.0; }} }}
             impl core::ops::Not for {name} {{ type Output = Self; fn not(self) -> Self {{ Self(!self.0 & Self::all().0) }} }}
"
        ));
        count += 1;
        i = body_close + 1;
    }
    (count > 0).then_some(out)
}

fn expand_json_macro(source: &str, file: &File, lo: usize, hi: usize) -> Option<String> {
    if lo >= hi {
        return None;
    }
    let kinds = &file.tokens.kind;
    if hi == lo + 1 {
        let txt = slice_text(source, file, lo, hi);
        if txt == "null" {
            return Some("serde_json::Value::Null".to_string());
        }
        if kinds[lo] == T::KwTrue {
            return Some("serde_json::Value::Bool(true)".to_string());
        }
        if kinds[lo] == T::KwFalse {
            return Some("serde_json::Value::Bool(false)".to_string());
        }
        if matches!(kinds[lo], T::Str | T::RawStr) {
            return Some(format!("serde_json::Value::String(String::from({txt}))"));
        }
    }
    if kinds[lo] == T::OpenBracket
        && let Some(close) = matching_close(kinds, lo, hi)
        && close + 1 == hi
    {
        let elems = split_top_level(kinds, lo + 1, close, T::Comma);
        let mut out = String::from("{ let mut __nr_ja = Vec::new();");
        for (a, b) in elems {
            if a >= b {
                continue;
            }
            let ev = expand_json_macro(source, file, a, b)?;
            out.push_str(&format!(" __nr_ja.push({ev});"));
        }
        out.push_str(" serde_json::Value::Array(__nr_ja) }");
        return Some(out);
    }
    if kinds[lo] == T::OpenBrace
        && let Some(close) = matching_close(kinds, lo, hi)
        && close + 1 == hi
    {
        let entries = split_top_level(kinds, lo + 1, close, T::Comma);
        let mut out = String::from("{ let mut __nr_jm = serde_json::Map::new();");
        for (a, b) in entries {
            if a >= b {
                continue;
            }
            let mut colon = None;
            let mut depth = 0usize;
            for (t, &k) in kinds.iter().enumerate().take(b).skip(a) {
                if k.is_open() {
                    depth += 1;
                } else if k.is_close() {
                    depth = depth.saturating_sub(1);
                } else if depth == 0 && k == T::Colon {
                    colon = Some(t);
                    break;
                }
            }
            let colon = colon?;
            let key_txt = slice_text(source, file, a, colon);
            let val_expr = expand_json_macro(source, file, colon + 1, b)?;
            out.push_str(&format!(" __nr_jm.insert(String::from({key_txt}), {val_expr});"));
        }
        out.push_str(" serde_json::Value::Object(__nr_jm) }");
        return Some(out);
    }
    let expr = slice_text(source, file, lo, hi);
    if expr.is_empty() {
        return None;
    }
    Some(format!("serde_json::to_value(&({expr})).unwrap()"))
}

fn expand_fmt_args(source: &str, file: &File, parts: &[(usize, usize)], newline: bool) -> Option<FmtArgs> {
    let &(t0, t1) = parts.first()?;
    let template = if t1 == t0 + 1 && matches!(file.tokens.kind[t0], T::Str | T::RawStr) {
        unescape(slice_text(source, file, t0, t1))?
    } else if t1 > t0 + 3
        && file.tokens.kind[t0].is_ident_like()
        && slice_text(source, file, t0, t0 + 1) == "concat"
        && file.tokens.kind[t0 + 1] == T::Bang
        && file.tokens.kind[t0 + 2].is_open()
        && let Some(close) = matching_close(&file.tokens.kind, t0 + 2, t1)
        && close + 1 == t1
    {
        eval_concat_tokens(source, file, t0 + 3, close)?
    } else {
        return None;
    };
    let pieces = parse_template(&template)?;
    let mut positional: Vec<String> = Vec::new();
    let mut named: Vec<(String, String)> = Vec::new();
    for &(a, b) in &parts[1..] {
        if a >= b {
            continue;
        }
        if b > a + 1
            && file.tokens.kind[a].is_ident_like()
            && file.tokens.kind[a + 1] == T::Eq
            && !(b > a + 2 && file.tokens.kind[a + 2] == T::Eq)
        {
            let key = slice_text(source, file, a, a + 1).to_string();
            let val = slice_text(source, file, a + 2, b).to_string();
            named.push((key, val));
        } else {
            if !named.is_empty() {
                return None;
            }
            positional.push(slice_text(source, file, a, b).to_string());
        }
    }
    let total = positional.len() + named.len();
    let mut use_count = vec![0usize; total];
    let mut next_pos = 0usize;
    let placeholder_count = pieces.iter().filter(|p| matches!(p, Piece::Argument(_, _))).count();
    let count_ref = |r: &ArgRef, next_pos: &mut usize, use_count: &mut [usize]| -> Option<()> {
        match r {
            ArgRef::Next => {
                if *next_pos >= positional.len() {
                    return None;
                }
                use_count[*next_pos] += 1;
                *next_pos += 1;
            }
            ArgRef::Index(idx) => {
                if *idx >= positional.len() {
                    return None;
                }
                use_count[*idx] += 1;
            }
            ArgRef::Name(name) => {
                if let Some(pos) = named.iter().position(|(k, _)| k == name) {
                    use_count[positional.len() + pos] += 1;
                }
            }
        }
        Some(())
    };
    for piece in &pieces {
        if let Piece::Argument(arg_ref, spec) = piece {
            match &spec.precision {
                Count::Star => count_ref(&ArgRef::Next, &mut next_pos, &mut use_count)?,
                Count::Param(r) => count_ref(r, &mut next_pos, &mut use_count)?,
                Count::Is(_) | Count::Implied => {}
            }
            count_ref(arg_ref, &mut next_pos, &mut use_count)?;
            match &spec.width {
                Count::Param(r) => count_ref(r, &mut next_pos, &mut use_count)?,
                Count::Star => return None,
                Count::Is(_) | Count::Implied => {}
            }
        }
    }
    if use_count.contains(&0) {
        return None;
    }
    let mut bindings: Vec<(String, String)> = Vec::new();
    let mut bound_names: Vec<Option<String>> = vec![None; total];
    for (idx, &count) in use_count.iter().enumerate() {
        let expr_str = if idx < positional.len() {
            &positional[idx]
        } else {
            &named[idx - positional.len()].1
        };
        if count > 1 && !is_simple_ident(expr_str) {
            let var = format!("__nr_fa{}", bindings.len());
            bindings.push((var.clone(), format!("&({expr_str})")));
            bound_names[idx] = Some(var);
        }
    }
    let mut normalized = String::new();
    let mut out_args: Vec<String> = Vec::with_capacity(placeholder_count);
    let mut count_args: Vec<String> = Vec::new();
    next_pos = 0;
    let resolve_expr = |r: &ArgRef, next_pos: &mut usize| -> String {
        match r {
            ArgRef::Next => {
                let idx = *next_pos;
                *next_pos += 1;
                if let Some(ref b) = bound_names[idx] {
                    b.clone()
                } else {
                    format!("&({})", positional[idx])
                }
            }
            ArgRef::Index(idx) => {
                if let Some(ref b) = bound_names[*idx] {
                    b.clone()
                } else {
                    format!("&({})", positional[*idx])
                }
            }
            ArgRef::Name(name) => {
                if let Some(pos) = named.iter().position(|(k, _)| k == name) {
                    let uidx = positional.len() + pos;
                    if let Some(ref b) = bound_names[uidx] {
                        b.clone()
                    } else {
                        format!("&({})", named[pos].1)
                    }
                } else {
                    format!("&({name})")
                }
            }
        }
    };
    for piece in pieces {
        match piece {
            Piece::Literal(text) => {
                for ch in text.chars() {
                    if ch == '{' {
                        normalized.push_str("{{");
                    } else if ch == '}' {
                        normalized.push_str("}}");
                    } else {
                        normalized.push(ch);
                    }
                }
            }
            Piece::Argument(arg_ref, spec) => {
                if !matches!(spec.ty.as_str(), "" | "?" | "x?" | "X?" | "x" | "X" | "b" | "o" | "p" | "e" | "E") {
                    return None;
                }
                let prec_text = match &spec.precision {
                    Count::Star => {
                        let e = resolve_expr(&ArgRef::Next, &mut next_pos);
                        let cidx = placeholder_count + count_args.len();
                        count_args.push(e);
                        Some(format!(".{cidx}$"))
                    }
                    Count::Param(r) => {
                        let e = resolve_expr(r, &mut next_pos);
                        let cidx = placeholder_count + count_args.len();
                        count_args.push(e);
                        Some(format!(".{cidx}$"))
                    }
                    Count::Is(p) => Some(format!(".{p}")),
                    Count::Implied => None,
                };
                let val_expr = resolve_expr(&arg_ref, &mut next_pos);
                let width_text = match &spec.width {
                    Count::Param(r) => {
                        let e = resolve_expr(r, &mut next_pos);
                        let cidx = placeholder_count + count_args.len();
                        count_args.push(e);
                        Some(format!("{cidx}$"))
                    }
                    Count::Is(w) => Some(w.clone()),
                    Count::Implied => None,
                    Count::Star => return None,
                };
                let mut spec_out = String::new();
                if let Some(fill) = spec.fill {
                    spec_out.push(fill);
                }
                if let Some(align) = spec.align {
                    spec_out.push(align);
                }
                if let Some(sign) = spec.sign {
                    spec_out.push(sign);
                }
                if spec.alternate {
                    spec_out.push('#');
                }
                if spec.zero {
                    spec_out.push('0');
                }
                if let Some(w) = width_text {
                    spec_out.push_str(&w);
                }
                if let Some(p) = prec_text {
                    spec_out.push_str(&p);
                }
                spec_out.push_str(&spec.ty);
                if spec_out.is_empty() {
                    normalized.push_str("{}");
                } else {
                    normalized.push_str(&format!("{{:{spec_out}}}"));
                }
                out_args.push(val_expr);
            }
        }
    }
    out_args.extend(count_args);
    if newline {
        normalized.push('\n');
    }
    Some(FmtArgs {
        bindings,
        template: normalized,
        args: out_args,
    })
}

fn is_simple_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    (first.is_ascii_alphabetic() || first == '_') && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn eval_cfg_tokens(source: &str, file: &File, start: usize, mut end: usize, cfg: &[(String, Option<String>)]) -> Option<bool> {
    while end > start && file.tokens.kind[end - 1] == T::Comma {
        end -= 1;
    }
    if start >= end {
        return None;
    }
    let name = slice_text(source, file, start, start + 1);
    if start + 1 == end {
        if name == "true" {
            return Some(true);
        }
        if name == "false" {
            return Some(false);
        }
        return Some(cfg.iter().any(|(k, v)| k == name && v.is_none()));
    }
    if start + 3 == end && file.tokens.kind[start + 1] == T::Eq && matches!(file.tokens.kind[start + 2], T::Str | T::RawStr) {
        let val = unescape(slice_text(source, file, start + 2, start + 3))?;
        return Some(cfg.iter().any(|(k, v)| k == name && v.as_deref() == Some(val.as_str())));
    }
    if matches!(name, "all" | "any" | "not") && file.tokens.kind[start + 1] == T::OpenParen {
        let close = matching_close(&file.tokens.kind, start + 1, end)?;
        let parts = split_top_level(&file.tokens.kind, start + 2, close, T::Comma);
        let mut vals = Vec::new();
        for (a, b) in parts {
            if a < b {
                vals.push(eval_cfg_tokens(source, file, a, b, cfg)?);
            }
        }
        return match name {
            "all" => Some(vals.into_iter().all(|v| v)),
            "any" => Some(vals.into_iter().any(|v| v)),
            "not" => Some(!*vals.first()?),
            _ => None,
        };
    }
    None
}

fn find_top_level_fat_arrow(file: &File, start: usize, end: usize) -> Option<usize> {
    let kinds = &file.tokens.kind;
    let mut depth = 0i32;
    let mut i = start;
    while i + 1 < end {
        match kinds[i] {
            T::OpenParen | T::OpenBracket | T::OpenBrace => depth += 1,
            T::CloseParen | T::CloseBracket | T::CloseBrace => depth -= 1,
            T::Eq if depth == 0 && kinds[i + 1] == T::Gt && file.tokens.end[i] == file.tokens.start[i + 1] => {
                return Some(i);
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn expand_asm(source: &str, file: &File, tok_start: usize, tok_end: usize, naked: bool) -> Option<String> {
    let kinds = &file.tokens.kind;
    let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
    let mut templates: Vec<String> = Vec::new();
    let mut options: Vec<String> = Vec::new();
    let mut out_args: Vec<String> = Vec::new();
    let mut reading_templates = true;
    for (a, b) in parts {
        if a >= b {
            continue;
        }
        if reading_templates && b == a + 1 && matches!(kinds[a], T::Str | T::RawStr) {
            let s = unescape(slice_text(source, file, a, b))?;
            templates.push(s);
            continue;
        }
        reading_templates = false;
        let first = slice_text(source, file, a, a + 1);
        if first == "options" && a + 1 < b && kinds[a + 1] == T::OpenParen {
            let close = matching_close(kinds, a + 1, b)?;
            for (oa, ob) in split_top_level(kinds, a + 2, close, T::Comma) {
                if oa < ob {
                    options.push(slice_text(source, file, oa, ob).trim().to_string());
                }
            }
            continue;
        }
        if first == "clobber_abi" && a + 1 < b && kinds[a + 1] == T::OpenParen {
            continue;
        }
        let mut cursor = a;
        let mut op_name = String::new();
        if cursor + 2 < b
            && kinds[cursor + 1] == T::Eq
            && !(kinds[cursor + 2] == T::Gt && file.tokens.end[cursor + 1] == file.tokens.start[cursor + 2])
        {
            op_name = slice_text(source, file, cursor, cursor + 1).to_string();
            cursor += 2;
        }
        if cursor >= b {
            return None;
        }
        let dir = slice_text(source, file, cursor, cursor + 1);
        match dir {
            "in" | "out" | "lateout" | "inout" | "inlateout" => {
                if cursor + 1 >= b || kinds[cursor + 1] != T::OpenParen {
                    return None;
                }
                let close = matching_close(kinds, cursor + 1, b)?;
                let raw_reg = slice_text(source, file, cursor + 2, close).trim();
                let reg = if raw_reg.starts_with('"') || raw_reg.starts_with("r#") || raw_reg.starts_with("r\"") {
                    unescape(raw_reg)?
                } else {
                    raw_reg.to_string()
                };
                let expr_start = close + 1;
                if expr_start >= b {
                    return None;
                }
                match dir {
                    "in" => {
                        let expr_txt = slice_text(source, file, expr_start, b).trim();
                        out_args.push(string_literal(&format!("in:{reg}:{op_name}")));
                        out_args.push(format!("({expr_txt})"));
                    }
                    "out" | "lateout" => {
                        let expr_txt = slice_text(source, file, expr_start, b).trim();
                        if expr_txt == "_" {
                            out_args.push(string_literal(&format!("{dir}_wild:{reg}:{op_name}")));
                        } else {
                            out_args.push(string_literal(&format!("{dir}:{reg}:{op_name}")));
                            out_args.push(expr_txt.to_string());
                        }
                    }
                    "inout" | "inlateout" => {
                        if let Some(arrow) = find_top_level_fat_arrow(file, expr_start, b) {
                            let in_txt = slice_text(source, file, expr_start, arrow).trim();
                            let out_txt = slice_text(source, file, arrow + 2, b).trim();
                            if out_txt == "_" {
                                out_args.push(string_literal(&format!("{dir}_wild:{reg}:{op_name}")));
                                out_args.push(format!("({in_txt})"));
                            } else {
                                out_args.push(string_literal(&format!("{dir}_split:{reg}:{op_name}")));
                                out_args.push(format!("({in_txt})"));
                                out_args.push(out_txt.to_string());
                            }
                        } else {
                            let expr_txt = slice_text(source, file, expr_start, b).trim();
                            out_args.push(string_literal(&format!("{dir}_same:{reg}:{op_name}")));
                            out_args.push(expr_txt.to_string());
                        }
                    }
                    _ => return None,
                }
            }
            "const" => {
                let expr_txt = slice_text(source, file, cursor + 1, b).trim();
                out_args.push(string_literal(&format!("const::{op_name}")));
                out_args.push(format!("({expr_txt})"));
            }
            "sym" => {
                let path_txt = slice_text(source, file, cursor + 1, b).trim();
                out_args.push(string_literal(&format!("sym::{op_name}")));
                out_args.push(path_txt.to_string());
            }
            _ => return None,
        }
    }
    if templates.is_empty() {
        return None;
    }
    let tpl_joined = templates.join(
        "
",
    );
    let opts_joined = options.join(",");
    let intrinsic = if naked { "__nr_naked_asm" } else { "__nr_asm" };
    let mut call = format!("{intrinsic}({}, {}", string_literal(&tpl_joined), string_literal(&opts_joined));
    for arg in out_args {
        call.push_str(", ");
        call.push_str(&arg);
    }
    call.push(')');
    Some(call)
}

fn default_host_cfg() -> &'static [(String, Option<String>)] {
    static HOST: std::sync::OnceLock<Vec<(String, Option<String>)>> = std::sync::OnceLock::new();
    HOST.get_or_init(|| {
        vec![
            ("unix".to_string(), None),
            ("target_family".to_string(), Some("unix".to_string())),
            ("target_os".to_string(), Some("linux".to_string())),
            ("target_env".to_string(), Some("gnu".to_string())),
            ("target_arch".to_string(), Some("x86_64".to_string())),
            ("target_endian".to_string(), Some("little".to_string())),
            ("target_pointer_width".to_string(), Some("64".to_string())),
            ("target_has_atomic".to_string(), Some("ptr".to_string())),
            ("target_has_atomic".to_string(), Some("8".to_string())),
            ("target_has_atomic".to_string(), Some("16".to_string())),
            ("target_has_atomic".to_string(), Some("32".to_string())),
            ("target_has_atomic".to_string(), Some("64".to_string())),
            ("target_feature".to_string(), Some("sse".to_string())),
            ("target_feature".to_string(), Some("sse2".to_string())),
        ]
    })
}

fn is_passthrough_attr_path(path: &str) -> bool {
    let clean = path.strip_prefix("::").unwrap_or(path);
    matches!(
        clean,
        "tracing::instrument"
            | "instrument"
            | "cfg_eval"
            | "pin_project"
            | "pin_project::pin_project"
            | "pin_project_lite"
            | "async_trait"
            | "async_trait::async_trait"
            | "tokio::main"
            | "tokio::test"
            | "serde_as"
            | "serde_with::serde_as"
            | "auto_impl"
            | "auto_impl::auto_impl"
            | "test_case"
            | "test_case::test_case"
            | "test_traced"
            | "reth_concurrency::test"
            | "educe"
            | "derivative"
            | "schemars"
            | "utoipa"
            | "sqlx"
    )
}

fn expand_attr_passthrough(source: &str, file: &File, alo: usize, ahi: usize, cfg: Option<&[(String, Option<String>)]>) -> Option<String> {
    let kinds = &file.tokens.kind;
    if alo + 3 > ahi || kinds[alo] != T::Pound {
        return None;
    }
    let is_inner = kinds[alo + 1] == T::Bang;
    let open_br = if is_inner { alo + 2 } else { alo + 1 };
    if open_br >= ahi || kinds[open_br] != T::OpenBracket {
        return None;
    }
    let close_br = matching_close(kinds, open_br, ahi)?;
    let p_start = open_br + 1;
    if p_start >= close_br {
        return None;
    }
    let mut p_end = p_start;
    while p_end < close_br && (kinds[p_end].is_ident_like() || kinds[p_end] == T::Colon) {
        p_end += 1;
    }
    if p_end == p_start {
        return None;
    }
    let attr_path = slice_text(source, file, p_start, p_end).replace(' ', "");
    if attr_path == "cfg_attr" {
        let cfg_list = match cfg {
            Some(c) => c,
            None => default_host_cfg(),
        };
        if p_end >= close_br || kinds[p_end] != T::OpenParen {
            return None;
        }
        let paren_close = matching_close(kinds, p_end, close_br)?;
        let parts = split_top_level(kinds, p_end + 1, paren_close, T::Comma);
        if parts.is_empty() {
            return None;
        }
        let pred = eval_cfg_tokens(source, file, parts[0].0, parts[0].1, cfg_list)?;
        if !pred {
            return Some(String::new());
        }
        let prefix = if is_inner { "#![" } else { "#[" };
        let mut out = String::new();
        for &(a, b) in &parts[1..] {
            let inner = slice_text(source, file, a, b);
            if inner.is_empty() {
                continue;
            }
            if !out.is_empty() {
                out.push(' ');
            }
            out.push_str(prefix);
            out.push_str(inner);
            out.push(']');
        }
        return Some(out);
    }
    if is_passthrough_attr_path(&attr_path) {
        return Some(String::new());
    }
    None
}

fn expand_cfg_if_item(
    source: &str,
    file: &File,
    start: usize,
    end: usize,
    cfg: Option<&[(String, Option<String>)]>,
    wrap_braces: bool,
) -> Option<String> {
    let cfg_list = match cfg {
        Some(c) => c,
        None => default_host_cfg(),
    };
    let kinds = &file.tokens.kind;
    let mut cur = start;
    while cur < end {
        if kinds[cur] == T::KwIf {
            cur += 1;
            if cur + 4 >= end || kinds[cur] != T::Pound || kinds[cur + 1] != T::OpenBracket {
                return None;
            }
            let attr_close = matching_close(kinds, cur + 1, end)?;
            if slice_text(source, file, cur + 2, cur + 3) != "cfg" || kinds[cur + 3] != T::OpenParen {
                return None;
            }
            let pred_close = matching_close(kinds, cur + 3, attr_close)?;
            let matched = eval_cfg_tokens(source, file, cur + 4, pred_close, cfg_list).unwrap_or(false);
            let body_open = attr_close + 1;
            if body_open >= end || kinds[body_open] != T::OpenBrace {
                return None;
            }
            let body_close = matching_close(kinds, body_open, end)?;
            if matched {
                let s = if wrap_braces {
                    file.tokens.start[body_open] as usize
                } else {
                    file.tokens.end[body_open] as usize
                };
                let e = if wrap_braces {
                    file.tokens.end[body_close] as usize
                } else {
                    file.tokens.start[body_close] as usize
                };
                return Some(source[s..e].to_string());
            }
            cur = body_close + 1;
            if cur < end && kinds[cur] == T::KwElse {
                cur += 1;
                if cur < end && kinds[cur] == T::OpenBrace {
                    let else_close = matching_close(kinds, cur, end)?;
                    let s = if wrap_braces {
                        file.tokens.start[cur] as usize
                    } else {
                        file.tokens.end[cur] as usize
                    };
                    let e = if wrap_braces {
                        file.tokens.end[else_close] as usize
                    } else {
                        file.tokens.start[else_close] as usize
                    };
                    return Some(source[s..e].to_string());
                }
                continue;
            }
            return Some(if wrap_braces { "{}".to_string() } else { String::new() });
        }
        return None;
    }
    Some(if wrap_braces { "{}".to_string() } else { String::new() })
}

fn expand_cfg_select_item(
    source: &str,
    file: &File,
    start: usize,
    end: usize,
    cfg: Option<&[(String, Option<String>)]>,
    wrap_braces: bool,
) -> Option<String> {
    let cfg_list = match cfg {
        Some(c) => c,
        None => default_host_cfg(),
    };
    let kinds = &file.tokens.kind;
    let mut cur = start;
    while cur < end {
        if kinds[cur] == T::Comma {
            cur += 1;
            continue;
        }
        let arrow = find_top_level_fat_arrow(file, cur, end)?;
        let pred_start = cur;
        let pred_end = arrow;
        let matched = if pred_start + 1 == pred_end && slice_text(source, file, pred_start, pred_end) == "_" {
            true
        } else {
            eval_cfg_tokens(source, file, pred_start, pred_end, cfg_list).unwrap_or(false)
        };
        let body_start = arrow + 2;
        if body_start >= end {
            return None;
        }
        if kinds[body_start] == T::OpenBrace {
            let body_close = matching_close(kinds, body_start, end)?;
            if matched {
                let s = if wrap_braces {
                    file.tokens.start[body_start] as usize
                } else {
                    file.tokens.end[body_start] as usize
                };
                let e = if wrap_braces {
                    file.tokens.end[body_close] as usize
                } else {
                    file.tokens.start[body_close] as usize
                };
                return Some(source[s..e].to_string());
            }
            cur = body_close + 1;
            if cur < end && kinds[cur] == T::Comma {
                cur += 1;
            }
        } else {
            let mut depth = 0i32;
            let mut j = body_start;
            while j < end {
                match kinds[j] {
                    T::OpenParen | T::OpenBracket | T::OpenBrace => depth += 1,
                    T::CloseParen | T::CloseBracket | T::CloseBrace => depth -= 1,
                    T::Comma if depth == 0 => break,
                    _ => {}
                }
                j += 1;
            }
            if matched && j > body_start {
                let s = file.tokens.start[body_start] as usize;
                let e = file.tokens.end[j - 1] as usize;
                return Some(source[s..e].to_string());
            }
            cur = if j < end && kinds[j] == T::Comma { j + 1 } else { j };
        }
    }
    Some(if wrap_braces { "{}".to_string() } else { String::new() })
}

fn paste_to_snake(s: &str) -> String {
    let mut acc = String::with_capacity(s.len() + 4);
    let mut prev = '_';
    for ch in s.chars() {
        if ch.is_uppercase() && prev != '_' {
            acc.push('_');
        }
        acc.push(ch);
        prev = ch;
    }
    acc.to_lowercase()
}

fn paste_to_camel(s: &str) -> String {
    let mut acc = String::with_capacity(s.len());
    let mut prev = '_';
    for ch in s.chars() {
        if ch != '_' {
            if prev == '_' {
                for chu in ch.to_uppercase() {
                    acc.push(chu);
                }
            } else if prev.is_uppercase() {
                for chl in ch.to_lowercase() {
                    acc.push(chl);
                }
            } else {
                acc.push(ch);
            }
        }
        prev = ch;
    }
    acc
}

fn eval_paste_group(source: &str, file: &File, start: usize, end: usize, menv: &MacroEnv<'_>) -> Option<String> {
    let kinds = &file.tokens.kind;
    let mut evaluated: Vec<String> = Vec::new();
    let mut is_lifetime = false;
    let mut is_raw = false;
    let mut i = start;
    while i < end {
        let k = kinds[i];
        let raw_tok = slice_text(source, file, i, i + 1);
        if k == T::Colon {
            i += 1;
            if i >= end || !kinds[i].is_ident_like() {
                return None;
            }
            let modifier = slice_text(source, file, i, i + 1);
            let last = evaluated.pop()?;
            let transformed = match modifier {
                "lower" => last.to_lowercase(),
                "upper" => last.to_uppercase(),
                "snake" => paste_to_snake(&last),
                "screaming_snake" => paste_to_snake(&last).to_uppercase(),
                "camel" => paste_to_camel(&last),
                "lower_camel" => {
                    let camel = paste_to_camel(&last);
                    let mut chars = camel.chars();
                    match chars.next() {
                        Some(first) => format!("{}{}", first.to_lowercase(), chars.as_str()),
                        None => String::new(),
                    }
                }
                _ => return None,
            };
            evaluated.push(transformed);
            i += 1;
            continue;
        }
        if k == T::Lifetime || k == T::RawLifetime {
            is_lifetime = true;
            let body = raw_tok.trim_start_matches('\'').trim_start_matches("r#");
            if !body.is_empty() {
                evaluated.push(body.to_string());
            }
            i += 1;
            continue;
        }
        if k == T::KwUnderscore {
            evaluated.push("_".to_string());
            i += 1;
            continue;
        }
        if k.is_ident_like() {
            if raw_tok == "env" && i + 2 < end && kinds[i + 1] == T::Bang && kinds[i + 2] == T::OpenParen {
                let close = matching_close(kinds, i + 2, end)?;
                let key = eval_str_expr(source, file, i + 3, close, "", menv)?;
                let val = resolve_env_value(&key, menv)?;
                evaluated.push(val.replace('-', "_"));
                i = close + 1;
                continue;
            }
            if evaluated.is_empty() && raw_tok.starts_with("r#") {
                is_raw = true;
            }
            let clean = raw_tok.strip_prefix("r#").unwrap_or(raw_tok);
            evaluated.push(clean.to_string());
            i += 1;
            continue;
        }
        if k == T::Int {
            evaluated.push(raw_tok.to_string());
            i += 1;
            continue;
        }
        if matches!(k, T::Str | T::RawStr) {
            let un = unescape(raw_tok)?;
            evaluated.push(un);
            i += 1;
            continue;
        }
        return None;
    }
    let joined: String = evaluated.concat();
    if joined.is_empty() {
        return None;
    }
    if is_lifetime {
        Some(format!("'{joined}"))
    } else if is_raw {
        Some(format!("r#{joined}"))
    } else {
        Some(joined)
    }
}

fn expand_paste(source: &str, file: &File, start: usize, end: usize, menv: &MacroEnv<'_>) -> Option<String> {
    if start >= end {
        return Some(String::new());
    }
    let kinds = &file.tokens.kind;
    let body_start = file.tokens.start[start] as usize;
    let body_end = file.tokens.end[end - 1] as usize;
    if body_start > body_end || body_end > source.len() {
        return None;
    }
    let mut out = String::with_capacity(body_end - body_start);
    let mut cursor = body_start;
    let mut i = start;
    while i < end {
        if kinds[i] == T::OpenBracket
            && i + 1 < end
            && kinds[i + 1] == T::Lt
            && let Some(close) = matching_close(kinds, i, end)
            && close >= i + 3
            && kinds[close - 1] == T::Gt
            && let Some(pasted) = eval_paste_group(source, file, i + 2, close - 1, menv)
        {
            let g_start = file.tokens.start[i] as usize;
            let g_end = file.tokens.end[close] as usize;
            if g_start >= cursor && g_end <= body_end {
                out.push_str(&source[cursor..g_start]);
                out.push_str(&pasted);
                cursor = g_end;
                i = close + 1;
                continue;
            }
        }
        i += 1;
    }
    out.push_str(&source[cursor..body_end]);
    Some(out)
}

fn decode_hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn decode_hex_str_tokens(source: &str, file: &File, start: usize, end: usize) -> Option<Vec<u8>> {
    let kinds = &file.tokens.kind;
    let mut hex_digits: Vec<u8> = Vec::new();
    let mut saw_str = false;
    for (tok, &kind) in kinds.iter().enumerate().take(end).skip(start) {
        if kind == T::Comma {
            continue;
        }
        if !matches!(kind, T::Str | T::RawStr) {
            return None;
        }
        saw_str = true;
        let raw = slice_text(source, file, tok, tok + 1);
        let un = unescape(raw)?;
        let stripped = un
            .trim()
            .strip_prefix("0x")
            .or_else(|| un.trim().strip_prefix("0X"))
            .unwrap_or(un.trim());
        for b in stripped.bytes() {
            if b == b'_' || b.is_ascii_whitespace() {
                continue;
            }
            hex_digits.push(decode_hex_nibble(b)?);
        }
    }
    if !saw_str || hex_digits.len() % 2 != 0 {
        return None;
    }
    let mut bytes = Vec::with_capacity(hex_digits.len() / 2);
    for pair in hex_digits.as_chunks::<2>().0 {
        bytes.push((pair[0] << 4) | pair[1]);
    }
    Some(bytes)
}

fn format_byte_array(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[0u8; 0]".to_string();
    }
    let mut out = String::with_capacity(bytes.len() * 7 + 2);
    out.push('[');
    for (i, &b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("0x{b:02x}u8"));
    }
    out.push(']');
    out
}

fn expand_alloy_hex(source: &str, file: &File, start: usize, end: usize) -> Option<String> {
    if start >= end {
        return Some("[0u8; 0]".to_string());
    }
    let bytes = decode_hex_str_tokens(source, file, start, end)?;
    Some(format_byte_array(&bytes))
}

fn expand_alloy_fixed_lit(
    prefix: &str,
    ty_name: &str,
    expected_len: Option<usize>,
    source: &str,
    file: &File,
    start: usize,
    end: usize,
) -> Option<String> {
    if start >= end {
        return Some(format!("{prefix}{ty_name}::ZERO"));
    }
    let bytes = decode_hex_str_tokens(source, file, start, end)?;
    if let Some(exp) = expected_len
        && bytes.len() != exp
    {
        return None;
    }
    let arr = format_byte_array(&bytes);
    if ty_name == "FixedBytes" {
        Some(format!("{prefix}FixedBytes::<{}>::new({arr})", bytes.len()))
    } else {
        Some(format!("{prefix}{ty_name}::new({arr})"))
    }
}

fn expand_alloy_bytes(prefix: &str, source: &str, file: &File, start: usize, end: usize) -> Option<String> {
    if start >= end {
        return Some(format!("{prefix}Bytes::new()"));
    }
    if let Some(bytes) = decode_hex_str_tokens(source, file, start, end) {
        let arr = format_byte_array(&bytes);
        return Some(format!("{prefix}Bytes::from_static(&{arr})"));
    }
    let inner = slice_text(source, file, start, end);
    if inner.is_empty() {
        return Some(format!("{prefix}Bytes::new()"));
    }
    Some(format!("{prefix}Bytes::from_static(&[{inner}])"))
}

fn parse_ruint_suffix(raw: &str) -> Option<(&'static str, usize, &str)> {
    let idx = raw.rfind(['U', 'B'])?;
    let (value, suffix) = raw.split_at(idx);
    let (kind_ch, bits_str) = suffix.split_at(1);
    let base_ty = match kind_ch {
        "U" => "Uint",
        "B" => "Bits",
        _ => return None,
    };
    if bits_str.is_empty() || !bits_str.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let bits: usize = bits_str.parse().ok()?;
    if base_ty == "Bits" && (value.starts_with("0x") || value.starts_with("0X")) && !value.ends_with('_') {
        return None;
    }
    let val_clean = value.trim_end_matches('_');
    if val_clean.is_empty() {
        return None;
    }
    Some((base_ty, bits, val_clean))
}

fn parse_ruint_digits(value: &str) -> Option<Vec<u64>> {
    let (base, digits) = if let Some(rest) = value.strip_prefix("0x").or_else(|| value.strip_prefix("0X")) {
        (16u128, rest)
    } else if let Some(rest) = value.strip_prefix("0o").or_else(|| value.strip_prefix("0O")) {
        (8u128, rest)
    } else if let Some(rest) = value.strip_prefix("0b").or_else(|| value.strip_prefix("0B")) {
        (2u128, rest)
    } else {
        (10u128, value)
    };
    let mut limbs: Vec<u64> = vec![0u64];
    let mut saw_digit = false;
    for ch in digits.chars() {
        if ch == '_' {
            continue;
        }
        let d = match ch {
            '0'..='9' => (ch as u128) - ('0' as u128),
            'a'..='f' => (ch as u128) - ('a' as u128) + 10,
            'A'..='F' => (ch as u128) - ('A' as u128) + 10,
            _ => return None,
        };
        if d >= base {
            return None;
        }
        saw_digit = true;
        let mut carry = d;
        for limb in &mut limbs {
            let prod = (*limb as u128) * base + carry;
            *limb = prod as u64;
            carry = prod >> 64;
        }
        if carry > 0 {
            limbs.push(carry as u64);
        }
    }
    if !saw_digit {
        return None;
    }
    Some(limbs)
}

fn pad_ruint_limbs(bits: usize, mut limbs: Vec<u64>) -> Option<Vec<u64>> {
    let num_limbs = bits.div_ceil(64);
    let mask = if bits == 0 {
        0u64
    } else {
        let rem = bits % 64;
        if rem == 0 { u64::MAX } else { (1u64 << rem) - 1 }
    };
    while limbs.len() > num_limbs && limbs.last() == Some(&0) {
        limbs.pop();
    }
    while limbs.len() < num_limbs {
        limbs.push(0);
    }
    if limbs.len() > num_limbs || (num_limbs > 0 && limbs.last().copied().unwrap_or(0) > mask) {
        return None;
    }
    Some(limbs)
}

fn expand_ruint_uint(prefix: &str, with_path: bool, source: &str, file: &File, start: usize, end: usize) -> Option<String> {
    if start >= end {
        return None;
    }
    let kinds = &file.tokens.kind;
    let (crate_prefix, body_tok_start) = if with_path {
        if kinds[start] != T::OpenBracket {
            return None;
        }
        let close = matching_close(kinds, start, end)?;
        let p = slice_text(source, file, start + 1, close).replace(' ', "");
        let cp = if p.is_empty() {
            String::new()
        } else if p.ends_with("::") {
            p
        } else {
            format!("{p}::")
        };
        (cp, close + 1)
    } else {
        (prefix.to_string(), start)
    };
    if body_tok_start >= end {
        return None;
    }
    let byte_start = file.tokens.start[body_tok_start] as usize;
    let byte_end = file.tokens.end[end - 1] as usize;
    if byte_start > byte_end || byte_end > source.len() {
        return None;
    }
    let mut out = String::with_capacity(byte_end - byte_start + 64);
    let mut cursor = byte_start;
    let mut transformed_any = false;
    for tok in body_tok_start..end {
        if kinds[tok] != T::Int {
            continue;
        }
        let raw = slice_text(source, file, tok, tok + 1);
        let Some((base_ty, bits, val_str)) = parse_ruint_suffix(raw) else {
            continue;
        };
        let limbs = parse_ruint_digits(val_str)?;
        let padded = pad_ruint_limbs(bits, limbs)?;
        let num_limbs = bits.div_ceil(64);
        let limbs_str: Vec<String> = padded.iter().map(|l| format!("0x{l:016x}_u64")).collect();
        let repl = format!(
            "{crate_prefix}{base_ty}::<{bits}, {num_limbs}>::from_limbs([{}])",
            limbs_str.join(", ")
        );
        let t_start = file.tokens.start[tok] as usize;
        let t_end = file.tokens.end[tok] as usize;
        if t_start >= cursor && t_end <= byte_end {
            out.push_str(&source[cursor..t_start]);
            out.push_str(&repl);
            cursor = t_end;
            transformed_any = true;
        }
    }
    if !transformed_any {
        return None;
    }
    out.push_str(&source[cursor..byte_end]);
    Some(out)
}

fn keccak256(data: &[u8]) -> [u8; 32] {
    const RC: [u64; 24] = [
        0x0000000000000001,
        0x0000000000008082,
        0x800000000000808a,
        0x8000000080008000,
        0x000000000000808b,
        0x0000000080000001,
        0x8000000080008081,
        0x8000000000008009,
        0x000000000000008a,
        0x0000000000000088,
        0x0000000080008009,
        0x000000008000000a,
        0x000000008000808b,
        0x800000000000008b,
        0x8000000000008089,
        0x8000000000008003,
        0x8000000000008002,
        0x8000000000000080,
        0x000000000000800a,
        0x800000008000000a,
        0x8000000080008081,
        0x8000000000008080,
        0x0000000080000001,
        0x8000000080008008,
    ];
    const RHO: [u32; 24] = [
        1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
    ];
    const PI: [usize; 24] = [
        10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
    ];
    let mut state = [0u64; 25];
    let rate = 136usize;
    let mut padded = data.to_vec();
    padded.push(0x01);
    while !padded.len().is_multiple_of(rate) {
        padded.push(0x00);
    }
    let last_idx = padded.len() - 1;
    padded[last_idx] |= 0x80;
    for chunk in padded.chunks_exact(rate) {
        for (i, lane) in chunk.as_chunks::<8>().0.iter().enumerate() {
            state[i] ^= u64::from_le_bytes(*lane);
        }
        for &rc in &RC {
            let mut c = [0u64; 5];
            for x in 0..5 {
                c[x] = state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20];
            }
            for x in 0..5 {
                let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
                for y in 0..5 {
                    state[x + 5 * y] ^= d;
                }
            }
            let mut t = state[1];
            for i in 0..24 {
                let j = PI[i];
                let next = state[j];
                state[j] = t.rotate_left(RHO[i]);
                t = next;
            }
            for y in 0..5 {
                let row = [state[5 * y], state[5 * y + 1], state[5 * y + 2], state[5 * y + 3], state[5 * y + 4]];
                for x in 0..5 {
                    state[5 * y + x] = row[x] ^ ((!row[(x + 1) % 5]) & row[(x + 2) % 5]);
                }
            }
            state[0] ^= rc;
        }
    }
    let mut out = [0u8; 32];
    for (i, lane) in state[..4].iter().enumerate() {
        let bs = lane.to_le_bytes();
        out[i * 8..i * 8 + 8].copy_from_slice(&bs);
    }
    out
}

fn sol_canonical_ty(raw: &str) -> String {
    let t = raw.trim();
    if t == "uint" {
        return "uint256".to_string();
    }
    if t == "int" {
        return "int256".to_string();
    }
    if let Some(inner) = t.strip_suffix("[]") {
        return format!("{}[]", sol_canonical_ty(inner));
    }
    if let Some(lb) = t.rfind('[')
        && t.ends_with(']')
    {
        return format!("{}{}", sol_canonical_ty(&t[..lb]), &t[lb..]);
    }
    t.to_string()
}

fn sol_rust_ty(raw: &str) -> String {
    let t = raw.trim();
    if let Some(inner) = t.strip_suffix("[]") {
        return format!("Vec<{}>", sol_rust_ty(inner));
    }
    if let Some(lb) = t.rfind('[')
        && t.ends_with(']')
    {
        let elem = sol_rust_ty(&t[..lb]);
        let len = t[lb + 1..t.len() - 1].trim();
        return format!("[{elem}; {len}]");
    }
    match t {
        "address" => "Address".to_string(),
        "bool" => "bool".to_string(),
        "string" => "String".to_string(),
        "bytes" => "Bytes".to_string(),
        "bytes32" => "B256".to_string(),
        "uint" | "uint256" => "U256".to_string(),
        "int" | "int256" => "I256".to_string(),
        "uint8" => "u8".to_string(),
        "uint16" => "u16".to_string(),
        "uint32" => "u32".to_string(),
        "uint64" => "u64".to_string(),
        "uint128" => "u128".to_string(),
        "int8" => "i8".to_string(),
        "int16" => "i16".to_string(),
        "int32" => "i32".to_string(),
        "int64" => "i64".to_string(),
        "int128" => "i128".to_string(),
        _ => {
            if let Some(n_str) = t.strip_prefix("bytes")
                && let Ok(n) = n_str.parse::<usize>()
                && (1..=32).contains(&n)
            {
                return format!("FixedBytes<{n}>");
            }
            if let Some(n_str) = t.strip_prefix("uint")
                && let Ok(bits) = n_str.parse::<usize>()
            {
                return if bits <= 8 {
                    "u8".to_string()
                } else if bits <= 16 {
                    "u16".to_string()
                } else if bits <= 32 {
                    "u32".to_string()
                } else if bits <= 64 {
                    "u64".to_string()
                } else if bits <= 128 {
                    "u128".to_string()
                } else {
                    "U256".to_string()
                };
            }
            if let Some(n_str) = t.strip_prefix("int")
                && let Ok(bits) = n_str.parse::<usize>()
            {
                return if bits <= 8 {
                    "i8".to_string()
                } else if bits <= 16 {
                    "i16".to_string()
                } else if bits <= 32 {
                    "i32".to_string()
                } else if bits <= 64 {
                    "i64".to_string()
                } else if bits <= 128 {
                    "i128".to_string()
                } else {
                    "I256".to_string()
                };
            }
            t.to_string()
        }
    }
}

struct SolParam {
    canon_ty: String,
    rust_ty: String,
    name: String,
}

fn parse_sol_params(source: &str, file: &File, start: usize, end: usize) -> Vec<SolParam> {
    let kinds = &file.tokens.kind;
    let parts = split_top_level(kinds, start, end, T::Comma);
    let mut out = Vec::new();
    for (idx, &(a, b)) in parts.iter().enumerate() {
        let mut toks: Vec<String> = Vec::new();
        let mut cur = a;
        while cur < b {
            if kinds[cur] == T::OpenBracket
                && let Some(c) = matching_close(kinds, cur, b)
            {
                let bracket_txt = slice_text(source, file, cur, c + 1).replace(' ', "");
                if let Some(last) = toks.last_mut() {
                    last.push_str(&bracket_txt);
                }
                cur = c + 1;
                continue;
            }
            let s = slice_text(source, file, cur, cur + 1);
            if !matches!(s, "memory" | "calldata" | "storage" | "indexed" | "payable") {
                toks.push(s.to_string());
            }
            cur += 1;
        }
        if toks.is_empty() {
            continue;
        }
        let (ty_raw, name) = if toks.len() == 1 {
            (toks[0].clone(), format!("_{idx}"))
        } else {
            let nm = toks.pop().unwrap_or_else(|| format!("_{idx}"));
            (toks.join(""), nm)
        };
        out.push(SolParam {
            canon_ty: sol_canonical_ty(&ty_raw),
            rust_ty: sol_rust_ty(&ty_raw),
            name,
        });
    }
    out
}

fn emit_sol_struct_def(out: &mut String, struct_name: &str, params: &[SolParam]) {
    out.push_str("#[derive(Clone, Debug, PartialEq, Eq)]\n");
    if params.is_empty() {
        out.push_str(&format!("pub struct {struct_name} {{}}\n"));
        return;
    }
    out.push_str(&format!("pub struct {struct_name} {{\n"));
    for p in params {
        out.push_str(&format!("    pub {}: {},\n", p.name, p.rust_ty));
    }
    out.push_str("}\n");
}

struct SolCollected {
    calls: Vec<String>,
    errors: Vec<String>,
    events: Vec<String>,
}

fn emit_sol_items(source: &str, file: &File, start: usize, end: usize, out: &mut String, col: &mut SolCollected) -> bool {
    let kinds = &file.tokens.kind;
    let mut i = start;
    let mut emitted_any = false;
    while i < end {
        if kinds[i] == T::Pound {
            let is_inner = i + 1 < end && kinds[i + 1] == T::Bang;
            let open_br = if is_inner { i + 2 } else { i + 1 };
            if open_br < end
                && kinds[open_br] == T::OpenBracket
                && let Some(c) = matching_close(kinds, open_br, end)
            {
                i = c + 1;
                continue;
            }
            i += 1;
            continue;
        }
        if kinds[i] == T::Semi {
            i += 1;
            continue;
        }
        let kw = slice_text(source, file, i, i + 1);
        match kw {
            "error" => {
                if i + 2 >= end || !kinds[i + 1].is_ident_like() || kinds[i + 2] != T::OpenParen {
                    return false;
                }
                let name = slice_text(source, file, i + 1, i + 2).to_string();
                let Some(close) = matching_close(kinds, i + 2, end) else {
                    return false;
                };
                let params = parse_sol_params(source, file, i + 3, close);
                let sig_args: Vec<&str> = params.iter().map(|p| p.canon_ty.as_str()).collect();
                let sig = format!("{name}({})", sig_args.join(","));
                let hash = keccak256(sig.as_bytes());
                emit_sol_struct_def(out, &name, &params);
                out.push_str(&format!(
                    "impl {name} {{ pub const SIGNATURE: &'static str = {}; pub const SELECTOR: [u8; 4] = [0x{:02x}u8, 0x{:02x}u8, 0x{:02x}u8, 0x{:02x}u8]; }}\n",
                    string_literal(&sig),
                    hash[0],
                    hash[1],
                    hash[2],
                    hash[3]
                ));
                col.errors.push(name);
                emitted_any = true;
                i = close + 1;
                if i < end && kinds[i] == T::Semi {
                    i += 1;
                }
            }
            "event" => {
                if i + 2 >= end || !kinds[i + 1].is_ident_like() || kinds[i + 2] != T::OpenParen {
                    return false;
                }
                let name = slice_text(source, file, i + 1, i + 2).to_string();
                let Some(close) = matching_close(kinds, i + 2, end) else {
                    return false;
                };
                let params = parse_sol_params(source, file, i + 3, close);
                let sig_args: Vec<&str> = params.iter().map(|p| p.canon_ty.as_str()).collect();
                let sig = format!("{name}({})", sig_args.join(","));
                let hash = keccak256(sig.as_bytes());
                emit_sol_struct_def(out, &name, &params);
                out.push_str(&format!(
                    "impl {name} {{ pub const SIGNATURE: &'static str = {}; pub const SIGNATURE_HASH: [u8; 32] = {}; }}\n",
                    string_literal(&sig),
                    format_byte_array(&hash)
                ));
                col.events.push(name);
                emitted_any = true;
                i = close + 1;
                while i < end && kinds[i] != T::Semi {
                    i += 1;
                }
                if i < end && kinds[i] == T::Semi {
                    i += 1;
                }
            }
            "struct" => {
                if i + 2 >= end || !kinds[i + 1].is_ident_like() || kinds[i + 2] != T::OpenBrace {
                    return false;
                }
                let name = slice_text(source, file, i + 1, i + 2).to_string();
                let Some(close) = matching_close(kinds, i + 2, end) else {
                    return false;
                };
                let field_spans = split_top_level(kinds, i + 3, close, T::Semi);
                let mut params = Vec::new();
                for &(fa, fb) in &field_spans {
                    let parsed = parse_sol_params(source, file, fa, fb);
                    params.extend(parsed);
                }
                emit_sol_struct_def(out, &name, &params);
                emitted_any = true;
                i = close + 1;
            }
            "enum" => {
                if i + 2 >= end || !kinds[i + 1].is_ident_like() || kinds[i + 2] != T::OpenBrace {
                    return false;
                }
                let name = slice_text(source, file, i + 1, i + 2).to_string();
                let Some(close) = matching_close(kinds, i + 2, end) else {
                    return false;
                };
                let vars = split_top_level(kinds, i + 3, close, T::Comma);
                out.push_str("#[repr(u8)]\n#[derive(Clone, Copy, Debug, PartialEq, Eq)]\n");
                out.push_str(&format!("pub enum {name} {{\n"));
                for (vidx, &(va, vb)) in vars.iter().enumerate() {
                    let vname = slice_text(source, file, va, vb);
                    if !vname.is_empty() {
                        out.push_str(&format!("    {vname} = {vidx},\n"));
                    }
                }
                out.push_str("}\n");
                emitted_any = true;
                i = close + 1;
            }
            "function" => {
                if i + 2 >= end || !kinds[i + 1].is_ident_like() || kinds[i + 2] != T::OpenParen {
                    return false;
                }
                let fn_name = slice_text(source, file, i + 1, i + 2).to_string();
                let Some(close) = matching_close(kinds, i + 2, end) else {
                    return false;
                };
                let params = parse_sol_params(source, file, i + 3, close);
                let sig_args: Vec<&str> = params.iter().map(|p| p.canon_ty.as_str()).collect();
                let sig = format!("{fn_name}({})", sig_args.join(","));
                let hash = keccak256(sig.as_bytes());
                let call_ty = format!("{fn_name}Call");
                let ret_ty = format!("{fn_name}Return");
                emit_sol_struct_def(out, &call_ty, &params);
                out.push_str(&format!(
                    "impl {call_ty} {{ pub const SIGNATURE: &'static str = {}; pub const SELECTOR: [u8; 4] = [0x{:02x}u8, 0x{:02x}u8, 0x{:02x}u8, 0x{:02x}u8]; }}\n",
                    string_literal(&sig),
                    hash[0],
                    hash[1],
                    hash[2],
                    hash[3]
                ));
                let mut ret_params = Vec::new();
                i = close + 1;
                while i < end && kinds[i] != T::Semi && kinds[i] != T::OpenBrace {
                    if slice_text(source, file, i, i + 1) == "returns"
                        && i + 1 < end
                        && kinds[i + 1] == T::OpenParen
                        && let Some(rc) = matching_close(kinds, i + 1, end)
                    {
                        ret_params = parse_sol_params(source, file, i + 2, rc);
                        i = rc + 1;
                        continue;
                    }
                    i += 1;
                }
                emit_sol_struct_def(out, &ret_ty, &ret_params);
                col.calls.push(fn_name);
                emitted_any = true;
                if i < end && kinds[i] == T::OpenBrace {
                    if let Some(bc) = matching_close(kinds, i, end) {
                        i = bc + 1;
                    }
                } else if i < end && kinds[i] == T::Semi {
                    i += 1;
                }
            }
            "interface" | "contract" | "library" => {
                if i + 2 >= end || !kinds[i + 1].is_ident_like() {
                    return false;
                }
                let mod_name = slice_text(source, file, i + 1, i + 2).to_string();
                let mut brace = i + 2;
                while brace < end && kinds[brace] != T::OpenBrace {
                    brace += 1;
                }
                if brace >= end {
                    return false;
                }
                let Some(close) = matching_close(kinds, brace, end) else {
                    return false;
                };
                let mut inner_out = String::new();
                let mut sub = SolCollected {
                    calls: Vec::new(),
                    errors: Vec::new(),
                    events: Vec::new(),
                };
                emit_sol_items(source, file, brace + 1, close, &mut inner_out, &mut sub);
                out.push_str(&format!(
                    "#[allow(non_snake_case, non_camel_case_types, dead_code, unused_imports)]\npub mod {mod_name} {{\nuse super::*;\n{inner_out}"
                ));
                if !sub.calls.is_empty() {
                    out.push_str("#[derive(Clone, Debug, PartialEq, Eq)]\n");
                    out.push_str(&format!("pub enum {mod_name}Calls {{\n"));
                    for c in &sub.calls {
                        out.push_str(&format!("    {c}({c}Call),\n"));
                    }
                    out.push_str("}\n");
                }
                if !sub.errors.is_empty() {
                    out.push_str("#[derive(Clone, Debug, PartialEq, Eq)]\n");
                    out.push_str(&format!("pub enum {mod_name}Errors {{\n"));
                    for e in &sub.errors {
                        out.push_str(&format!("    {e}({e}),\n"));
                    }
                    out.push_str("}\n");
                }
                if !sub.events.is_empty() {
                    out.push_str("#[derive(Clone, Debug, PartialEq, Eq)]\n");
                    out.push_str(&format!("pub enum {mod_name}Events {{\n"));
                    for ev in &sub.events {
                        out.push_str(&format!("    {ev}({ev}),\n"));
                    }
                    out.push_str("}\n");
                }
                out.push_str("}\n");
                emitted_any = true;
                i = close + 1;
            }
            _ => return false,
        }
    }
    emitted_any
}

fn expand_sol_macro(source: &str, file: &File, start: usize, end: usize) -> Option<String> {
    let mut out = String::new();
    let mut col = SolCollected {
        calls: Vec::new(),
        errors: Vec::new(),
        events: Vec::new(),
    };
    if !emit_sol_items(source, file, start, end, &mut out, &mut col) {
        return None;
    }
    Some(out)
}
