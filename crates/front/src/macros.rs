use nanorust_syntax::builtin::{ArgRef, Count, Piece, concat_piece, parse_template, string_literal, unescape};
use nanorust_syntax::{Edition, File, N, T};
use std::collections::{BTreeMap, BTreeSet};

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
        let next = apply_edits(&current, edits);
        let mut next_file = File::default();
        if next_file.parse(&next, edition).is_some() {
            break;
        }
        current = next;
        file = next_file;
    }
    (current, file)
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
    let mut current = source.to_string();
    let mut file = File::default();
    if file.parse(&current, edition).is_some() {
        return (current, file);
    }
    for _pass in 0..6 {
        let edits = collect_edits(&current, &file, path, overflow_checks, cfg, menv, only_fns);
        if edits.is_empty() {
            break;
        }
        let next = apply_edits(&current, edits);
        let mut next_file = File::default();
        if next_file.parse(&next, edition).is_some() {
            break;
        }
        current = next;
        file = next_file;
    }
    (current, file)
}

fn apply_edits(source: &str, mut edits: Vec<(usize, usize, String)>) -> String {
    edits.sort_by_key(|(start, end, _)| (*start, std::cmp::Reverse(*end)));
    let mut filtered: Vec<(usize, usize, String)> = Vec::with_capacity(edits.len());
    let mut last_end = 0usize;
    for (start, end, text) in edits {
        if start < last_end {
            continue;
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
        if repl_newlines <= orig_newlines {
            out.push_str(&text);
            for _ in 0..(orig_newlines - repl_newlines) {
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
    out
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
    let mut children_buf: Vec<u32> = Vec::new();
    let mut arg_children_buf: Vec<u32> = Vec::new();
    let mut attr_spans_buf: Vec<(usize, usize)> = Vec::new();
    for node in 0..count {
        let kind = file.ast.kind[node];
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
        if kind == N::ExprCall || kind == N::ExprMethod {
            if let Some(cfg_list) = cfg {
                let clo = file.ast.lo[node] as usize;
                let chi = file.ast.hi[node] as usize;
                if clo < chi && chi <= tok_len && file.tokens.kind[clo..chi].contains(&T::Pound) {
                    children_buf.clear();
                    file.ast.children(node as u32, &mut children_buf);
                    for &arg in children_buf.iter().skip(1) {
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
                            } else if alo_arg > 0 && file.tokens.kind[alo_arg - 1] == T::Comma {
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
        if kind != N::ExprMac && kind != N::StmtMac && kind != N::ItemMacCall {
            continue;
        }
        let mut lo = file.ast.lo[node] as usize;
        let hi = file.ast.hi[node] as usize;
        if lo >= hi || hi > file.tokens.kind.len() {
            continue;
        }
        if kind == N::ItemMacCall {
            while lo < hi && file.tokens.kind[lo] == T::Pound {
                lo += 1;
                if lo < hi && file.tokens.kind[lo] == T::Bang {
                    lo += 1;
                }
                if lo < hi && file.tokens.kind[lo] == T::OpenBracket {
                    let Some(c) = matching_close(&file.tokens.kind, lo, hi) else {
                        break;
                    };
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
            if name == "thread_local"
                && let Some(repl) = expand_thread_local_item(source, file, open + 1, close, span_start)
            {
                edits.push((span_start, span_end, repl));
            } else if name == "cfg_if"
                && let Some(repl) = expand_cfg_if_item(source, file, open + 1, close, cfg, false)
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
        let replacement = expand_one(
            name.as_str(),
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
    while at < end {
        let k = kinds[at];
        if k.is_open() {
            depth += 1;
        } else if k.is_close() {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && k == sep {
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

fn expand_thread_local(source: &str, file: &File, lo: usize, hi: usize) -> Option<String> {
    let mut out = String::new();
    let mut i = lo;
    let kinds = &file.tokens.kind;
    let starts = &file.tokens.start;
    let ends = &file.tokens.end;
    let mut count = 0usize;
    while i < hi {
        while i < hi && kinds[i] == T::Pound {
            i += 1;
            if i < hi && kinds[i] == T::OpenBracket {
                let c = matching_close(kinds, i, hi)?;
                i = c + 1;
            }
        }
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
        while i < hi && kinds[i] == T::Pound {
            i += 1;
            if i < hi && kinds[i] == T::OpenBracket {
                let c = matching_close(kinds, i, hi)?;
                i = c + 1;
            }
        }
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
        "thread_local" if is_stmt => expand_thread_local(source, file, tok_start, tok_end),
        "vec" => {
            if tok_start == tok_end {
                return Some("Vec::new()".to_string());
            }
            let semi = split_top_level(kinds, tok_start, tok_end, T::Semi);
            if semi.len() == 2 {
                let elem = slice_text(source, file, semi[0].0, semi[0].1);
                let count = slice_text(source, file, semi[1].0, semi[1].1);
                if elem.is_empty() || count.is_empty() {
                    return None;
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
                return Some("Vec::new()".to_string());
            }
            let mut out = "{ let mut __nr_v = Vec::new();".to_string();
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
                let raw_msg = format!("assertion failed: {cond}");
                let abort = standalone_panic_expr(&raw_msg);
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
            let op = if name.ends_with("_eq") { "==" } else { "!=" };
            let standalone = is_standalone_mode(source, cfg);
            let fail = if standalone {
                standalone_panic_expr(&format!("assertion failed: {lhs} {op} {rhs}"))
            } else if parts.len() == 2 || parts[2..].iter().all(|&(a, b)| slice_text(source, file, a, b).is_empty()) {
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
                return Some(standalone_panic_expr(default_msg));
            }
            expand_fmt_call("__nr_panic_fmt", source, file, &non_empty, false)
        }
        "format" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let non_empty: Vec<(usize, usize)> = parts
                .into_iter()
                .filter(|&(a, b)| !slice_text(source, file, a, b).is_empty())
                .collect();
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
            if non_empty.is_empty() {
                let msg = string_literal(&format!("[{path}:{line}:{col}]\n"));
                return Some(format!("__nr_eprint({msg})"));
            }
            if non_empty.len() == 1 {
                let expr = slice_text(source, file, non_empty[0].0, non_empty[0].1);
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
            let helper = if name.starts_with('e') { "__nr_eprint" } else { "__nr_print" };
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let non_empty: Vec<(usize, usize)> = parts
                .into_iter()
                .filter(|&(a, b)| !slice_text(source, file, a, b).is_empty())
                .collect();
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
        "asm" => expand_asm(source, file, tok_start, tok_end),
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
            let joined = eval_concat_tokens(source, file, tok_start, tok_end)?;
            Some(string_literal(&joined))
        }
        "env" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let first = parts.first().copied()?;
            if first.1 != first.0 + 1 || !matches!(kinds[first.0], T::Str | T::RawStr) {
                return None;
            }
            let key = unescape(slice_text(source, file, first.0, first.1))?;
            if let Some(val) = menv.env.and_then(|e| e.get(&key)) {
                return Some(string_literal(val));
            }
            if let Ok(val) = std::env::var(&key) {
                return Some(string_literal(&val));
            }
            if key == "CARGO_PKG_VERSION" {
                return Some(string_literal("0.1.0"));
            }
            None
        }
        "option_env" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let first = parts.first().copied()?;
            if first.1 != first.0 + 1 || !matches!(kinds[first.0], T::Str | T::RawStr) {
                return None;
            }
            let key = unescape(slice_text(source, file, first.0, first.1))?;
            match menv.env.and_then(|e| e.get(&key)) {
                Some(val) => Some(format!("::core::option::Option::Some({})", string_literal(val))),
                None => Some("::core::option::Option::None::<&'static str>".to_string()),
            }
        }
        "include_str" | "include_bytes" => {
            let parts = split_top_level(kinds, tok_start, tok_end, T::Comma);
            let first = parts.first().copied()?;
            if first.1 != first.0 + 1 || !matches!(kinds[first.0], T::Str | T::RawStr) {
                return None;
            }
            let rel = unescape(slice_text(source, file, first.0, first.1))?;
            let read = menv.read_file?;
            let resolved = resolve_relative_path(path, &rel);
            let bytes = read(&resolved)?;
            if name == "include_str" {
                let text = String::from_utf8(bytes).ok()?;
                Some(string_literal(&text))
            } else {
                Some(byte_string_literal(&bytes))
            }
        }
        _ => None,
    }
}

fn is_standalone_mode(source: &str, cfg: Option<&[(String, Option<String>)]>) -> bool {
    cfg.is_some_and(|c| c.iter().any(|(k, _)| k == "nanorust_standalone")) || source.contains("__nanorust_panic_abort")
}

fn standalone_panic_expr(msg: &str) -> String {
    let mut bytes = msg.as_bytes().to_vec();
    bytes.push(b'\n');
    let n = bytes.len();
    let blit = byte_string_literal(&bytes);
    format!(
        "{{ let __nr_pm: &[u8; {n}] = {blit}; unsafe {{ __nanorust_write_stdout(__nr_pm as *const [u8; {n}] as *const u8, {n}usize); __nanorust_panic_abort() }} }}"
    )
}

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

fn eval_concat_tokens(source: &str, file: &File, tok_start: usize, tok_end: usize) -> Option<String> {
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
            return None;
        };
        joined.push_str(&piece);
    }
    Some(joined)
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

fn expand_asm(source: &str, file: &File, tok_start: usize, tok_end: usize) -> Option<String> {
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
    let mut call = format!("__nr_asm({}, {}", string_literal(&tpl_joined), string_literal(&opts_joined));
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
    matches!(
        path,
        "serde"
            | "tracing::instrument"
            | "instrument"
            | "thiserror::error"
            | "error"
            | "clap"
            | "arg"
            | "command"
            | "bytemuck"
            | "arbitrary"
            | "cfg_eval"
            | "pin_project"
            | "async_trait"
            | "tokio::main"
            | "tokio::test"
            | "strum"
            | "educe"
            | "derivative"
            | "schemars"
            | "utoipa"
            | "prost"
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
        let cfg_list = cfg?;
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
