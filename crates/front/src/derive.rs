use nanorust_syntax::builtin::{ArgRef, Piece, parse_template, string_literal, unescape};
use nanorust_syntax::{File, N, T};

struct GenericSpec {
    raw_params: Vec<String>,
    lifetime_params: Vec<String>,
    type_params: Vec<String>,
    arg_names: Vec<String>,
    where_clause: String,
}

enum FieldsShape {
    Unit,
    Tuple(usize),
    Named(Vec<String>),
}

#[derive(Clone)]
struct FieldDetail {
    name: Option<String>,
    ty: String,
    attrs: Vec<String>,
}

enum FieldsDetail {
    Unit,
    Tuple(Vec<FieldDetail>),
    Named(Vec<FieldDetail>),
}

struct VariantSpec {
    name: String,
    fields: FieldsShape,
    detail: FieldsDetail,
    attrs: Vec<String>,
    is_default: bool,
    discriminant: Option<i128>,
}

pub fn synthesize(source: &str, file: &File, cfg: Option<&[(String, Option<String>)]>) -> Option<String> {
    if !source.contains("#[derive") && !source.contains("derive(") {
        return None;
    }
    let ast = &file.ast;
    let toks = &file.tokens;
    let src = crate::syn::Src { source, tokens: toks, ast };
    let mut insertions: Vec<(usize, String)> = Vec::new();
    for node in 0..ast.kind.len() {
        let kind = ast.kind[node];
        if kind != N::ItemStruct && kind != N::ItemEnum && kind != N::ItemUnion {
            continue;
        }
        if crate::collect::cfg_off(&src, cfg, node as u32) {
            continue;
        }
        let traits = collect_derive_traits(source, file, cfg, node as u32);
        if traits.is_empty() {
            continue;
        }
        let lo = ast.lo[node] as usize;
        let hi = ast.hi[node] as usize;
        if hi == 0 || hi > toks.end.len() {
            continue;
        }
        let kw = if kind == N::ItemStruct {
            T::KwStruct
        } else if kind == N::ItemEnum {
            T::KwEnum
        } else {
            T::Ident
        };
        let Some(kw_tok) = (lo..hi).find(|&t| {
            if kind == N::ItemUnion {
                toks.kind[t] == T::Ident && tok_text(source, file, t) == "union"
            } else {
                toks.kind[t] == kw
            }
        }) else {
            continue;
        };
        if kw_tok + 1 >= hi || !toks.kind[kw_tok + 1].is_ident_like() {
            continue;
        }
        let name = tok_text(source, file, kw_tok + 1).to_string();
        let generics = parse_generics(source, file, node as u32);
        let standalone = crate::macros::is_standalone_mode(source, cfg);
        let has_copy = traits.iter().any(|t| t == "Copy");
        let container_attrs = collect_item_attrs(source, file, cfg, node as u32);
        let mut generated = String::with_capacity(256);
        if kind == N::ItemStruct {
            let (fields, detail) = parse_struct_fields_detail(source, file, &src, cfg, node as u32);
            for tr in &traits {
                match tr.as_str() {
                    "Serialize" => emit_serde_struct_ser(&mut generated, &name, &generics, &detail, &container_attrs),
                    "Deserialize" => emit_serde_struct_de(&mut generated, &name, &generics, &detail, &container_attrs),
                    "Error" => emit_thiserror_struct(&mut generated, &name, &generics, &detail, &container_attrs),
                    _ if standalone => emit_standalone_struct_derive(&mut generated, tr, &name, &generics, &fields),
                    _ => emit_struct_derive(&mut generated, tr, &name, &generics, &fields, has_copy),
                }
            }
        } else if kind == N::ItemEnum {
            let variants = parse_enum_variants(source, file, &src, cfg, node as u32);
            for tr in &traits {
                match tr.as_str() {
                    "Serialize" => emit_serde_enum_ser(&mut generated, &name, &generics, &variants, &container_attrs),
                    "Deserialize" => emit_serde_enum_de(&mut generated, &name, &generics, &variants, &container_attrs),
                    "Error" => emit_thiserror_enum(&mut generated, &name, &generics, &variants, &container_attrs),
                    _ if standalone => emit_standalone_enum_derive(&mut generated, tr, &name, &generics, &variants),
                    _ => emit_enum_derive(&mut generated, tr, &name, &generics, &variants, has_copy),
                }
            }
        } else if !standalone {
            for tr in &traits {
                match tr.as_str() {
                    "Copy" => {
                        let hdr = impl_header(&generics, "core::marker::Copy", &name, "core::marker::Copy");
                        generated.push_str(&format!("{hdr} {{}}\n"));
                    }
                    "Clone" if has_copy => {
                        let hdr = impl_header(&generics, "core::clone::Clone", &name, "core::clone::Clone");
                        generated.push_str(&format!("{hdr} {{ fn clone(&self) -> Self {{ *self }} }}\n"));
                    }
                    _ => {}
                }
            }
        }
        if !generated.is_empty() {
            let end_byte = toks.end[hi - 1] as usize;
            let tail = source.get(end_byte..).unwrap_or("").trim_start();
            let first_line = generated.lines().find(|l| !l.trim().is_empty()).unwrap_or("");
            let header = first_line.split('{').next().unwrap_or(first_line).trim();
            let already = !header.is_empty() && tail.starts_with(header);
            if !already {
                insertions.push((end_byte, generated));
            }
        }
    }
    if insertions.is_empty() {
        return None;
    }
    insertions.sort_by_key(|(pos, _)| *pos);
    let mut out = String::with_capacity(source.len() + 512);
    let mut cursor = 0usize;
    for (pos, code) in insertions {
        if pos < cursor || pos > source.len() {
            continue;
        }
        out.push_str(&source[cursor..pos]);
        out.push('\n');
        out.push_str(&code);
        cursor = pos;
    }
    out.push_str(&source[cursor..]);
    Some(out)
}

fn tok_text<'a>(source: &'a str, file: &File, tok: usize) -> &'a str {
    let s = file.tokens.start[tok] as usize;
    let e = file.tokens.end[tok] as usize;
    &source[s..e]
}

fn node_text<'a>(source: &'a str, file: &File, node: u32) -> &'a str {
    let lo = file.ast.lo[node as usize] as usize;
    let hi = file.ast.hi[node as usize] as usize;
    if lo >= hi || hi > file.tokens.end.len() {
        return "";
    }
    let s = file.tokens.start[lo] as usize;
    let e = file.tokens.end[hi - 1] as usize;
    source[s..e].trim()
}

fn children_of(file: &File, node: u32) -> crate::syn::SmallChildren {
    let src = crate::syn::Src {
        source: "",
        tokens: &file.tokens,
        ast: &file.ast,
    };
    src.children(node)
}

fn clean_ident(s: &str) -> &str {
    s.strip_prefix("r#").unwrap_or(s)
}

fn split_top_level_eq(s: &str) -> &str {
    let mut depth = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '<' | '(' | '[' | '{' => depth += 1,
            '>' | ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 => return s[..i].trim(),
            _ => {}
        }
    }
    s.trim()
}

fn matching_paren_byte(s: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (rel, ch) in s[open..].char_indices() {
        if ch == '(' {
            depth += 1;
        } else if ch == ')' {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(open + rel);
            }
        }
    }
    None
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut depth = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' | '>' => depth -= 1,
            ',' if depth == 0 => {
                out.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        let tail = s[start..].trim();
        if !tail.is_empty() {
            out.push(tail);
        }
    }
    out
}

fn eval_cfg_str(pred: &str, cfg: Option<&[(String, Option<String>)]>) -> bool {
    let pred = pred.trim().trim_end_matches(',').trim();
    if pred == "true" {
        return true;
    }
    if pred == "false" {
        return false;
    }
    let Some(cfg_list) = cfg else {
        return false;
    };
    if let Some(rest) = pred.strip_prefix("all(")
        && let Some(inner) = rest.strip_suffix(')')
    {
        return split_top_level_commas(inner).into_iter().all(|p| eval_cfg_str(p, cfg));
    }
    if let Some(rest) = pred.strip_prefix("any(")
        && let Some(inner) = rest.strip_suffix(')')
    {
        return split_top_level_commas(inner).into_iter().any(|p| eval_cfg_str(p, cfg));
    }
    if let Some(rest) = pred.strip_prefix("not(")
        && let Some(inner) = rest.strip_suffix(')')
    {
        return !eval_cfg_str(inner, cfg);
    }
    if let Some((k, v)) = pred.split_once('=') {
        let key = k.trim();
        let val = v.trim().trim_matches('"');
        return cfg_list.iter().any(|(ck, cv)| ck == key && cv.as_deref() == Some(val));
    }
    cfg_list.iter().any(|(ck, cv)| ck == pred && cv.is_none())
}

fn push_derive_list(list_str: &str, out: &mut Vec<String>) {
    for part in list_str.split(',') {
        let tr = part.trim().rsplit("::").next().unwrap_or("").trim();
        if matches!(
            tr,
            "Clone"
                | "Copy"
                | "Debug"
                | "PartialEq"
                | "Eq"
                | "Hash"
                | "PartialOrd"
                | "Ord"
                | "Default"
                | "Serialize"
                | "Deserialize"
                | "Error"
        ) && !out.iter().any(|existing| existing == tr)
        {
            out.push(tr.to_string());
        }
    }
}

fn expand_attr_inners(inner: &str, cfg: Option<&[(String, Option<String>)]>, out: &mut Vec<String>) {
    let inner = inner.trim();
    if let Some(rest) = inner.strip_prefix("cfg_attr")
        && let Some(open) = rest.find('(')
        && let Some(close) = matching_paren_byte(rest, open)
    {
        let parts = split_top_level_commas(&rest[open + 1..close]);
        if parts.len() >= 2 && eval_cfg_str(parts[0], cfg) {
            for attr_part in &parts[1..] {
                expand_attr_inners(attr_part, cfg, out);
            }
        }
        return;
    }
    if !inner.is_empty() {
        out.push(inner.to_string());
    }
}

fn collect_item_attrs(source: &str, file: &File, cfg: Option<&[(String, Option<String>)]>, node: u32) -> Vec<String> {
    let mut out = Vec::new();
    for child in children_of(file, node) {
        if file.ast.kind[child as usize] != N::Attr {
            continue;
        }
        let text = node_text(source, file, child);
        let inner = text
            .trim()
            .strip_prefix("#[")
            .or_else(|| text.trim().strip_prefix("#!["))
            .and_then(|s| s.strip_suffix(']'))
            .unwrap_or(text);
        expand_attr_inners(inner, cfg, &mut out);
    }
    out
}

fn extract_derives_from_attr(inner: &str, cfg: Option<&[(String, Option<String>)]>, out: &mut Vec<String>) {
    let inner = inner.trim();
    if let Some(rest) = inner.strip_prefix("cfg_attr")
        && let Some(open) = rest.find('(')
        && let Some(close) = matching_paren_byte(rest, open)
    {
        let parts = split_top_level_commas(&rest[open + 1..close]);
        if parts.len() >= 2 && eval_cfg_str(parts[0], cfg) {
            for attr_part in &parts[1..] {
                extract_derives_from_attr(attr_part, cfg, out);
            }
        }
        return;
    }
    if let Some(open) = inner.find('(')
        && let Some(close) = matching_paren_byte(inner, open)
    {
        let head = inner[..open].trim();
        let last = head.rsplit("::").next().unwrap_or(head).trim();
        if last == "derive" {
            push_derive_list(&inner[open + 1..close], out);
        }
    }
}

fn collect_derive_traits(source: &str, file: &File, cfg: Option<&[(String, Option<String>)]>, node: u32) -> Vec<String> {
    let mut out = Vec::new();
    for child in children_of(file, node) {
        if file.ast.kind[child as usize] != N::Attr {
            continue;
        }
        let text = node_text(source, file, child);
        let inner = text
            .trim()
            .strip_prefix("#[")
            .or_else(|| text.trim().strip_prefix("#!["))
            .and_then(|s| s.strip_suffix(']'))
            .unwrap_or(text);
        extract_derives_from_attr(inner, cfg, &mut out);
    }
    out
}

fn parse_generics(source: &str, file: &File, node: u32) -> GenericSpec {
    let mut raw_params = Vec::new();
    let mut lifetime_params = Vec::new();
    let mut type_params = Vec::new();
    let mut arg_names = Vec::new();
    let mut where_clause = String::new();
    for child in children_of(file, node) {
        match file.ast.kind[child as usize] {
            N::Generics => {
                for gp in children_of(file, child) {
                    let txt = node_text(source, file, gp);
                    if txt.is_empty() {
                        continue;
                    }
                    match file.ast.kind[gp as usize] {
                        N::LifetimeParam => {
                            let lt = txt.split(':').next().unwrap_or(txt).trim().to_string();
                            raw_params.push(txt.to_string());
                            lifetime_params.push(lt.clone());
                            arg_names.push(lt);
                        }
                        N::TypeParam => {
                            let clean = split_top_level_eq(txt);
                            let pname = clean.split(':').next().unwrap_or(clean).trim().to_string();
                            raw_params.push(clean.to_string());
                            type_params.push(pname.clone());
                            arg_names.push(pname);
                        }
                        N::ConstParam => {
                            let clean = split_top_level_eq(txt);
                            let after_const = clean.strip_prefix("const").unwrap_or(clean).trim();
                            let cname = after_const.split(':').next().unwrap_or(after_const).trim().to_string();
                            raw_params.push(clean.to_string());
                            arg_names.push(cname);
                        }
                        _ => {}
                    }
                }
            }
            N::WhereClause => {
                where_clause = node_text(source, file, child).to_string();
            }
            _ => {}
        }
    }
    GenericSpec {
        raw_params,
        lifetime_params,
        type_params,
        arg_names,
        where_clause,
    }
}

fn parse_named_field(source: &str, file: &File, cfg: Option<&[(String, Option<String>)]>, field_node: u32) -> Option<FieldDetail> {
    let lo = file.ast.lo[field_node as usize] as usize;
    let hi = file.ast.hi[field_node as usize] as usize;
    let mut attr_hi = lo;
    let mut attrs = Vec::new();
    for ch in children_of(file, field_node) {
        if file.ast.kind[ch as usize] == N::Attr {
            let txt = node_text(source, file, ch);
            let inner = txt.trim_start_matches("#[").trim_end_matches(']').trim();
            expand_attr_inners(inner, cfg, &mut attrs);
            let ahi = file.ast.hi[ch as usize] as usize;
            if ahi > attr_hi {
                attr_hi = ahi;
            }
        }
    }
    let colon = (attr_hi..hi).find(|&t| file.tokens.kind[t] == T::Colon)?;
    if colon <= attr_hi || !file.tokens.kind[colon - 1].is_ident_like() {
        return None;
    }
    let name = tok_text(source, file, colon - 1).to_string();
    let ty = if colon + 1 < hi {
        let s = file.tokens.start[colon + 1] as usize;
        let e = file.tokens.end[hi - 1] as usize;
        source[s..e].trim().to_string()
    } else {
        String::new()
    };
    Some(FieldDetail {
        name: Some(name),
        ty,
        attrs,
    })
}

fn parse_tuple_field(source: &str, file: &File, cfg: Option<&[(String, Option<String>)]>, field_node: u32) -> FieldDetail {
    let lo = file.ast.lo[field_node as usize] as usize;
    let hi = file.ast.hi[field_node as usize] as usize;
    let mut attr_hi = lo;
    let mut attrs = Vec::new();
    for ch in children_of(file, field_node) {
        if file.ast.kind[ch as usize] == N::Attr {
            let txt = node_text(source, file, ch);
            let inner = txt.trim_start_matches("#[").trim_end_matches(']').trim();
            expand_attr_inners(inner, cfg, &mut attrs);
            let ahi = file.ast.hi[ch as usize] as usize;
            if ahi > attr_hi {
                attr_hi = ahi;
            }
        }
    }
    let mut cur = attr_hi;
    if cur < hi && file.tokens.kind[cur] == T::KwPub {
        cur += 1;
        if cur < hi && file.tokens.kind[cur] == T::OpenParen {
            let mut depth = 0usize;
            while cur < hi {
                if file.tokens.kind[cur].is_open() {
                    depth += 1;
                } else if file.tokens.kind[cur].is_close() {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        cur += 1;
                        break;
                    }
                }
                cur += 1;
            }
        }
    }
    let ty = if cur < hi {
        let s = file.tokens.start[cur] as usize;
        let e = file.tokens.end[hi - 1] as usize;
        source[s..e].trim().to_string()
    } else {
        String::new()
    };
    FieldDetail { name: None, ty, attrs }
}

fn parse_struct_fields_detail(
    source: &str,
    file: &File,
    src: &crate::syn::Src,
    cfg: Option<&[(String, Option<String>)]>,
    node: u32,
) -> (FieldsShape, FieldsDetail) {
    let mut named = Vec::new();
    let mut tuple = Vec::new();
    for child in children_of(file, node) {
        match file.ast.kind[child as usize] {
            N::NamedField => {
                if crate::collect::cfg_off(src, cfg, child) {
                    continue;
                }
                if let Some(f) = parse_named_field(source, file, cfg, child) {
                    named.push(f);
                }
            }
            N::TupleField => {
                if crate::collect::cfg_off(src, cfg, child) {
                    continue;
                }
                tuple.push(parse_tuple_field(source, file, cfg, child));
            }
            _ => {}
        }
    }
    if !named.is_empty() {
        let names = named.iter().filter_map(|f| f.name.clone()).collect();
        (FieldsShape::Named(names), FieldsDetail::Named(named))
    } else if !tuple.is_empty() {
        (FieldsShape::Tuple(tuple.len()), FieldsDetail::Tuple(tuple))
    } else {
        let lo = file.ast.lo[node as usize] as usize;
        let hi = file.ast.hi[node as usize] as usize;
        let start = (lo..hi).find(|&t| file.tokens.kind[t] == T::KwStruct).map(|t| t + 1).unwrap_or(lo);
        let mut has_brace = false;
        let mut has_paren = false;
        let mut depth = 0i32;
        for &tk in file.tokens.kind.iter().take(hi).skip(start) {
            match tk {
                T::Lt => depth += 1,
                T::Gt => depth -= 1,
                T::OpenBrace if depth <= 0 => {
                    has_brace = true;
                    break;
                }
                T::OpenParen if depth <= 0 => {
                    has_paren = true;
                    break;
                }
                _ => {}
            }
        }
        if has_brace {
            (FieldsShape::Named(Vec::new()), FieldsDetail::Named(Vec::new()))
        } else if has_paren {
            (FieldsShape::Tuple(0), FieldsDetail::Tuple(Vec::new()))
        } else {
            (FieldsShape::Unit, FieldsDetail::Unit)
        }
    }
}

fn parse_enum_variants(
    source: &str,
    file: &File,
    src: &crate::syn::Src,
    cfg: Option<&[(String, Option<String>)]>,
    node: u32,
) -> Vec<VariantSpec> {
    let mut out = Vec::new();
    for child in children_of(file, node) {
        if file.ast.kind[child as usize] != N::Variant {
            continue;
        }
        if crate::collect::cfg_off(src, cfg, child) {
            continue;
        }
        let mut is_default = false;
        let mut named = Vec::new();
        let mut tuple = Vec::new();
        let mut attrs = Vec::new();
        let mut attr_hi = file.ast.lo[child as usize] as usize;
        for vc in children_of(file, child) {
            match file.ast.kind[vc as usize] {
                N::Attr => {
                    let txt = node_text(source, file, vc);
                    let inner = txt.trim_start_matches("#[").trim_end_matches(']').trim();
                    if inner == "default" || inner.ends_with("::default") {
                        is_default = true;
                    }
                    expand_attr_inners(inner, cfg, &mut attrs);
                    let ahi = file.ast.hi[vc as usize] as usize;
                    if ahi > attr_hi {
                        attr_hi = ahi;
                    }
                }
                N::NamedField => {
                    if crate::collect::cfg_off(src, cfg, vc) {
                        continue;
                    }
                    if let Some(f) = parse_named_field(source, file, cfg, vc) {
                        named.push(f);
                    }
                }
                N::TupleField => {
                    if crate::collect::cfg_off(src, cfg, vc) {
                        continue;
                    }
                    tuple.push(parse_tuple_field(source, file, cfg, vc));
                }
                _ => {}
            }
        }
        let hi = file.ast.hi[child as usize] as usize;
        let Some(name_tok) = (attr_hi..hi).find(|&t| file.tokens.kind[t].is_ident_like()) else {
            continue;
        };
        let vname = tok_text(source, file, name_tok).to_string();
        let (fields, detail) = if !named.is_empty() {
            let names = named.iter().filter_map(|f| f.name.clone()).collect();
            (FieldsShape::Named(names), FieldsDetail::Named(named))
        } else if !tuple.is_empty() {
            (FieldsShape::Tuple(tuple.len()), FieldsDetail::Tuple(tuple))
        } else if name_tok + 1 < hi && file.tokens.kind[name_tok + 1] == T::OpenBrace {
            (FieldsShape::Named(Vec::new()), FieldsDetail::Named(Vec::new()))
        } else if name_tok + 1 < hi && file.tokens.kind[name_tok + 1] == T::OpenParen {
            (FieldsShape::Tuple(0), FieldsDetail::Tuple(Vec::new()))
        } else {
            (FieldsShape::Unit, FieldsDetail::Unit)
        };
        let mut discriminant = None;
        if matches!(fields, FieldsShape::Unit)
            && let Some(eq_tok) = (name_tok + 1..hi).find(|&t| file.tokens.kind[t] == T::Eq)
            && eq_tok + 1 < hi
        {
            let neg = file.tokens.kind[eq_tok + 1] == T::Minus;
            let num_tok = if neg { eq_tok + 2 } else { eq_tok + 1 };
            if num_tok < hi && file.tokens.kind[num_tok] == T::Int {
                let raw = tok_text(source, file, num_tok).replace('_', "");
                let stripped = raw
                    .trim_end_matches(|c: char| c.is_ascii_alphabetic() || c == 'u' || c == 'i')
                    .trim_end_matches("u8")
                    .trim_end_matches("i8")
                    .trim_end_matches("u16")
                    .trim_end_matches("i16")
                    .trim_end_matches("u32")
                    .trim_end_matches("i32")
                    .trim_end_matches("u64")
                    .trim_end_matches("i64")
                    .trim_end_matches("usize")
                    .trim_end_matches("isize");
                let parsed = if let Some(h) = stripped.strip_prefix("0x").or_else(|| stripped.strip_prefix("0X")) {
                    i128::from_str_radix(h, 16).ok()
                } else if let Some(b) = stripped.strip_prefix("0b").or_else(|| stripped.strip_prefix("0B")) {
                    i128::from_str_radix(b, 2).ok()
                } else if let Some(o) = stripped.strip_prefix("0o").or_else(|| stripped.strip_prefix("0O")) {
                    i128::from_str_radix(o, 8).ok()
                } else {
                    stripped.parse::<i128>().ok()
                };
                if let Some(v) = parsed {
                    discriminant = Some(if neg { -v } else { v });
                }
            }
        }
        out.push(VariantSpec {
            name: vname,
            fields,
            detail,
            attrs,
            is_default,
            discriminant,
        });
    }
    out
}

fn impl_header(generics: &GenericSpec, trait_path: &str, name: &str, extra_bound: &str) -> String {
    let gen_str = if generics.raw_params.is_empty() {
        String::new()
    } else {
        format!("<{}>", generics.raw_params.join(", "))
    };
    let args_str = if generics.arg_names.is_empty() {
        String::new()
    } else {
        format!("<{}>", generics.arg_names.join(", "))
    };
    let mut preds: Vec<String> = Vec::new();
    if !generics.where_clause.is_empty() {
        let trimmed = generics
            .where_clause
            .strip_prefix("where")
            .unwrap_or(&generics.where_clause)
            .trim()
            .trim_end_matches(',');
        if !trimmed.is_empty() {
            preds.push(trimmed.to_string());
        }
    }
    for tp in &generics.type_params {
        preds.push(format!("{tp}: {extra_bound}"));
    }
    if preds.is_empty() {
        format!("impl{gen_str} {trait_path} for {name}{args_str}")
    } else {
        format!("impl{gen_str} {trait_path} for {name}{args_str} where {}", preds.join(", "))
    }
}

fn emit_struct_derive(out: &mut String, tr: &str, name: &str, generics: &GenericSpec, fields: &FieldsShape, has_copy: bool) {
    match tr {
        "Copy" => {
            let hdr = impl_header(generics, "core::marker::Copy", name, "core::marker::Copy");
            out.push_str(&format!("{hdr} {{}}\n"));
        }
        "Eq" => {
            let hdr = impl_header(generics, "core::cmp::Eq", name, "core::cmp::Eq");
            out.push_str(&format!("{hdr} {{}}\n"));
        }
        "Default" => {
            let hdr = impl_header(generics, "core::default::Default", name, "core::default::Default");
            let body = match fields {
                FieldsShape::Unit => "Self".to_string(),
                FieldsShape::Tuple(n) => {
                    let items: Vec<&str> = vec!["core::default::Default::default()"; *n];
                    format!("Self({})", items.join(", "))
                }
                FieldsShape::Named(fs) => {
                    let items: Vec<String> = fs.iter().map(|f| format!("{f}: core::default::Default::default()")).collect();
                    format!("Self {{ {} }}", items.join(", "))
                }
            };
            out.push_str(&format!("{hdr} {{ fn default() -> Self {{ {body} }} }}\n"));
        }
        "Clone" => {
            let hdr = impl_header(generics, "core::clone::Clone", name, "core::clone::Clone");
            let body = if has_copy && generics.type_params.is_empty() {
                "*self".to_string()
            } else {
                match fields {
                    FieldsShape::Unit => "Self".to_string(),
                    FieldsShape::Tuple(n) => {
                        let items: Vec<String> = (0..*n).map(|i| format!("core::clone::Clone::clone(&self.{i})")).collect();
                        format!("Self({})", items.join(", "))
                    }
                    FieldsShape::Named(fs) => {
                        let items: Vec<String> = fs.iter().map(|f| format!("{f}: core::clone::Clone::clone(&self.{f})")).collect();
                        format!("Self {{ {} }}", items.join(", "))
                    }
                }
            };
            out.push_str(&format!("{hdr} {{ fn clone(&self) -> Self {{ {body} }} }}\n"));
        }
        "PartialEq" => {
            let hdr = impl_header(generics, "core::cmp::PartialEq", name, "core::cmp::PartialEq");
            let body = match fields {
                FieldsShape::Unit | FieldsShape::Tuple(0) => "true".to_string(),
                FieldsShape::Named(fs) if fs.is_empty() => "true".to_string(),
                FieldsShape::Tuple(n) => {
                    let checks: Vec<String> = (0..*n)
                        .map(|i| format!("core::cmp::PartialEq::eq(&self.{i}, &other.{i})"))
                        .collect();
                    checks.join(" && ")
                }
                FieldsShape::Named(fs) => {
                    let checks: Vec<String> = fs
                        .iter()
                        .map(|f| format!("core::cmp::PartialEq::eq(&self.{f}, &other.{f})"))
                        .collect();
                    checks.join(" && ")
                }
            };
            out.push_str(&format!("{hdr} {{ fn eq(&self, other: &Self) -> bool {{ {body} }} }}\n"));
        }
        "PartialOrd" => {
            let hdr = impl_header(generics, "core::cmp::PartialOrd", name, "core::cmp::PartialOrd");
            let mut body = String::new();
            match fields {
                FieldsShape::Unit => {}
                FieldsShape::Tuple(n) => {
                    for i in 0..*n {
                        body.push_str(&format!(
                            "match core::cmp::PartialOrd::partial_cmp(&self.{i}, &other.{i}) {{ core::option::Option::Some(core::cmp::Ordering::Equal) => {{}} __ord => return __ord, }} "
                        ));
                    }
                }
                FieldsShape::Named(fs) => {
                    for f in fs {
                        body.push_str(&format!(
                            "match core::cmp::PartialOrd::partial_cmp(&self.{f}, &other.{f}) {{ core::option::Option::Some(core::cmp::Ordering::Equal) => {{}} __ord => return __ord, }} "
                        ));
                    }
                }
            }
            body.push_str("core::option::Option::Some(core::cmp::Ordering::Equal)");
            out.push_str(&format!(
                "{hdr} {{ fn partial_cmp(&self, other: &Self) -> core::option::Option<core::cmp::Ordering> {{ {body} }} }}\n"
            ));
        }
        "Ord" => {
            let hdr = impl_header(generics, "core::cmp::Ord", name, "core::cmp::Ord");
            let mut body = String::new();
            match fields {
                FieldsShape::Unit => {}
                FieldsShape::Tuple(n) => {
                    for i in 0..*n {
                        body.push_str(&format!(
                            "match core::cmp::Ord::cmp(&self.{i}, &other.{i}) {{ core::cmp::Ordering::Equal => {{}} __ord => return __ord, }} "
                        ));
                    }
                }
                FieldsShape::Named(fs) => {
                    for f in fs {
                        body.push_str(&format!(
                            "match core::cmp::Ord::cmp(&self.{f}, &other.{f}) {{ core::cmp::Ordering::Equal => {{}} __ord => return __ord, }} "
                        ));
                    }
                }
            }
            body.push_str("core::cmp::Ordering::Equal");
            out.push_str(&format!(
                "{hdr} {{ fn cmp(&self, other: &Self) -> core::cmp::Ordering {{ {body} }} }}\n"
            ));
        }
        "Hash" => {
            let hdr = impl_header(generics, "core::hash::Hash", name, "core::hash::Hash");
            let mut body = String::new();
            match fields {
                FieldsShape::Unit => {}
                FieldsShape::Tuple(n) => {
                    for i in 0..*n {
                        body.push_str(&format!("core::hash::Hash::hash(&self.{i}, __state); "));
                    }
                }
                FieldsShape::Named(fs) => {
                    for f in fs {
                        body.push_str(&format!("core::hash::Hash::hash(&self.{f}, __state); "));
                    }
                }
            }
            out.push_str(&format!(
                "{hdr} {{ fn hash<__H: core::hash::Hasher>(&self, __state: &mut __H) {{ {body} }} }}\n"
            ));
        }
        "Debug" => {
            let hdr = impl_header(generics, "core::fmt::Debug", name, "core::fmt::Debug");
            let dname = clean_ident(name);
            let body = match fields {
                FieldsShape::Unit | FieldsShape::Tuple(0) => format!("__f.write_str(\"{dname}\")"),
                FieldsShape::Named(fs) if fs.is_empty() => format!("__f.write_str(\"{dname}\")"),
                FieldsShape::Tuple(n) => {
                    let mut s = format!("__f.write_str(\"{dname}(\")?; ");
                    for i in 0..*n {
                        if i > 0 {
                            s.push_str("__f.write_str(\", \")?; ");
                        }
                        s.push_str(&format!("core::fmt::Debug::fmt(&self.{i}, __f)?; "));
                    }
                    s.push_str("__f.write_str(\")\")");
                    s
                }
                FieldsShape::Named(fs) => {
                    let mut s = format!("__f.write_str(\"{dname} {{ \")?; ");
                    for (i, f) in fs.iter().enumerate() {
                        if i > 0 {
                            s.push_str("__f.write_str(\", \")?; ");
                        }
                        let df = clean_ident(f);
                        s.push_str(&format!("__f.write_str(\"{df}: \")?; core::fmt::Debug::fmt(&self.{f}, __f)?; "));
                    }
                    s.push_str("__f.write_str(\" }\")");
                    s
                }
            };
            out.push_str(&format!(
                "{hdr} {{ fn fmt(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ {body} }} }}\n"
            ));
        }
        _ => {}
    }
}

fn emit_enum_derive(out: &mut String, tr: &str, name: &str, generics: &GenericSpec, variants: &[VariantSpec], has_copy: bool) {
    match tr {
        "Copy" => {
            let hdr = impl_header(generics, "core::marker::Copy", name, "core::marker::Copy");
            out.push_str(&format!("{hdr} {{}}\n"));
        }
        "Eq" => {
            let hdr = impl_header(generics, "core::cmp::Eq", name, "core::cmp::Eq");
            out.push_str(&format!("{hdr} {{}}\n"));
        }
        "Default" => {
            let Some(v) = variants.iter().find(|v| v.is_default) else {
                return;
            };
            let hdr = impl_header(generics, "core::default::Default", name, "core::default::Default");
            let body = match &v.fields {
                FieldsShape::Unit => format!("Self::{}", v.name),
                FieldsShape::Tuple(n) => {
                    let items: Vec<&str> = vec!["core::default::Default::default()"; *n];
                    format!("Self::{}({})", v.name, items.join(", "))
                }
                FieldsShape::Named(fs) => {
                    let items: Vec<String> = fs.iter().map(|f| format!("{f}: core::default::Default::default()")).collect();
                    format!("Self::{} {{ {} }}", v.name, items.join(", "))
                }
            };
            out.push_str(&format!("{hdr} {{ fn default() -> Self {{ {body} }} }}\n"));
        }
        "Clone" => {
            let hdr = impl_header(generics, "core::clone::Clone", name, "core::clone::Clone");
            if has_copy && generics.type_params.is_empty() {
                out.push_str(&format!("{hdr} {{ fn clone(&self) -> Self {{ *self }} }}\n"));
                return;
            }
            if variants.is_empty() {
                out.push_str(&format!("{hdr} {{ fn clone(&self) -> Self {{ match *self {{}} }} }}\n"));
                return;
            }
            let mut arms = Vec::new();
            for v in variants {
                match &v.fields {
                    FieldsShape::Unit => arms.push(format!("Self::{} => Self::{}", v.name, v.name)),
                    FieldsShape::Tuple(0) => arms.push(format!("Self::{}() => Self::{}()", v.name, v.name)),
                    FieldsShape::Tuple(n) => {
                        let pats: Vec<String> = (0..*n).map(|i| format!("__f{i}")).collect();
                        let exprs: Vec<String> = (0..*n).map(|i| format!("core::clone::Clone::clone(__f{i})")).collect();
                        arms.push(format!(
                            "Self::{}({}) => Self::{}({})",
                            v.name,
                            pats.join(", "),
                            v.name,
                            exprs.join(", ")
                        ));
                    }
                    FieldsShape::Named(fs) if fs.is_empty() => {
                        arms.push(format!("Self::{} {{}} => Self::{} {{}}", v.name, v.name));
                    }
                    FieldsShape::Named(fs) => {
                        let pats: Vec<String> = fs.iter().map(|f| format!("{f}: __f_{}", clean_ident(f))).collect();
                        let exprs: Vec<String> = fs
                            .iter()
                            .map(|f| format!("{f}: core::clone::Clone::clone(__f_{})", clean_ident(f)))
                            .collect();
                        arms.push(format!(
                            "Self::{} {{ {} }} => Self::{} {{ {} }}",
                            v.name,
                            pats.join(", "),
                            v.name,
                            exprs.join(", ")
                        ));
                    }
                }
            }
            out.push_str(&format!(
                "{hdr} {{ fn clone(&self) -> Self {{ match self {{ {} }} }} }}\n",
                arms.join(", ")
            ));
        }
        "PartialEq" => {
            let hdr = impl_header(generics, "core::cmp::PartialEq", name, "core::cmp::PartialEq");
            if variants.is_empty() {
                out.push_str(&format!("{hdr} {{ fn eq(&self, _other: &Self) -> bool {{ match *self {{}} }} }}\n"));
                return;
            }
            let mut arms = Vec::new();
            for v in variants {
                match &v.fields {
                    FieldsShape::Unit => arms.push(format!("(Self::{}, Self::{}) => true", v.name, v.name)),
                    FieldsShape::Tuple(0) => arms.push(format!("(Self::{}(), Self::{}()) => true", v.name, v.name)),
                    FieldsShape::Tuple(n) => {
                        let pa: Vec<String> = (0..*n).map(|i| format!("__a{i}")).collect();
                        let pb: Vec<String> = (0..*n).map(|i| format!("__b{i}")).collect();
                        let eqs: Vec<String> = (0..*n).map(|i| format!("core::cmp::PartialEq::eq(__a{i}, __b{i})")).collect();
                        arms.push(format!(
                            "(Self::{}({}), Self::{}({})) => {}",
                            v.name,
                            pa.join(", "),
                            v.name,
                            pb.join(", "),
                            eqs.join(" && ")
                        ));
                    }
                    FieldsShape::Named(fs) if fs.is_empty() => {
                        arms.push(format!("(Self::{} {{}}, Self::{} {{}}) => true", v.name, v.name));
                    }
                    FieldsShape::Named(fs) => {
                        let pa: Vec<String> = fs.iter().map(|f| format!("{f}: __a_{}", clean_ident(f))).collect();
                        let pb: Vec<String> = fs.iter().map(|f| format!("{f}: __b_{}", clean_ident(f))).collect();
                        let eqs: Vec<String> = fs
                            .iter()
                            .map(|f| format!("core::cmp::PartialEq::eq(__a_{}, __b_{})", clean_ident(f), clean_ident(f)))
                            .collect();
                        arms.push(format!(
                            "(Self::{} {{ {} }}, Self::{} {{ {} }}) => {}",
                            v.name,
                            pa.join(", "),
                            v.name,
                            pb.join(", "),
                            eqs.join(" && ")
                        ));
                    }
                }
            }
            if variants.len() > 1 {
                arms.push("_ => false".to_string());
            }
            out.push_str(&format!(
                "{hdr} {{ fn eq(&self, other: &Self) -> bool {{ match (self, other) {{ {} }} }} }}\n",
                arms.join(", ")
            ));
        }
        "PartialOrd" => {
            let hdr = impl_header(generics, "core::cmp::PartialOrd", name, "core::cmp::PartialOrd");
            if variants.is_empty() {
                out.push_str(&format!(
                    "{hdr} {{ fn partial_cmp(&self, _other: &Self) -> core::option::Option<core::cmp::Ordering> {{ match *self {{}} }} }}\n"
                ));
                return;
            }
            let has_explicit = variants.iter().any(|v| v.discriminant.is_some());
            let disc_ty = if has_explicit { "i128" } else { "usize" };
            let mut next_disc = 0i128;
            let mut disc_arms = Vec::new();
            for (idx, v) in variants.iter().enumerate() {
                let pat = match &v.fields {
                    FieldsShape::Unit => format!("Self::{}", v.name),
                    FieldsShape::Tuple(_) => format!("Self::{}(..)", v.name),
                    FieldsShape::Named(_) => format!("Self::{} {{ .. }}", v.name),
                };
                if has_explicit {
                    let d = v.discriminant.unwrap_or(next_disc);
                    next_disc = d.wrapping_add(1);
                    disc_arms.push(format!("{pat} => {d}i128"));
                } else {
                    disc_arms.push(format!("{pat} => {idx}usize"));
                }
            }
            let disc = disc_arms.join(", ");
            let mut cmp_arms = Vec::new();
            for v in variants {
                match &v.fields {
                    FieldsShape::Unit | FieldsShape::Tuple(0) => {}
                    FieldsShape::Named(fs) if fs.is_empty() => {}
                    FieldsShape::Tuple(n) => {
                        let pa: Vec<String> = (0..*n).map(|i| format!("__a{i}")).collect();
                        let pb: Vec<String> = (0..*n).map(|i| format!("__b{i}")).collect();
                        let mut body = String::new();
                        for i in 0..*n {
                            body.push_str(&format!(
                                "match core::cmp::PartialOrd::partial_cmp(__a{i}, __b{i}) {{ core::option::Option::Some(core::cmp::Ordering::Equal) => {{}} __ord => return __ord, }} "
                            ));
                        }
                        body.push_str("core::option::Option::Some(core::cmp::Ordering::Equal)");
                        cmp_arms.push(format!(
                            "(Self::{}({}), Self::{}({})) => {{ {body} }}",
                            v.name,
                            pa.join(", "),
                            v.name,
                            pb.join(", ")
                        ));
                    }
                    FieldsShape::Named(fs) => {
                        let pa: Vec<String> = fs.iter().map(|f| format!("{f}: __a_{}", clean_ident(f))).collect();
                        let pb: Vec<String> = fs.iter().map(|f| format!("{f}: __b_{}", clean_ident(f))).collect();
                        let mut body = String::new();
                        for f in fs {
                            let cf = clean_ident(f);
                            body.push_str(&format!(
                                "match core::cmp::PartialOrd::partial_cmp(__a_{cf}, __b_{cf}) {{ core::option::Option::Some(core::cmp::Ordering::Equal) => {{}} __ord => return __ord, }} "
                            ));
                        }
                        body.push_str("core::option::Option::Some(core::cmp::Ordering::Equal)");
                        cmp_arms.push(format!(
                            "(Self::{} {{ {} }}, Self::{} {{ {} }}) => {{ {body} }}",
                            v.name,
                            pa.join(", "),
                            v.name,
                            pb.join(", ")
                        ));
                    }
                }
            }
            cmp_arms.push("_ => core::option::Option::Some(core::cmp::Ordering::Equal)".to_string());
            out.push_str(&format!(
                "{hdr} {{ fn partial_cmp(&self, other: &Self) -> core::option::Option<core::cmp::Ordering> {{ let __d0: {disc_ty} = match self {{ {disc} }}; let __d1: {disc_ty} = match other {{ {disc} }}; match core::cmp::Ord::cmp(&__d0, &__d1) {{ core::cmp::Ordering::Equal => match (self, other) {{ {} }}, __ord => core::option::Option::Some(__ord) }} }} }}\n",
                cmp_arms.join(", ")
            ));
        }
        "Ord" => {
            let hdr = impl_header(generics, "core::cmp::Ord", name, "core::cmp::Ord");
            if variants.is_empty() {
                out.push_str(&format!(
                    "{hdr} {{ fn cmp(&self, _other: &Self) -> core::cmp::Ordering {{ match *self {{}} }} }}\n"
                ));
                return;
            }
            let has_explicit = variants.iter().any(|v| v.discriminant.is_some());
            let disc_ty = if has_explicit { "i128" } else { "usize" };
            let mut next_disc = 0i128;
            let mut disc_arms = Vec::new();
            for (idx, v) in variants.iter().enumerate() {
                let pat = match &v.fields {
                    FieldsShape::Unit => format!("Self::{}", v.name),
                    FieldsShape::Tuple(_) => format!("Self::{}(..)", v.name),
                    FieldsShape::Named(_) => format!("Self::{} {{ .. }}", v.name),
                };
                if has_explicit {
                    let d = v.discriminant.unwrap_or(next_disc);
                    next_disc = d.wrapping_add(1);
                    disc_arms.push(format!("{pat} => {d}i128"));
                } else {
                    disc_arms.push(format!("{pat} => {idx}usize"));
                }
            }
            let disc = disc_arms.join(", ");
            let mut cmp_arms = Vec::new();
            for v in variants {
                match &v.fields {
                    FieldsShape::Unit | FieldsShape::Tuple(0) => {}
                    FieldsShape::Named(fs) if fs.is_empty() => {}
                    FieldsShape::Tuple(n) => {
                        let pa: Vec<String> = (0..*n).map(|i| format!("__a{i}")).collect();
                        let pb: Vec<String> = (0..*n).map(|i| format!("__b{i}")).collect();
                        let mut body = String::new();
                        for i in 0..*n {
                            body.push_str(&format!(
                                "match core::cmp::Ord::cmp(__a{i}, __b{i}) {{ core::cmp::Ordering::Equal => {{}} __ord => return __ord, }} "
                            ));
                        }
                        body.push_str("core::cmp::Ordering::Equal");
                        cmp_arms.push(format!(
                            "(Self::{}({}), Self::{}({})) => {{ {body} }}",
                            v.name,
                            pa.join(", "),
                            v.name,
                            pb.join(", ")
                        ));
                    }
                    FieldsShape::Named(fs) => {
                        let pa: Vec<String> = fs.iter().map(|f| format!("{f}: __a_{}", clean_ident(f))).collect();
                        let pb: Vec<String> = fs.iter().map(|f| format!("{f}: __b_{}", clean_ident(f))).collect();
                        let mut body = String::new();
                        for f in fs {
                            let cf = clean_ident(f);
                            body.push_str(&format!(
                                "match core::cmp::Ord::cmp(__a_{cf}, __b_{cf}) {{ core::cmp::Ordering::Equal => {{}} __ord => return __ord, }} "
                            ));
                        }
                        body.push_str("core::cmp::Ordering::Equal");
                        cmp_arms.push(format!(
                            "(Self::{} {{ {} }}, Self::{} {{ {} }}) => {{ {body} }}",
                            v.name,
                            pa.join(", "),
                            v.name,
                            pb.join(", ")
                        ));
                    }
                }
            }
            cmp_arms.push("_ => core::cmp::Ordering::Equal".to_string());
            out.push_str(&format!(
                "{hdr} {{ fn cmp(&self, other: &Self) -> core::cmp::Ordering {{ let __d0: {disc_ty} = match self {{ {disc} }}; let __d1: {disc_ty} = match other {{ {disc} }}; match core::cmp::Ord::cmp(&__d0, &__d1) {{ core::cmp::Ordering::Equal => match (self, other) {{ {} }}, __ord => __ord }} }} }}\n",
                cmp_arms.join(", ")
            ));
        }
        "Hash" => {
            let hdr = impl_header(generics, "core::hash::Hash", name, "core::hash::Hash");
            if variants.is_empty() {
                out.push_str(&format!(
                    "{hdr} {{ fn hash<__H: core::hash::Hasher>(&self, _state: &mut __H) {{ match *self {{}} }} }}\n"
                ));
                return;
            }
            let mut arms = Vec::new();
            for (idx, v) in variants.iter().enumerate() {
                match &v.fields {
                    FieldsShape::Unit => {
                        arms.push(format!("Self::{} => core::hash::Hash::hash(&{idx}usize, __state)", v.name));
                    }
                    FieldsShape::Tuple(0) => {
                        arms.push(format!("Self::{}() => core::hash::Hash::hash(&{idx}usize, __state)", v.name));
                    }
                    FieldsShape::Named(fs) if fs.is_empty() => {
                        arms.push(format!("Self::{} {{}} => core::hash::Hash::hash(&{idx}usize, __state)", v.name));
                    }
                    FieldsShape::Tuple(n) => {
                        let pats: Vec<String> = (0..*n).map(|i| format!("__f{i}")).collect();
                        let mut body = format!("core::hash::Hash::hash(&{idx}usize, __state); ");
                        for i in 0..*n {
                            body.push_str(&format!("core::hash::Hash::hash(__f{i}, __state); "));
                        }
                        arms.push(format!("Self::{}({}) => {{ {body} }}", v.name, pats.join(", ")));
                    }
                    FieldsShape::Named(fs) => {
                        let pats: Vec<String> = fs.iter().map(|f| format!("{f}: __f_{}", clean_ident(f))).collect();
                        let mut body = format!("core::hash::Hash::hash(&{idx}usize, __state); ");
                        for f in fs {
                            body.push_str(&format!("core::hash::Hash::hash(__f_{}, __state); ", clean_ident(f)));
                        }
                        arms.push(format!("Self::{} {{ {} }} => {{ {body} }}", v.name, pats.join(", ")));
                    }
                }
            }
            out.push_str(&format!(
                "{hdr} {{ fn hash<__H: core::hash::Hasher>(&self, __state: &mut __H) {{ match self {{ {} }} }} }}\n",
                arms.join(", ")
            ));
        }
        "Debug" => {
            let hdr = impl_header(generics, "core::fmt::Debug", name, "core::fmt::Debug");
            if variants.is_empty() {
                out.push_str(&format!(
                    "{hdr} {{ fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ match *self {{}} }} }}\n"
                ));
                return;
            }
            let mut arms = Vec::new();
            for v in variants {
                let dv = clean_ident(&v.name);
                match &v.fields {
                    FieldsShape::Unit => {
                        arms.push(format!("Self::{} => __f.write_str(\"{dv}\")", v.name));
                    }
                    FieldsShape::Tuple(0) => {
                        arms.push(format!("Self::{}() => __f.write_str(\"{dv}\")", v.name));
                    }
                    FieldsShape::Named(fs) if fs.is_empty() => {
                        arms.push(format!("Self::{} {{}} => __f.write_str(\"{dv}\")", v.name));
                    }
                    FieldsShape::Tuple(n) => {
                        let pats: Vec<String> = (0..*n).map(|i| format!("__f{i}")).collect();
                        let mut body = format!("__f.write_str(\"{dv}(\")?; ");
                        for i in 0..*n {
                            if i > 0 {
                                body.push_str("__f.write_str(\", \")?; ");
                            }
                            body.push_str(&format!("core::fmt::Debug::fmt(__f{i}, __f)?; "));
                        }
                        body.push_str("__f.write_str(\")\")");
                        arms.push(format!("Self::{}({}) => {{ {body} }}", v.name, pats.join(", ")));
                    }
                    FieldsShape::Named(fs) => {
                        let pats: Vec<String> = fs.iter().map(|f| format!("{f}: __f_{}", clean_ident(f))).collect();
                        let mut body = format!("__f.write_str(\"{dv} {{ \")?; ");
                        for (i, f) in fs.iter().enumerate() {
                            if i > 0 {
                                body.push_str("__f.write_str(\", \")?; ");
                            }
                            let cf = clean_ident(f);
                            body.push_str(&format!("__f.write_str(\"{cf}: \")?; core::fmt::Debug::fmt(__f_{cf}, __f)?; "));
                        }
                        body.push_str("__f.write_str(\" }\")");
                        arms.push(format!("Self::{} {{ {} }} => {{ {body} }}", v.name, pats.join(", ")));
                    }
                }
            }
            out.push_str(&format!(
                "{hdr} {{ fn fmt(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ match self {{ {} }} }} }}\n",
                arms.join(", ")
            ));
        }
        _ => {}
    }
}

fn emit_standalone_struct_derive(out: &mut String, tr: &str, name: &str, generics: &GenericSpec, fields: &FieldsShape) {
    match tr {
        "PartialEq" => {
            let hdr = impl_header(generics, "crate::__sa_rt::SaEq", name, "crate::__sa_rt::SaEq");
            let body = match fields {
                FieldsShape::Unit | FieldsShape::Tuple(0) => "true".to_string(),
                FieldsShape::Named(fs) if fs.is_empty() => "true".to_string(),
                FieldsShape::Tuple(n) => (0..*n)
                    .map(|i| format!("crate::__sa_rt::SaEq::sa_eq(&self.{i}, &other.{i})"))
                    .collect::<Vec<_>>()
                    .join(" && "),
                FieldsShape::Named(fs) => fs
                    .iter()
                    .map(|f| format!("crate::__sa_rt::SaEq::sa_eq(&self.{f}, &other.{f})"))
                    .collect::<Vec<_>>()
                    .join(" && "),
            };
            out.push_str(&format!("{hdr} {{ fn sa_eq(&self, other: &Self) -> bool {{ {body} }} }}\n"));
        }
        "Debug" => {
            let hdr = impl_header(generics, "crate::__sa_rt::SaDebug", name, "crate::__sa_rt::SaDebug");
            let body = match fields {
                FieldsShape::Unit | FieldsShape::Tuple(0) => format!("__out.push_str({name:?});"),
                FieldsShape::Named(fs) if fs.is_empty() => format!("__out.push_str({name:?});"),
                FieldsShape::Tuple(n) => {
                    let mut s = format!("__out.push_str({:?}); ", format!("{name}("));
                    for i in 0..*n {
                        if i > 0 {
                            s.push_str("__out.push_str(\", \"); ");
                        }
                        s.push_str(&format!("crate::__sa_rt::SaDebug::sa_fmt_debug(&self.{i}, __out); "));
                    }
                    s.push_str("__out.push(')');");
                    s
                }
                FieldsShape::Named(fs) => {
                    let mut s = format!("__out.push_str({:?}); ", format!("{name} {{ "));
                    for (idx, f) in fs.iter().enumerate() {
                        if idx > 0 {
                            s.push_str("__out.push_str(\", \"); ");
                        }
                        s.push_str(&format!("__out.push_str({:?}); ", format!("{f}: ")));
                        s.push_str(&format!("crate::__sa_rt::SaDebug::sa_fmt_debug(&self.{f}, __out); "));
                    }
                    s.push_str("__out.push_str(\" }\");");
                    s
                }
            };
            out.push_str(&format!(
                "{hdr} {{ fn sa_fmt_debug(&self, __out: &mut crate::__sa_rt::String) {{ {body} }} }}\n"
            ));
        }
        _ => {}
    }
}

fn emit_standalone_enum_derive(out: &mut String, tr: &str, name: &str, generics: &GenericSpec, variants: &[VariantSpec]) {
    match tr {
        "PartialEq" => {
            let hdr = impl_header(generics, "crate::__sa_rt::SaEq", name, "crate::__sa_rt::SaEq");
            let mut arms = Vec::new();
            for v in variants {
                match &v.fields {
                    FieldsShape::Unit => {
                        arms.push(format!("(Self::{0}, Self::{0}) => true", v.name));
                    }
                    FieldsShape::Tuple(0) => {
                        arms.push(format!("(Self::{0}(), Self::{0}()) => true", v.name));
                    }
                    FieldsShape::Named(fs) if fs.is_empty() => {
                        arms.push(format!("(Self::{0} {{}}, Self::{0} {{}}) => true", v.name));
                    }
                    FieldsShape::Tuple(n) => {
                        let lp: Vec<String> = (0..*n).map(|i| format!("__l{i}")).collect();
                        let rp: Vec<String> = (0..*n).map(|i| format!("__r{i}")).collect();
                        let checks: Vec<String> = (0..*n).map(|i| format!("crate::__sa_rt::SaEq::sa_eq(__l{i}, __r{i})")).collect();
                        arms.push(format!(
                            "(Self::{0}({1}), Self::{0}({2})) => {3}",
                            v.name,
                            lp.join(", "),
                            rp.join(", "),
                            checks.join(" && ")
                        ));
                    }
                    FieldsShape::Named(fs) => {
                        let lp: Vec<String> = fs.iter().map(|f| format!("{f}: __l_{f}")).collect();
                        let rp: Vec<String> = fs.iter().map(|f| format!("{f}: __r_{f}")).collect();
                        let checks: Vec<String> = fs
                            .iter()
                            .map(|f| format!("crate::__sa_rt::SaEq::sa_eq(__l_{f}, __r_{f})"))
                            .collect();
                        arms.push(format!(
                            "(Self::{0} {{ {1} }}, Self::{0} {{ {2} }}) => {3}",
                            v.name,
                            lp.join(", "),
                            rp.join(", "),
                            checks.join(" && ")
                        ));
                    }
                }
            }
            if variants.len() > 1 {
                arms.push("_ => false".to_string());
            }
            let body = if arms.is_empty() {
                "true".to_string()
            } else {
                format!("match (self, other) {{ {} }}", arms.join(", "))
            };
            out.push_str(&format!("{hdr} {{ fn sa_eq(&self, other: &Self) -> bool {{ {body} }} }}\n"));
        }
        "Debug" => {
            let hdr = impl_header(generics, "crate::__sa_rt::SaDebug", name, "crate::__sa_rt::SaDebug");
            let mut arms = Vec::new();
            for v in variants {
                match &v.fields {
                    FieldsShape::Unit => {
                        arms.push(format!("Self::{} => __out.push_str({:?})", v.name, v.name));
                    }
                    FieldsShape::Tuple(0) => {
                        arms.push(format!("Self::{}() => __out.push_str({:?})", v.name, v.name));
                    }
                    FieldsShape::Named(fs) if fs.is_empty() => {
                        arms.push(format!("Self::{} {{}} => __out.push_str({:?})", v.name, v.name));
                    }
                    FieldsShape::Tuple(n) => {
                        let pats: Vec<String> = (0..*n).map(|i| format!("__f{i}")).collect();
                        let mut body = format!("__out.push_str({:?}); ", format!("{}(", v.name));
                        for i in 0..*n {
                            if i > 0 {
                                body.push_str("__out.push_str(\", \"); ");
                            }
                            body.push_str(&format!("crate::__sa_rt::SaDebug::sa_fmt_debug(__f{i}, __out); "));
                        }
                        body.push_str("__out.push(')');");
                        arms.push(format!("Self::{}({}) => {{ {body} }}", v.name, pats.join(", ")));
                    }
                    FieldsShape::Named(fs) => {
                        let pats: Vec<String> = fs.iter().map(|f| format!("{f}: __f_{f}")).collect();
                        let mut body = format!("__out.push_str({:?}); ", format!("{} {{ ", v.name));
                        for (idx, f) in fs.iter().enumerate() {
                            if idx > 0 {
                                body.push_str("__out.push_str(\", \"); ");
                            }
                            body.push_str(&format!("__out.push_str({:?}); ", format!("{f}: ")));
                            body.push_str(&format!("crate::__sa_rt::SaDebug::sa_fmt_debug(__f_{f}, __out); "));
                        }
                        body.push_str("__out.push_str(\" }\");");
                        arms.push(format!("Self::{} {{ {} }} => {{ {body} }}", v.name, pats.join(", ")));
                    }
                }
            }
            out.push_str(&format!(
                "{hdr} {{ fn sa_fmt_debug(&self, __out: &mut crate::__sa_rt::String) {{ match self {{ {} }} }} }}\n",
                arms.join(", ")
            ));
        }
        _ => {}
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RenameRule {
    None,
    LowerCase,
    UpperCase,
    PascalCase,
    CamelCase,
    SnakeCase,
    ScreamingSnakeCase,
    KebabCase,
    ScreamingKebabCase,
}

impl RenameRule {
    fn from_str(s: &str) -> Self {
        match s {
            "lowercase" => Self::LowerCase,
            "UPPERCASE" => Self::UpperCase,
            "PascalCase" => Self::PascalCase,
            "camelCase" => Self::CamelCase,
            "snake_case" => Self::SnakeCase,
            "SCREAMING_SNAKE_CASE" => Self::ScreamingSnakeCase,
            "kebab-case" => Self::KebabCase,
            "SCREAMING-KEBAB-CASE" => Self::ScreamingKebabCase,
            _ => Self::None,
        }
    }

    fn apply_to_variant(self, name: &str) -> String {
        let name = clean_ident(name);
        match self {
            Self::None | Self::PascalCase => name.to_string(),
            Self::LowerCase => name.to_ascii_lowercase(),
            Self::UpperCase => name.to_ascii_uppercase(),
            Self::CamelCase => {
                let mut chars = name.chars();
                match chars.next() {
                    Some(c) => format!("{}{}", c.to_ascii_lowercase(), chars.as_str()),
                    None => String::new(),
                }
            }
            Self::SnakeCase => {
                let mut out = String::with_capacity(name.len() + 4);
                for (i, ch) in name.char_indices() {
                    if i > 0 && ch.is_uppercase() {
                        out.push('_');
                    }
                    out.push(ch.to_ascii_lowercase());
                }
                out
            }
            Self::ScreamingSnakeCase => Self::SnakeCase.apply_to_variant(name).to_ascii_uppercase(),
            Self::KebabCase => Self::SnakeCase.apply_to_variant(name).replace('_', "-"),
            Self::ScreamingKebabCase => Self::ScreamingSnakeCase.apply_to_variant(name).replace('_', "-"),
        }
    }

    fn apply_to_field(self, name: &str) -> String {
        let name = clean_ident(name);
        match self {
            Self::None | Self::LowerCase | Self::SnakeCase => name.to_string(),
            Self::UpperCase | Self::ScreamingSnakeCase => name.to_ascii_uppercase(),
            Self::PascalCase => {
                let mut out = String::with_capacity(name.len());
                let mut cap = true;
                for ch in name.chars() {
                    if ch == '_' {
                        cap = true;
                    } else if cap {
                        out.push(ch.to_ascii_uppercase());
                        cap = false;
                    } else {
                        out.push(ch);
                    }
                }
                out
            }
            Self::CamelCase => {
                let pascal = Self::PascalCase.apply_to_field(name);
                let mut chars = pascal.chars();
                match chars.next() {
                    Some(c) => format!("{}{}", c.to_ascii_lowercase(), chars.as_str()),
                    None => String::new(),
                }
            }
            Self::KebabCase => name.replace('_', "-"),
            Self::ScreamingKebabCase => name.to_ascii_uppercase().replace('_', "-"),
        }
    }
}

#[derive(Clone, Default)]
enum FieldDefault {
    #[default]
    None,
    Default,
    Path(String),
}

struct SerdeContainer {
    crate_path: String,
    rename_ser: Option<String>,
    rename_de: Option<String>,
    rename_all_ser: RenameRule,
    rename_all_de: RenameRule,
    rename_all_fields_ser: RenameRule,
    rename_all_fields_de: RenameRule,
    default: FieldDefault,
    deny_unknown_fields: bool,
    transparent: bool,
    tag: Option<String>,
    content: Option<String>,
    untagged: bool,
    from_ty: Option<String>,
    try_from_ty: Option<String>,
    into_ty: Option<String>,
    bound_ser: Option<String>,
    bound_de: Option<String>,
}

impl Default for SerdeContainer {
    fn default() -> Self {
        Self {
            crate_path: "serde".to_string(),
            rename_ser: None,
            rename_de: None,
            rename_all_ser: RenameRule::None,
            rename_all_de: RenameRule::None,
            rename_all_fields_ser: RenameRule::None,
            rename_all_fields_de: RenameRule::None,
            default: FieldDefault::None,
            deny_unknown_fields: false,
            transparent: false,
            tag: None,
            content: None,
            untagged: false,
            from_ty: None,
            try_from_ty: None,
            into_ty: None,
            bound_ser: None,
            bound_de: None,
        }
    }
}

#[derive(Default)]
struct SerdeField {
    rename_ser: Option<String>,
    rename_de: Option<String>,
    aliases: Vec<String>,
    default: FieldDefault,
    skip_ser: bool,
    skip_de: bool,
    skip_ser_if: Option<String>,
    flatten: bool,
    ser_with: Option<String>,
    de_with: Option<String>,
}

#[derive(Default)]
struct SerdeVariant {
    rename_ser: Option<String>,
    rename_de: Option<String>,
    rename_all_ser: Option<RenameRule>,
    rename_all_de: Option<RenameRule>,
    aliases: Vec<String>,
    skip_ser: bool,
    skip_de: bool,
    other: bool,
    untagged: bool,
    ser_with: Option<String>,
    de_with: Option<String>,
}

fn split_attr_items(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut depth = 0i32;
    let mut in_str = false;
    let mut esc = false;
    for (i, ch) in s.char_indices() {
        if in_str {
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                let piece = s[start..i].trim();
                if !piece.is_empty() {
                    out.push(piece);
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

fn attr_paren_inner<'a>(attr: &'a str, target: &str) -> Option<&'a str> {
    let attr = attr.trim();
    let open = attr.find('(')?;
    let close = matching_paren_byte(attr, open)?;
    let head = attr[..open].trim();
    let last = head.rsplit("::").next().unwrap_or(head).trim();
    if last == target { Some(&attr[open + 1..close]) } else { None }
}

fn parse_kv_str(item: &str) -> Option<(&str, String)> {
    let (k, v) = item.split_once('=')?;
    let val = unescape(v.trim())?;
    Some((k.trim(), val))
}

fn parse_ser_de_nested(item: &str, key: &str) -> Option<(Option<String>, Option<String>)> {
    let rest = item.strip_prefix(key)?.trim();
    let inner = rest.strip_prefix('(')?.strip_suffix(')')?;
    let mut ser = None;
    let mut de = None;
    for sub in split_attr_items(inner) {
        if let Some((sk, sv)) = parse_kv_str(sub) {
            if sk == "serialize" {
                ser = Some(sv);
            } else if sk == "deserialize" {
                de = Some(sv);
            }
        }
    }
    Some((ser, de))
}

fn parse_serde_container(attrs: &[String]) -> SerdeContainer {
    let mut out = SerdeContainer::default();
    for attr in attrs {
        let Some(inner) = attr_paren_inner(attr, "serde") else {
            continue;
        };
        for item in split_attr_items(inner) {
            if item == "default" {
                out.default = FieldDefault::Default;
            } else if item == "deny_unknown_fields" {
                out.deny_unknown_fields = true;
            } else if item == "transparent" {
                out.transparent = true;
            } else if item == "untagged" {
                out.untagged = true;
            } else if let Some((s, d)) = parse_ser_de_nested(item, "rename_all_fields") {
                if let Some(sv) = s {
                    out.rename_all_fields_ser = RenameRule::from_str(&sv);
                }
                if let Some(dv) = d {
                    out.rename_all_fields_de = RenameRule::from_str(&dv);
                }
            } else if let Some((s, d)) = parse_ser_de_nested(item, "rename_all") {
                if let Some(sv) = s {
                    out.rename_all_ser = RenameRule::from_str(&sv);
                }
                if let Some(dv) = d {
                    out.rename_all_de = RenameRule::from_str(&dv);
                }
            } else if let Some((s, d)) = parse_ser_de_nested(item, "rename") {
                if s.is_some() {
                    out.rename_ser = s;
                }
                if d.is_some() {
                    out.rename_de = d;
                }
            } else if let Some((s, d)) = parse_ser_de_nested(item, "bound") {
                if s.is_some() {
                    out.bound_ser = s;
                }
                if d.is_some() {
                    out.bound_de = d;
                }
            } else if let Some((k, v)) = parse_kv_str(item) {
                match k {
                    "crate" => out.crate_path = v,
                    "rename" => {
                        out.rename_ser = Some(v.clone());
                        out.rename_de = Some(v);
                    }
                    "rename_all" => {
                        let r = RenameRule::from_str(&v);
                        out.rename_all_ser = r;
                        out.rename_all_de = r;
                    }
                    "rename_all_fields" => {
                        let r = RenameRule::from_str(&v);
                        out.rename_all_fields_ser = r;
                        out.rename_all_fields_de = r;
                    }
                    "default" => out.default = FieldDefault::Path(v),
                    "tag" => out.tag = Some(v),
                    "content" => out.content = Some(v),
                    "from" => out.from_ty = Some(v),
                    "try_from" => out.try_from_ty = Some(v),
                    "into" => out.into_ty = Some(v),
                    "bound" => {
                        out.bound_ser = Some(v.clone());
                        out.bound_de = Some(v);
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

fn parse_serde_field(attrs: &[String]) -> SerdeField {
    let mut out = SerdeField::default();
    for attr in attrs {
        let Some(inner) = attr_paren_inner(attr, "serde") else {
            continue;
        };
        for item in split_attr_items(inner) {
            if item == "default" {
                out.default = FieldDefault::Default;
            } else if item == "skip" {
                out.skip_ser = true;
                out.skip_de = true;
            } else if item == "skip_serializing" {
                out.skip_ser = true;
            } else if item == "skip_deserializing" {
                out.skip_de = true;
            } else if item == "flatten" {
                out.flatten = true;
            } else if let Some((s, d)) = parse_ser_de_nested(item, "rename") {
                if s.is_some() {
                    out.rename_ser = s;
                }
                if d.is_some() {
                    out.rename_de = d;
                }
            } else if let Some((k, v)) = parse_kv_str(item) {
                match k {
                    "rename" => {
                        out.rename_ser = Some(v.clone());
                        out.rename_de = Some(v);
                    }
                    "alias" => out.aliases.push(v),
                    "default" => out.default = FieldDefault::Path(v),
                    "skip_serializing_if" => out.skip_ser_if = Some(v),
                    "with" => {
                        out.ser_with = Some(format!("{v}::serialize"));
                        out.de_with = Some(format!("{v}::deserialize"));
                    }
                    "serialize_with" => out.ser_with = Some(v),
                    "deserialize_with" => out.de_with = Some(v),
                    _ => {}
                }
            }
        }
    }
    out
}

fn parse_serde_variant(attrs: &[String]) -> SerdeVariant {
    let mut out = SerdeVariant::default();
    for attr in attrs {
        let Some(inner) = attr_paren_inner(attr, "serde") else {
            continue;
        };
        for item in split_attr_items(inner) {
            if item == "skip" {
                out.skip_ser = true;
                out.skip_de = true;
            } else if item == "skip_serializing" {
                out.skip_ser = true;
            } else if item == "skip_deserializing" {
                out.skip_de = true;
            } else if item == "other" {
                out.other = true;
            } else if item == "untagged" {
                out.untagged = true;
            } else if let Some((s, d)) = parse_ser_de_nested(item, "rename_all") {
                if let Some(sv) = s {
                    out.rename_all_ser = Some(RenameRule::from_str(&sv));
                }
                if let Some(dv) = d {
                    out.rename_all_de = Some(RenameRule::from_str(&dv));
                }
            } else if let Some((s, d)) = parse_ser_de_nested(item, "rename") {
                if s.is_some() {
                    out.rename_ser = s;
                }
                if d.is_some() {
                    out.rename_de = d;
                }
            } else if let Some((k, v)) = parse_kv_str(item) {
                match k {
                    "rename" => {
                        out.rename_ser = Some(v.clone());
                        out.rename_de = Some(v);
                    }
                    "rename_all" => {
                        let r = RenameRule::from_str(&v);
                        out.rename_all_ser = Some(r);
                        out.rename_all_de = Some(r);
                    }
                    "alias" => out.aliases.push(v),
                    "with" => {
                        out.ser_with = Some(format!("{v}::serialize"));
                        out.de_with = Some(format!("{v}::deserialize"));
                    }
                    "serialize_with" => out.ser_with = Some(v),
                    "deserialize_with" => out.de_with = Some(v),
                    _ => {}
                }
            }
        }
    }
    out
}

fn serde_ser_header(generics: &GenericSpec, sc: &str, name: &str, custom_bound: Option<&str>) -> String {
    let gen_str = if generics.raw_params.is_empty() {
        String::new()
    } else {
        format!("<{}>", generics.raw_params.join(", "))
    };
    let args_str = if generics.arg_names.is_empty() {
        String::new()
    } else {
        format!("<{}>", generics.arg_names.join(", "))
    };
    let mut preds = Vec::new();
    if !generics.where_clause.is_empty() {
        let trimmed = generics
            .where_clause
            .strip_prefix("where")
            .unwrap_or(&generics.where_clause)
            .trim()
            .trim_end_matches(',');
        if !trimmed.is_empty() {
            preds.push(trimmed.to_string());
        }
    }
    if let Some(b) = custom_bound {
        if !b.trim().is_empty() {
            preds.push(b.trim().to_string());
        }
    } else {
        for tp in &generics.type_params {
            preds.push(format!("{tp}: {sc}::Serialize"));
        }
    }
    if preds.is_empty() {
        format!("impl{gen_str} {sc}::Serialize for {name}{args_str}")
    } else {
        format!("impl{gen_str} {sc}::Serialize for {name}{args_str} where {}", preds.join(", "))
    }
}

fn serde_de_header(generics: &GenericSpec, sc: &str, name: &str, custom_bound: Option<&str>) -> String {
    let mut params = vec!["'__de".to_string()];
    params.extend(generics.raw_params.iter().cloned());
    let gen_str = format!("<{}>", params.join(", "));
    let args_str = if generics.arg_names.is_empty() {
        String::new()
    } else {
        format!("<{}>", generics.arg_names.join(", "))
    };
    let mut preds = Vec::new();
    if !generics.where_clause.is_empty() {
        let trimmed = generics
            .where_clause
            .strip_prefix("where")
            .unwrap_or(&generics.where_clause)
            .trim()
            .trim_end_matches(',');
        if !trimmed.is_empty() {
            preds.push(trimmed.to_string());
        }
    }
    for lt in &generics.lifetime_params {
        if lt != "'static" {
            preds.push(format!("'__de: {lt}"));
        }
    }
    if let Some(b) = custom_bound {
        if !b.trim().is_empty() {
            preds.push(b.trim().to_string());
        }
    } else {
        for tp in &generics.type_params {
            preds.push(format!("{tp}: {sc}::Deserialize<'__de>"));
        }
    }
    if preds.is_empty() {
        format!("impl{gen_str} {sc}::Deserialize<'__de> for {name}{args_str}")
    } else {
        format!(
            "impl{gen_str} {sc}::Deserialize<'__de> for {name}{args_str} where {}",
            preds.join(", ")
        )
    }
}

fn generic_type_expr(name: &str, generics: &GenericSpec) -> String {
    if generics.arg_names.is_empty() {
        name.to_string()
    } else {
        format!("{name}<{}>", generics.arg_names.join(", "))
    }
}

fn qualify_serde_helpers(src: &str, owner: &str) -> String {
    let owner = clean_ident(owner);
    let mut out = String::with_capacity(src.len() + 256);
    let bytes = src.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            out.push('"');
            i += 1;
            while i < bytes.len() {
                let c = bytes[i];
                out.push(c as char);
                i += 1;
                if c == b'\\' && i < bytes.len() {
                    out.push(bytes[i] as char);
                    i += 1;
                } else if c == b'"' {
                    break;
                }
            }
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &src[start..i];
            let qualify = matches!(
                ident,
                "__NrFlatImp"
                    | "__NrFlatMap"
                    | "__NrFlatSer"
                    | "__NrVal"
                    | "__NrValVis"
                    | "__NrValErr"
                    | "__NrSeqDe"
                    | "__NrMapDe"
                    | "__NrVarDe"
                    | "__NrEnumDe"
                    | "__NrValDe"
                    | "__sd_clone_val"
                    | "__NrVar"
                    | "__NrVarVis"
            ) || ident.starts_with("__NrSerWith")
                || ident.starts_with("__NrDeWith")
                || ident.starts_with("__NrAdjTup")
                || ident.starts_with("__NrAdjSt");
            out.push_str(ident);
            if qualify {
                out.push('_');
                out.push_str(owner);
            }
            continue;
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn visitor_decl_and_ctor(vis_name: &str, name: &str, generics: &GenericSpec) -> (String, String, String) {
    let vis_name = format!("{vis_name}_{}", clean_ident(name));
    if generics.raw_params.is_empty() {
        (format!("struct {vis_name};"), vis_name.clone(), vis_name)
    } else {
        let full_ty = generic_type_expr(name, generics);
        let gen_str = generics.raw_params.join(", ");
        let args_str = generics.arg_names.join(", ");
        (
            format!("struct {vis_name}<{gen_str}>(core::marker::PhantomData<{full_ty}>);"),
            format!("{vis_name}<{args_str}>"),
            format!("{vis_name}(core::marker::PhantomData)"),
        )
    }
}

fn emit_ser_with_wrapper(out: &mut String, idx: usize, field_ty: &str, ser_fn: &str, generics: &GenericSpec, sc: &str) -> String {
    let wname = format!("__NrSerWith{idx}");
    let mut params = vec!["'__a".to_string()];
    params.extend(generics.raw_params.iter().cloned());
    let mut args = vec!["'__a".to_string()];
    args.extend(generics.arg_names.iter().cloned());
    let mut preds = Vec::new();
    if !generics.where_clause.is_empty() {
        let trimmed = generics
            .where_clause
            .strip_prefix("where")
            .unwrap_or(&generics.where_clause)
            .trim()
            .trim_end_matches(',');
        if !trimmed.is_empty() {
            preds.push(trimmed.to_string());
        }
    }
    for tp in &generics.type_params {
        preds.push(format!("{tp}: {sc}::Serialize"));
    }
    let wc = if preds.is_empty() {
        String::new()
    } else {
        format!(" where {}", preds.join(", "))
    };
    let phantom = if generics.arg_names.is_empty() {
        String::new()
    } else {
        let pt: Vec<String> = generics
            .lifetime_params
            .iter()
            .map(|lt| format!("&{lt} ()"))
            .chain(generics.type_params.iter().map(|tp| format!("*const {tp}")))
            .collect();
        if pt.is_empty() {
            String::new()
        } else {
            format!(", core::marker::PhantomData<({},)>", pt.join(", "))
        }
    };
    out.push_str(&format!(
        "struct {wname}<{}>(&'__a {field_ty}{phantom}); \
         impl<{}> {sc}::Serialize for {wname}<{}>{wc} {{ \
             fn serialize<__SW: {sc}::Serializer>(&self, __sw: __SW) -> core::result::Result<__SW::Ok, __SW::Error> {{ \
                 {ser_fn}(self.0, __sw) \
             }} \
         }} ",
        params.join(", "),
        params.join(", "),
        args.join(", "),
    ));
    if phantom.is_empty() { wname } else { format!("{wname}_PHANTOM") }
}

fn emit_flat_map_serializer_helper(out: &mut String, sc: &str) {
    let err_flat = format!("core::result::Result::Err(<__E as {sc}::ser::Error>::custom(\"can only flatten structs and maps\"))");
    out.push_str(&format!(
        "struct __NrFlatImp<__E>(core::marker::PhantomData<__E>); \
         impl<__E: {sc}::ser::Error> {sc}::ser::SerializeSeq for __NrFlatImp<__E> {{ \
             type Ok = (); type Error = __E; \
             fn serialize_element<__T: ?Sized + {sc}::Serialize>(&mut self, _: &__T) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn end(self) -> core::result::Result<(), __E> {{ core::result::Result::Ok(()) }} \
         }} \
         impl<__E: {sc}::ser::Error> {sc}::ser::SerializeTuple for __NrFlatImp<__E> {{ \
             type Ok = (); type Error = __E; \
             fn serialize_element<__T: ?Sized + {sc}::Serialize>(&mut self, _: &__T) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn end(self) -> core::result::Result<(), __E> {{ core::result::Result::Ok(()) }} \
         }} \
         impl<__E: {sc}::ser::Error> {sc}::ser::SerializeTupleStruct for __NrFlatImp<__E> {{ \
             type Ok = (); type Error = __E; \
             fn serialize_field<__T: ?Sized + {sc}::Serialize>(&mut self, _: &__T) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn end(self) -> core::result::Result<(), __E> {{ core::result::Result::Ok(()) }} \
         }} \
         impl<__E: {sc}::ser::Error> {sc}::ser::SerializeTupleVariant for __NrFlatImp<__E> {{ \
             type Ok = (); type Error = __E; \
             fn serialize_field<__T: ?Sized + {sc}::Serialize>(&mut self, _: &__T) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn end(self) -> core::result::Result<(), __E> {{ core::result::Result::Ok(()) }} \
         }} \
         impl<__E: {sc}::ser::Error> {sc}::ser::SerializeStructVariant for __NrFlatImp<__E> {{ \
             type Ok = (); type Error = __E; \
             fn serialize_field<__T: ?Sized + {sc}::Serialize>(&mut self, _: &'static str, _: &__T) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn end(self) -> core::result::Result<(), __E> {{ core::result::Result::Ok(()) }} \
         }} \
         struct __NrFlatMap<'__a, __M, __E>(&'__a mut __M, core::marker::PhantomData<__E>); \
         impl<'__a, __E: {sc}::ser::Error, __M: {sc}::ser::SerializeMap<Error = __E>> {sc}::ser::SerializeMap for __NrFlatMap<'__a, __M, __E> {{ \
             type Ok = (); type Error = __E; \
             fn serialize_key<__T: ?Sized + {sc}::Serialize>(&mut self, __k: &__T) -> core::result::Result<(), __E> {{ self.0.serialize_key(__k) }} \
             fn serialize_value<__T: ?Sized + {sc}::Serialize>(&mut self, __v: &__T) -> core::result::Result<(), __E> {{ self.0.serialize_value(__v) }} \
             fn serialize_entry<__K: ?Sized + {sc}::Serialize, __V: ?Sized + {sc}::Serialize>(&mut self, __k: &__K, __v: &__V) -> core::result::Result<(), __E> {{ self.0.serialize_entry(__k, __v) }} \
             fn end(self) -> core::result::Result<(), __E> {{ core::result::Result::Ok(()) }} \
         }} \
         impl<'__a, __E: {sc}::ser::Error, __M: {sc}::ser::SerializeMap<Error = __E>> {sc}::ser::SerializeStruct for __NrFlatMap<'__a, __M, __E> {{ \
             type Ok = (); type Error = __E; \
             fn serialize_field<__T: ?Sized + {sc}::Serialize>(&mut self, __k: &'static str, __v: &__T) -> core::result::Result<(), __E> {{ self.0.serialize_entry(__k, __v) }} \
             fn end(self) -> core::result::Result<(), __E> {{ core::result::Result::Ok(()) }} \
         }} \
         struct __NrFlatSer<'__a, __M, __E>(&'__a mut __M, core::marker::PhantomData<__E>); \
         impl<'__a, __E: {sc}::ser::Error, __M: {sc}::ser::SerializeMap<Error = __E>> {sc}::Serializer for __NrFlatSer<'__a, __M, __E> {{ \
             type Ok = (); type Error = __E; \
             type SerializeSeq = __NrFlatImp<__E>; \
             type SerializeTuple = __NrFlatImp<__E>; \
             type SerializeTupleStruct = __NrFlatImp<__E>; \
             type SerializeTupleVariant = __NrFlatImp<__E>; \
             type SerializeMap = __NrFlatMap<'__a, __M, __E>; \
             type SerializeStruct = __NrFlatMap<'__a, __M, __E>; \
             type SerializeStructVariant = __NrFlatImp<__E>; \
             fn serialize_bool(self, _: bool) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_i8(self, _: i8) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_i16(self, _: i16) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_i32(self, _: i32) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_i64(self, _: i64) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_u8(self, _: u8) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_u16(self, _: u16) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_u32(self, _: u32) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_u64(self, _: u64) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_f32(self, _: f32) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_f64(self, _: f64) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_char(self, _: char) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_str(self, _: &str) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_bytes(self, _: &[u8]) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_none(self) -> core::result::Result<(), __E> {{ core::result::Result::Ok(()) }} \
             fn serialize_some<__T: ?Sized + {sc}::Serialize>(self, __v: &__T) -> core::result::Result<(), __E> {{ {sc}::Serialize::serialize(__v, self) }} \
             fn serialize_unit(self) -> core::result::Result<(), __E> {{ core::result::Result::Ok(()) }} \
             fn serialize_unit_struct(self, _: &'static str) -> core::result::Result<(), __E> {{ core::result::Result::Ok(()) }} \
             fn serialize_unit_variant(self, _: &'static str, _: u32, _: &'static str) -> core::result::Result<(), __E> {{ {err_flat} }} \
             fn serialize_newtype_struct<__T: ?Sized + {sc}::Serialize>(self, _: &'static str, __v: &__T) -> core::result::Result<(), __E> {{ {sc}::Serialize::serialize(__v, self) }} \
             fn serialize_newtype_variant<__T: ?Sized + {sc}::Serialize>(self, _: &'static str, _: u32, __vname: &'static str, __v: &__T) -> core::result::Result<(), __E> {{ self.0.serialize_entry(__vname, __v) }} \
             fn serialize_seq(self, _: core::option::Option<usize>) -> core::result::Result<Self::SerializeSeq, __E> {{ {err_flat} }} \
             fn serialize_tuple(self, _: usize) -> core::result::Result<Self::SerializeTuple, __E> {{ {err_flat} }} \
             fn serialize_tuple_struct(self, _: &'static str, _: usize) -> core::result::Result<Self::SerializeTupleStruct, __E> {{ {err_flat} }} \
             fn serialize_tuple_variant(self, _: &'static str, _: u32, _: &'static str, _: usize) -> core::result::Result<Self::SerializeTupleVariant, __E> {{ {err_flat} }} \
             fn serialize_map(self, _: core::option::Option<usize>) -> core::result::Result<Self::SerializeMap, __E> {{ core::result::Result::Ok(__NrFlatMap(self.0, core::marker::PhantomData)) }} \
             fn serialize_struct(self, _: &'static str, _: usize) -> core::result::Result<Self::SerializeStruct, __E> {{ core::result::Result::Ok(__NrFlatMap(self.0, core::marker::PhantomData)) }} \
             fn serialize_struct_variant(self, _: &'static str, _: u32, _: &'static str, _: usize) -> core::result::Result<Self::SerializeStructVariant, __E> {{ {err_flat} }} \
         }} "
    ));
}

fn emit_serde_struct_ser(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    let ca = parse_serde_container(container_attrs);
    let sc = &ca.crate_path;
    let hdr = serde_ser_header(generics, sc, name, ca.bound_ser.as_deref());
    let wire_type_name = ca.rename_ser.as_deref().unwrap_or(clean_ident(name));
    let wire_type_lit = string_literal(wire_type_name);
    let mut body = String::new();
    if let Some(into_ty) = &ca.into_ty {
        body.push_str(&format!(
            "let __v: {into_ty} = core::convert::Into::into(core::clone::Clone::clone(self)); {sc}::Serialize::serialize(&__v, __serializer)"
        ));
    } else if ca.transparent {
        match detail {
            FieldsDetail::Tuple(fs) => {
                if let Some((idx, f)) = fs.iter().enumerate().find(|(_, f)| !parse_serde_field(&f.attrs).skip_ser) {
                    let fa = parse_serde_field(&f.attrs);
                    if let Some(sfn) = fa.ser_with {
                        body.push_str(&format!("{sfn}(&self.{idx}, __serializer)"));
                    } else {
                        body.push_str(&format!("{sc}::Serialize::serialize(&self.{idx}, __serializer)"));
                    }
                } else {
                    body.push_str("__serializer.serialize_unit()");
                }
            }
            FieldsDetail::Named(fs) => {
                if let Some(f) = fs.iter().find(|f| !parse_serde_field(&f.attrs).skip_ser) {
                    let fname = f.name.as_deref().unwrap_or("_");
                    let fa = parse_serde_field(&f.attrs);
                    if let Some(sfn) = fa.ser_with {
                        body.push_str(&format!("{sfn}(&self.{fname}, __serializer)"));
                    } else {
                        body.push_str(&format!("{sc}::Serialize::serialize(&self.{fname}, __serializer)"));
                    }
                } else {
                    body.push_str("__serializer.serialize_unit()");
                }
            }
            FieldsDetail::Unit => {
                body.push_str("__serializer.serialize_unit()");
            }
        }
    } else {
        match detail {
            FieldsDetail::Unit => {
                body.push_str(&format!("__serializer.serialize_unit_struct({wire_type_lit})"));
            }
            FieldsDetail::Tuple(fs) => {
                let active: Vec<(usize, &FieldDetail, SerdeField)> = fs
                    .iter()
                    .enumerate()
                    .map(|(i, f)| (i, f, parse_serde_field(&f.attrs)))
                    .filter(|(_, _, fa)| !fa.skip_ser)
                    .collect();
                if fs.len() == 1 && active.len() == 1 {
                    let (idx, f, fa) = &active[0];
                    if let Some(sfn) = &fa.ser_with {
                        let w = emit_ser_with_wrapper(&mut body, *idx, &f.ty, sfn, generics, sc);
                        let expr = if let Some(wn) = w.strip_suffix("_PHANTOM") {
                            format!("&{wn}(&self.{idx}, core::marker::PhantomData)")
                        } else {
                            format!("&{w}(&self.{idx})")
                        };
                        body.push_str(&format!("__serializer.serialize_newtype_struct({wire_type_lit}, {expr})"));
                    } else {
                        body.push_str(&format!("__serializer.serialize_newtype_struct({wire_type_lit}, &self.{idx})"));
                    }
                } else if active.is_empty() {
                    body.push_str(&format!("__serializer.serialize_unit_struct({wire_type_lit})"));
                } else {
                    let n = active.len();
                    body.push_str(&format!(
                        "let mut __state = __serializer.serialize_tuple_struct({wire_type_lit}, {n}usize)?; "
                    ));
                    for (idx, f, fa) in &active {
                        let val_expr = if let Some(sfn) = &fa.ser_with {
                            let w = emit_ser_with_wrapper(&mut body, *idx, &f.ty, sfn, generics, sc);
                            if let Some(wn) = w.strip_suffix("_PHANTOM") {
                                format!("&{wn}(&self.{idx}, core::marker::PhantomData)")
                            } else {
                                format!("&{w}(&self.{idx})")
                            }
                        } else {
                            format!("&self.{idx}")
                        };
                        if let Some(pred) = &fa.skip_ser_if {
                            body.push_str(&format!(
                                "if !({pred})(&self.{idx}) {{ <__S::SerializeTupleStruct as {sc}::ser::SerializeTupleStruct>::serialize_field(&mut __state, {val_expr})?; }} "
                            ));
                        } else {
                            body.push_str(&format!(
                                "<__S::SerializeTupleStruct as {sc}::ser::SerializeTupleStruct>::serialize_field(&mut __state, {val_expr})?; "
                            ));
                        }
                    }
                    body.push_str(&format!(
                        "<__S::SerializeTupleStruct as {sc}::ser::SerializeTupleStruct>::end(__state)"
                    ));
                }
            }
            FieldsDetail::Named(fs) => {
                let parsed: Vec<(usize, &FieldDetail, SerdeField)> = fs
                    .iter()
                    .enumerate()
                    .map(|(i, f)| (i, f, parse_serde_field(&f.attrs)))
                    .filter(|(_, _, fa)| !fa.skip_ser)
                    .collect();
                let has_flatten = parsed.iter().any(|(_, _, fa)| fa.flatten);
                if has_flatten {
                    emit_flat_map_serializer_helper(&mut body, sc);
                    body.push_str("let mut __map = __serializer.serialize_map(core::option::Option::None)?; ");
                    for (idx, f, fa) in &parsed {
                        let fname = f.name.as_deref().unwrap_or("_");
                        if fa.flatten {
                            if let Some(pred) = &fa.skip_ser_if {
                                body.push_str(&format!(
                                    "if !({pred})(&self.{fname}) {{ {sc}::Serialize::serialize(&self.{fname}, __NrFlatSer::<_, __S::Error>(&mut __map, core::marker::PhantomData))?; }} "
                                ));
                            } else {
                                body.push_str(&format!(
                                    "{sc}::Serialize::serialize(&self.{fname}, __NrFlatSer::<_, __S::Error>(&mut __map, core::marker::PhantomData))?; "
                                ));
                            }
                        } else {
                            let wname = fa.rename_ser.clone().unwrap_or_else(|| ca.rename_all_ser.apply_to_field(fname));
                            let wlit = string_literal(&wname);
                            let val_expr = if let Some(sfn) = &fa.ser_with {
                                let w = emit_ser_with_wrapper(&mut body, *idx, &f.ty, sfn, generics, sc);
                                if let Some(wn) = w.strip_suffix("_PHANTOM") {
                                    format!("&{wn}(&self.{fname}, core::marker::PhantomData)")
                                } else {
                                    format!("&{w}(&self.{fname})")
                                }
                            } else {
                                format!("&self.{fname}")
                            };
                            if let Some(pred) = &fa.skip_ser_if {
                                body.push_str(&format!(
                                    "if !({pred})(&self.{fname}) {{ <__S::SerializeMap as {sc}::ser::SerializeMap>::serialize_entry(&mut __map, {wlit}, {val_expr})?; }} "
                                ));
                            } else {
                                body.push_str(&format!(
                                    "<__S::SerializeMap as {sc}::ser::SerializeMap>::serialize_entry(&mut __map, {wlit}, {val_expr})?; "
                                ));
                            }
                        }
                    }
                    body.push_str(&format!("<__S::SerializeMap as {sc}::ser::SerializeMap>::end(__map)"));
                } else {
                    let has_cond = parsed.iter().any(|(_, _, fa)| fa.skip_ser_if.is_some());
                    if has_cond {
                        body.push_str("let mut __len = 0usize; ");
                        for (_, f, fa) in &parsed {
                            let fname = f.name.as_deref().unwrap_or("_");
                            if let Some(pred) = &fa.skip_ser_if {
                                body.push_str(&format!("if !({pred})(&self.{fname}) {{ __len += 1; }} "));
                            } else {
                                body.push_str("__len += 1; ");
                            }
                        }
                    } else {
                        body.push_str(&format!("let __len = {}usize; ", parsed.len()));
                    }
                    body.push_str(&format!(
                        "let mut __state = __serializer.serialize_struct({wire_type_lit}, __len)?; "
                    ));
                    for (idx, f, fa) in &parsed {
                        let fname = f.name.as_deref().unwrap_or("_");
                        let wname = fa.rename_ser.clone().unwrap_or_else(|| ca.rename_all_ser.apply_to_field(fname));
                        let wlit = string_literal(&wname);
                        let val_expr = if let Some(sfn) = &fa.ser_with {
                            let w = emit_ser_with_wrapper(&mut body, *idx, &f.ty, sfn, generics, sc);
                            if let Some(wn) = w.strip_suffix("_PHANTOM") {
                                format!("&{wn}(&self.{fname}, core::marker::PhantomData)")
                            } else {
                                format!("&{w}(&self.{fname})")
                            }
                        } else {
                            format!("&self.{fname}")
                        };
                        if let Some(pred) = &fa.skip_ser_if {
                            body.push_str(&format!(
                                "if !({pred})(&self.{fname}) {{ <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __state, {wlit}, {val_expr})?; }} "
                            ));
                        } else {
                            body.push_str(&format!(
                                "<__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __state, {wlit}, {val_expr})?; "
                            ));
                        }
                    }
                    body.push_str(&format!("<__S::SerializeStruct as {sc}::ser::SerializeStruct>::end(__state)"));
                }
            }
        }
    }
    let body = qualify_serde_helpers(&body, name);
    out.push_str(&format!(
        "{hdr} {{ fn serialize<__S: {sc}::Serializer>(&self, __serializer: __S) -> core::result::Result<__S::Ok, __S::Error> {{ use {sc}::ser::SerializeMap as _; use {sc}::ser::SerializeStruct as _; use {sc}::ser::SerializeTupleStruct as _; {body} }} }}\n"
    ));
}

fn emit_serde_enum_ser(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let ca = parse_serde_container(container_attrs);
    let sc = &ca.crate_path;
    let hdr = serde_ser_header(generics, sc, name, ca.bound_ser.as_deref());
    let wire_type_name = ca.rename_ser.as_deref().unwrap_or(clean_ident(name));
    let wire_type_lit = string_literal(wire_type_name);
    if let Some(into_ty) = &ca.into_ty {
        out.push_str(&format!(
            "{hdr} {{ fn serialize<__S: {sc}::Serializer>(&self, __serializer: __S) -> core::result::Result<__S::Ok, __S::Error> {{ let __v: {into_ty} = core::convert::Into::into(core::clone::Clone::clone(self)); {sc}::Serialize::serialize(&__v, __serializer) }} }}\n"
        ));
        return;
    }
    if variants.is_empty() {
        out.push_str(&format!(
            "{hdr} {{ fn serialize<__S: {sc}::Serializer>(&self, _serializer: __S) -> core::result::Result<__S::Ok, __S::Error> {{ match *self {{}} }} }}\n"
        ));
        return;
    }
    let needs_flat = ca.tag.is_some()
        && ca.content.is_none()
        && variants.iter().any(|v| match &v.detail {
            FieldsDetail::Tuple(fs) => fs.len() == 1,
            FieldsDetail::Named(fs) => fs.iter().any(|f| parse_serde_field(&f.attrs).flatten),
            FieldsDetail::Unit => false,
        });
    let mut preamble = String::new();
    if needs_flat {
        emit_flat_map_serializer_helper(&mut preamble, sc);
    }
    let mut arms = Vec::new();
    let mut w_counter = 0usize;
    for (vidx, v) in variants.iter().enumerate() {
        let va = parse_serde_variant(&v.attrs);
        let vwire = va.rename_ser.clone().unwrap_or_else(|| ca.rename_all_ser.apply_to_variant(&v.name));
        let vlit = string_literal(&vwire);
        let field_rule = va.rename_all_ser.unwrap_or(ca.rename_all_fields_ser);
        if va.skip_ser {
            let pat = match &v.detail {
                FieldsDetail::Unit => format!("Self::{}", v.name),
                FieldsDetail::Tuple(_) => format!("Self::{}(..)", v.name),
                FieldsDetail::Named(_) => format!("Self::{} {{ .. }}", v.name),
            };
            arms.push(format!(
                "{pat} => core::result::Result::Err(<__S::Error as {sc}::ser::Error>::custom(\"variant is skipped for serialization\"))"
            ));
            continue;
        }
        let is_untagged = ca.untagged || va.untagged;
        if let (Some(tag_key), Some(content_key)) = (&ca.tag, &ca.content) {
            let tlit = string_literal(tag_key);
            let clit = string_literal(content_key);
            match &v.detail {
                FieldsDetail::Unit => {
                    arms.push(format!(
                        "Self::{} => {{ let mut __st = __serializer.serialize_struct({wire_type_lit}, 1usize)?; <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {tlit}, {vlit})?; <__S::SerializeStruct as {sc}::ser::SerializeStruct>::end(__st) }}",
                        v.name
                    ));
                }
                FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                    arms.push(format!(
                        "Self::{}(__f0) => {{ let mut __st = __serializer.serialize_struct({wire_type_lit}, 2usize)?; <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {tlit}, {vlit})?; <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {clit}, __f0)?; <__S::SerializeStruct as {sc}::ser::SerializeStruct>::end(__st) }}",
                        v.name
                    ));
                }
                FieldsDetail::Tuple(fs) => {
                    let pats: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                    let wname = format!("__NrAdjTup{vidx}");
                    let flds: Vec<String> = fs.iter().map(|f| format!("&'__a ({})", f.ty)).collect();
                    let mut p = vec!["'__a".to_string()];
                    p.extend(generics.raw_params.iter().cloned());
                    let mut a = vec!["'__a".to_string()];
                    a.extend(generics.arg_names.iter().cloned());
                    let mut preds = Vec::new();
                    for tp in &generics.type_params {
                        preds.push(format!("{tp}: {sc}::Serialize"));
                    }
                    let wc = if preds.is_empty() {
                        String::new()
                    } else {
                        format!(" where {}", preds.join(", "))
                    };
                    let mut b = format!(
                        "struct {wname}<{}>({}); impl<{}> {sc}::Serialize for {wname}<{}>{wc} {{ fn serialize<__S2: {sc}::Serializer>(&self, __s2: __S2) -> core::result::Result<__S2::Ok, __S2::Error> {{ let mut __tp = __s2.serialize_tuple({}usize)?; ",
                        p.join(", "),
                        flds.join(", "),
                        p.join(", "),
                        a.join(", "),
                        fs.len()
                    );
                    for i in 0..fs.len() {
                        b.push_str(&format!(
                            "<__S2::SerializeTuple as {sc}::ser::SerializeTuple>::serialize_element(&mut __tp, self.{i})?; "
                        ));
                    }
                    b.push_str(&format!(
                        "<__S2::SerializeTuple as {sc}::ser::SerializeTuple>::end(__tp) }} }} \
                         let mut __st = __serializer.serialize_struct({wire_type_lit}, 2usize)?; \
                         <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {tlit}, {vlit})?; \
                         <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {clit}, &{wname}({}))?; \
                         <__S::SerializeStruct as {sc}::ser::SerializeStruct>::end(__st)",
                        pats.join(", ")
                    ));
                    arms.push(format!("Self::{}({}) => {{ {b} }}", v.name, pats.join(", ")));
                }
                FieldsDetail::Named(fs) => {
                    let pats: Vec<String> = fs
                        .iter()
                        .map(|f| {
                            let fnm = f.name.as_deref().unwrap_or("_");
                            format!("{fnm}: __f_{}", clean_ident(fnm))
                        })
                        .collect();
                    let active: Vec<(&FieldDetail, SerdeField)> = fs
                        .iter()
                        .map(|f| (f, parse_serde_field(&f.attrs)))
                        .filter(|(_, fa)| !fa.skip_ser)
                        .collect();
                    let wname = format!("__NrAdjSt{vidx}");
                    let flds: Vec<String> = active
                        .iter()
                        .map(|(f, _)| format!("{}: &'__a ({})", f.name.as_deref().unwrap_or("_"), f.ty))
                        .collect();
                    let inits: Vec<String> = active
                        .iter()
                        .map(|(f, _)| {
                            let fnm = f.name.as_deref().unwrap_or("_");
                            format!("{fnm}: __f_{}", clean_ident(fnm))
                        })
                        .collect();
                    let mut p = vec!["'__a".to_string()];
                    p.extend(generics.raw_params.iter().cloned());
                    let mut a = vec!["'__a".to_string()];
                    a.extend(generics.arg_names.iter().cloned());
                    let mut preds = Vec::new();
                    for tp in &generics.type_params {
                        preds.push(format!("{tp}: {sc}::Serialize"));
                    }
                    let wc = if preds.is_empty() {
                        String::new()
                    } else {
                        format!(" where {}", preds.join(", "))
                    };
                    let mut b = format!(
                        "struct {wname}<{}> {{ {} }} impl<{}> {sc}::Serialize for {wname}<{}>{wc} {{ fn serialize<__S2: {sc}::Serializer>(&self, __s2: __S2) -> core::result::Result<__S2::Ok, __S2::Error> {{ let mut __ss = __s2.serialize_struct({vlit}, {}usize)?; ",
                        p.join(", "),
                        flds.join(", "),
                        p.join(", "),
                        a.join(", "),
                        active.len()
                    );
                    for (f, fa) in &active {
                        let fnm = f.name.as_deref().unwrap_or("_");
                        let fw = fa.rename_ser.clone().unwrap_or_else(|| field_rule.apply_to_field(fnm));
                        let fwlit = string_literal(&fw);
                        if let Some(pred) = &fa.skip_ser_if {
                            b.push_str(&format!(
                                "if !({pred})(self.{fnm}) {{ <__S2::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __ss, {fwlit}, self.{fnm})?; }} "
                            ));
                        } else {
                            b.push_str(&format!(
                                "<__S2::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __ss, {fwlit}, self.{fnm})?; "
                            ));
                        }
                    }
                    b.push_str(&format!(
                        "<__S2::SerializeStruct as {sc}::ser::SerializeStruct>::end(__ss) }} }} \
                         let mut __st = __serializer.serialize_struct({wire_type_lit}, 2usize)?; \
                         <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {tlit}, {vlit})?; \
                         <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {clit}, &{wname} {{ {} }})?; \
                         <__S::SerializeStruct as {sc}::ser::SerializeStruct>::end(__st)",
                        inits.join(", ")
                    ));
                    arms.push(format!("Self::{} {{ {} }} => {{ {b} }}", v.name, pats.join(", ")));
                }
            }
        } else if let Some(tag_key) = &ca.tag {
            let tlit = string_literal(tag_key);
            match &v.detail {
                FieldsDetail::Unit => {
                    arms.push(format!(
                        "Self::{} => {{ let mut __st = __serializer.serialize_struct({vlit}, 1usize)?; <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {tlit}, {vlit})?; <__S::SerializeStruct as {sc}::ser::SerializeStruct>::end(__st) }}",
                        v.name
                    ));
                }
                FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                    arms.push(format!(
                        "Self::{}(__f0) => {{ let mut __map = __serializer.serialize_map(core::option::Option::None)?; <__S::SerializeMap as {sc}::ser::SerializeMap>::serialize_entry(&mut __map, {tlit}, {vlit})?; {sc}::Serialize::serialize(__f0, __NrFlatSer::<_, __S::Error>(&mut __map, core::marker::PhantomData))?; <__S::SerializeMap as {sc}::ser::SerializeMap>::end(__map) }}",
                        v.name
                    ));
                }
                FieldsDetail::Tuple(_) => {
                    arms.push(format!(
                        "Self::{}(..) => core::result::Result::Err(<__S::Error as {sc}::ser::Error>::custom(\"cannot serialize tuple variant with internal tag\"))",
                        v.name
                    ));
                }
                FieldsDetail::Named(fs) => {
                    let pats: Vec<String> = fs
                        .iter()
                        .map(|f| {
                            let fnm = f.name.as_deref().unwrap_or("_");
                            format!("{fnm}: __f_{}", clean_ident(fnm))
                        })
                        .collect();
                    let active: Vec<(&FieldDetail, SerdeField)> = fs
                        .iter()
                        .map(|f| (f, parse_serde_field(&f.attrs)))
                        .filter(|(_, fa)| !fa.skip_ser)
                        .collect();
                    let has_flat = active.iter().any(|(_, fa)| fa.flatten);
                    let mut b = String::new();
                    if has_flat {
                        b.push_str(&format!(
                            "let mut __map = __serializer.serialize_map(core::option::Option::None)?; <__S::SerializeMap as {sc}::ser::SerializeMap>::serialize_entry(&mut __map, {tlit}, {vlit})?; "
                        ));
                        for (f, fa) in &active {
                            let fnm = f.name.as_deref().unwrap_or("_");
                            let cf = clean_ident(fnm);
                            if fa.flatten {
                                b.push_str(&format!("{sc}::Serialize::serialize(__f_{cf}, __NrFlatSer::<_, __S::Error>(&mut __map, core::marker::PhantomData))?; "));
                            } else {
                                let fw = fa.rename_ser.clone().unwrap_or_else(|| field_rule.apply_to_field(fnm));
                                let fwlit = string_literal(&fw);
                                if let Some(pred) = &fa.skip_ser_if {
                                    b.push_str(&format!(
                                        "if !({pred})(__f_{cf}) {{ <__S::SerializeMap as {sc}::ser::SerializeMap>::serialize_entry(&mut __map, {fwlit}, __f_{cf})?; }} "
                                    ));
                                } else {
                                    b.push_str(&format!(
                                        "<__S::SerializeMap as {sc}::ser::SerializeMap>::serialize_entry(&mut __map, {fwlit}, __f_{cf})?; "
                                    ));
                                }
                            }
                        }
                        b.push_str(&format!("<__S::SerializeMap as {sc}::ser::SerializeMap>::end(__map)"));
                    } else {
                        b.push_str("let mut __len = 1usize; ");
                        for (f, fa) in &active {
                            let cf = clean_ident(f.name.as_deref().unwrap_or("_"));
                            if let Some(pred) = &fa.skip_ser_if {
                                b.push_str(&format!("if !({pred})(__f_{cf}) {{ __len += 1; }} "));
                            } else {
                                b.push_str("__len += 1; ");
                            }
                        }
                        b.push_str(&format!(
                            "let mut __st = __serializer.serialize_struct({vlit}, __len)?; <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {tlit}, {vlit})?; "
                        ));
                        for (f, fa) in &active {
                            let fnm = f.name.as_deref().unwrap_or("_");
                            let cf = clean_ident(fnm);
                            let fw = fa.rename_ser.clone().unwrap_or_else(|| field_rule.apply_to_field(fnm));
                            let fwlit = string_literal(&fw);
                            if let Some(pred) = &fa.skip_ser_if {
                                b.push_str(&format!(
                                    "if !({pred})(__f_{cf}) {{ <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {fwlit}, __f_{cf})?; }} "
                                ));
                            } else {
                                b.push_str(&format!(
                                    "<__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {fwlit}, __f_{cf})?; "
                                ));
                            }
                        }
                        b.push_str(&format!("<__S::SerializeStruct as {sc}::ser::SerializeStruct>::end(__st)"));
                    }
                    arms.push(format!("Self::{} {{ {} }} => {{ {b} }}", v.name, pats.join(", ")));
                }
            }
        } else if is_untagged {
            match &v.detail {
                FieldsDetail::Unit => {
                    arms.push(format!("Self::{} => __serializer.serialize_unit()", v.name));
                }
                FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                    let fa = parse_serde_field(&fs[0].attrs);
                    if let Some(sfn) = fa.ser_with.or(va.ser_with) {
                        arms.push(format!("Self::{}(__f0) => {sfn}(__f0, __serializer)", v.name));
                    } else {
                        arms.push(format!("Self::{}(__f0) => {sc}::Serialize::serialize(__f0, __serializer)", v.name));
                    }
                }
                FieldsDetail::Tuple(fs) => {
                    let pats: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                    let mut b = format!("let mut __tp = __serializer.serialize_tuple({}usize)?; ", fs.len());
                    for i in 0..fs.len() {
                        b.push_str(&format!(
                            "<__S::SerializeTuple as {sc}::ser::SerializeTuple>::serialize_element(&mut __tp, __f{i})?; "
                        ));
                    }
                    b.push_str(&format!("<__S::SerializeTuple as {sc}::ser::SerializeTuple>::end(__tp)"));
                    arms.push(format!("Self::{}({}) => {{ {b} }}", v.name, pats.join(", ")));
                }
                FieldsDetail::Named(fs) => {
                    let pats: Vec<String> = fs
                        .iter()
                        .map(|f| {
                            let fnm = f.name.as_deref().unwrap_or("_");
                            format!("{fnm}: __f_{}", clean_ident(fnm))
                        })
                        .collect();
                    let active: Vec<(&FieldDetail, SerdeField)> = fs
                        .iter()
                        .map(|f| (f, parse_serde_field(&f.attrs)))
                        .filter(|(_, fa)| !fa.skip_ser)
                        .collect();
                    let mut b = String::from("let mut __len = 0usize; ");
                    for (f, fa) in &active {
                        let cf = clean_ident(f.name.as_deref().unwrap_or("_"));
                        if let Some(pred) = &fa.skip_ser_if {
                            b.push_str(&format!("if !({pred})(__f_{cf}) {{ __len += 1; }} "));
                        } else {
                            b.push_str("__len += 1; ");
                        }
                    }
                    b.push_str(&format!("let mut __st = __serializer.serialize_struct({vlit}, __len)?; "));
                    for (f, fa) in &active {
                        let fnm = f.name.as_deref().unwrap_or("_");
                        let cf = clean_ident(fnm);
                        let fw = fa.rename_ser.clone().unwrap_or_else(|| field_rule.apply_to_field(fnm));
                        let fwlit = string_literal(&fw);
                        if let Some(pred) = &fa.skip_ser_if {
                            b.push_str(&format!(
                                "if !({pred})(__f_{cf}) {{ <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {fwlit}, __f_{cf})?; }} "
                            ));
                        } else {
                            b.push_str(&format!(
                                "<__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __st, {fwlit}, __f_{cf})?; "
                            ));
                        }
                    }
                    b.push_str(&format!("<__S::SerializeStruct as {sc}::ser::SerializeStruct>::end(__st)"));
                    arms.push(format!("Self::{} {{ {} }} => {{ {b} }}", v.name, pats.join(", ")));
                }
            }
        } else {
            match &v.detail {
                FieldsDetail::Unit => {
                    arms.push(format!(
                        "Self::{} => __serializer.serialize_unit_variant({wire_type_lit}, {vidx}u32, {vlit})",
                        v.name
                    ));
                }
                FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                    let fa = parse_serde_field(&fs[0].attrs);
                    if let Some(sfn) = fa.ser_with.or(va.ser_with) {
                        let mut b = String::new();
                        let w = emit_ser_with_wrapper(&mut b, w_counter, &fs[0].ty, &sfn, generics, sc);
                        w_counter += 1;
                        let expr = if let Some(wn) = w.strip_suffix("_PHANTOM") {
                            format!("&{wn}(__f0, core::marker::PhantomData)")
                        } else {
                            format!("&{w}(__f0)")
                        };
                        b.push_str(&format!(
                            "__serializer.serialize_newtype_variant({wire_type_lit}, {vidx}u32, {vlit}, {expr})"
                        ));
                        arms.push(format!("Self::{}(__f0) => {{ {b} }}", v.name));
                    } else {
                        arms.push(format!(
                            "Self::{}(__f0) => __serializer.serialize_newtype_variant({wire_type_lit}, {vidx}u32, {vlit}, __f0)",
                            v.name
                        ));
                    }
                }
                FieldsDetail::Tuple(fs) => {
                    let pats: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                    let active: Vec<(usize, &FieldDetail, SerdeField)> = fs
                        .iter()
                        .enumerate()
                        .map(|(i, f)| (i, f, parse_serde_field(&f.attrs)))
                        .filter(|(_, _, fa)| !fa.skip_ser)
                        .collect();
                    let mut b = format!(
                        "let mut __tv = __serializer.serialize_tuple_variant({wire_type_lit}, {vidx}u32, {vlit}, {}usize)?; ",
                        active.len()
                    );
                    for (idx, _, _) in &active {
                        b.push_str(&format!(
                            "<__S::SerializeTupleVariant as {sc}::ser::SerializeTupleVariant>::serialize_field(&mut __tv, __f{idx})?; "
                        ));
                    }
                    b.push_str(&format!(
                        "<__S::SerializeTupleVariant as {sc}::ser::SerializeTupleVariant>::end(__tv)"
                    ));
                    arms.push(format!("Self::{}({}) => {{ {b} }}", v.name, pats.join(", ")));
                }
                FieldsDetail::Named(fs) => {
                    let pats: Vec<String> = fs
                        .iter()
                        .map(|f| {
                            let fnm = f.name.as_deref().unwrap_or("_");
                            format!("{fnm}: __f_{}", clean_ident(fnm))
                        })
                        .collect();
                    let active: Vec<(&FieldDetail, SerdeField)> = fs
                        .iter()
                        .map(|f| (f, parse_serde_field(&f.attrs)))
                        .filter(|(_, fa)| !fa.skip_ser)
                        .collect();
                    let mut b = String::from("let mut __len = 0usize; ");
                    for (f, fa) in &active {
                        let cf = clean_ident(f.name.as_deref().unwrap_or("_"));
                        if let Some(pred) = &fa.skip_ser_if {
                            b.push_str(&format!("if !({pred})(__f_{cf}) {{ __len += 1; }} "));
                        } else {
                            b.push_str("__len += 1; ");
                        }
                    }
                    b.push_str(&format!(
                        "let mut __sv = __serializer.serialize_struct_variant({wire_type_lit}, {vidx}u32, {vlit}, __len)?; "
                    ));
                    for (f, fa) in &active {
                        let fnm = f.name.as_deref().unwrap_or("_");
                        let cf = clean_ident(fnm);
                        let fw = fa.rename_ser.clone().unwrap_or_else(|| field_rule.apply_to_field(fnm));
                        let fwlit = string_literal(&fw);
                        let val_expr = if let Some(sfn) = &fa.ser_with {
                            let w = emit_ser_with_wrapper(&mut b, w_counter, &f.ty, sfn, generics, sc);
                            w_counter += 1;
                            if let Some(wn) = w.strip_suffix("_PHANTOM") {
                                format!("&{wn}(__f_{cf}, core::marker::PhantomData)")
                            } else {
                                format!("&{w}(__f_{cf})")
                            }
                        } else {
                            format!("__f_{cf}")
                        };
                        if let Some(pred) = &fa.skip_ser_if {
                            b.push_str(&format!(
                                "if !({pred})(__f_{cf}) {{ <__S::SerializeStructVariant as {sc}::ser::SerializeStructVariant>::serialize_field(&mut __sv, {fwlit}, {val_expr})?; }} "
                            ));
                        } else {
                            b.push_str(&format!(
                                "<__S::SerializeStructVariant as {sc}::ser::SerializeStructVariant>::serialize_field(&mut __sv, {fwlit}, {val_expr})?; "
                            ));
                        }
                    }
                    b.push_str(&format!(
                        "<__S::SerializeStructVariant as {sc}::ser::SerializeStructVariant>::end(__sv)"
                    ));
                    arms.push(format!("Self::{} {{ {} }} => {{ {b} }}", v.name, pats.join(", ")));
                }
            }
        }
    }
    let body = qualify_serde_helpers(&format!("{preamble} match self {{ {} }}", arms.join(", ")), name);
    out.push_str(&format!(
        "{hdr} {{ fn serialize<__S: {sc}::Serializer>(&self, __serializer: __S) -> core::result::Result<__S::Ok, __S::Error> {{ use {sc}::ser::SerializeMap as _; use {sc}::ser::SerializeStruct as _; use {sc}::ser::SerializeStructVariant as _; use {sc}::ser::SerializeTuple as _; use {sc}::ser::SerializeTupleVariant as _; {body} }} }}\n"
    ));
}

fn emit_nr_val_helpers(out: &mut String, sc: &str) {
    out.push_str(&format!(
        "enum __NrVal {{ Bool(bool), I64(i64), U64(u64), F64(f64), Str(String), Bytes(Vec<u8>), Unit, None, Some(Box<__NrVal>), Seq(Vec<__NrVal>), Map(Vec<(String, __NrVal)>) }} \
         fn __sd_clone_val(__v: &__NrVal) -> __NrVal {{ \
             match __v {{ \
                 __NrVal::Bool(__x) => __NrVal::Bool(*__x), \
                 __NrVal::I64(__x) => __NrVal::I64(*__x), \
                 __NrVal::U64(__x) => __NrVal::U64(*__x), \
                 __NrVal::F64(__x) => __NrVal::F64(*__x), \
                 __NrVal::Str(__x) => __NrVal::Str(__x.clone()), \
                 __NrVal::Bytes(__x) => __NrVal::Bytes(__x.clone()), \
                 __NrVal::Unit => __NrVal::Unit, \
                 __NrVal::None => __NrVal::None, \
                 __NrVal::Some(__x) => __NrVal::Some(Box::new(__sd_clone_val(__x))), \
                 __NrVal::Seq(__xs) => {{ let mut __out = Vec::with_capacity(__xs.len()); for __e in __xs {{ __out.push(__sd_clone_val(__e)); }} __NrVal::Seq(__out) }}, \
                 __NrVal::Map(__ms) => {{ let mut __out = Vec::with_capacity(__ms.len()); for (__k, __val) in __ms {{ __out.push((__k.clone(), __sd_clone_val(__val))); }} __NrVal::Map(__out) }}, \
             }} \
         }} \
         struct __NrValVis; \
         impl<'__vde> {sc}::de::Visitor<'__vde> for __NrValVis {{ \
             type Value = __NrVal; \
             fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"any value\") }} \
             fn visit_bool<__E: {sc}::de::Error>(self, __v: bool) -> core::result::Result<__NrVal, __E> {{ core::result::Result::Ok(__NrVal::Bool(__v)) }} \
             fn visit_i64<__E: {sc}::de::Error>(self, __v: i64) -> core::result::Result<__NrVal, __E> {{ core::result::Result::Ok(__NrVal::I64(__v)) }} \
             fn visit_u64<__E: {sc}::de::Error>(self, __v: u64) -> core::result::Result<__NrVal, __E> {{ core::result::Result::Ok(__NrVal::U64(__v)) }} \
             fn visit_f64<__E: {sc}::de::Error>(self, __v: f64) -> core::result::Result<__NrVal, __E> {{ core::result::Result::Ok(__NrVal::F64(__v)) }} \
             fn visit_str<__E: {sc}::de::Error>(self, __v: &str) -> core::result::Result<__NrVal, __E> {{ core::result::Result::Ok(__NrVal::Str(String::from(__v))) }} \
             fn visit_string<__E: {sc}::de::Error>(self, __v: String) -> core::result::Result<__NrVal, __E> {{ core::result::Result::Ok(__NrVal::Str(__v)) }} \
             fn visit_bytes<__E: {sc}::de::Error>(self, __v: &[u8]) -> core::result::Result<__NrVal, __E> {{ core::result::Result::Ok(__NrVal::Bytes(__v.to_vec())) }} \
             fn visit_byte_buf<__E: {sc}::de::Error>(self, __v: Vec<u8>) -> core::result::Result<__NrVal, __E> {{ core::result::Result::Ok(__NrVal::Bytes(__v)) }} \
             fn visit_unit<__E: {sc}::de::Error>(self) -> core::result::Result<__NrVal, __E> {{ core::result::Result::Ok(__NrVal::Unit) }} \
             fn visit_none<__E: {sc}::de::Error>(self) -> core::result::Result<__NrVal, __E> {{ core::result::Result::Ok(__NrVal::None) }} \
             fn visit_some<__D2: {sc}::Deserializer<'__vde>>(self, __d: __D2) -> core::result::Result<__NrVal, __D2::Error> {{ core::result::Result::Ok(__NrVal::Some(Box::new({sc}::Deserialize::deserialize(__d)?))) }} \
             fn visit_seq<__A: {sc}::de::SeqAccess<'__vde>>(self, mut __seq: __A) -> core::result::Result<__NrVal, __A::Error> {{ \
                 let mut __out = Vec::new(); \
                 while let core::option::Option::Some(__e) = __seq.next_element::<__NrVal>()? {{ __out.push(__e); }} \
                 core::result::Result::Ok(__NrVal::Seq(__out)) \
             }} \
             fn visit_map<__A: {sc}::de::MapAccess<'__vde>>(self, mut __map: __A) -> core::result::Result<__NrVal, __A::Error> {{ \
                 let mut __out = Vec::new(); \
                 while let core::option::Option::Some((__k, __v)) = __map.next_entry::<String, __NrVal>()? {{ __out.push((__k, __v)); }} \
                 core::result::Result::Ok(__NrVal::Map(__out)) \
             }} \
         }} \
         impl<'__vde> {sc}::Deserialize<'__vde> for __NrVal {{ \
             fn deserialize<__D2: {sc}::Deserializer<'__vde>>(__d: __D2) -> core::result::Result<Self, __D2::Error> {{ __d.deserialize_any(__NrValVis) }} \
         }} \
         struct __NrValErr(String); \
         impl core::fmt::Debug for __NrValErr {{ fn fmt(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(&self.0) }} }} \
         impl core::fmt::Display for __NrValErr {{ fn fmt(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(&self.0) }} }} \
         impl core::error::Error for __NrValErr {{}} \
         impl {sc}::de::Error for __NrValErr {{ fn custom<__T: core::fmt::Display>(__msg: __T) -> Self {{ __NrValErr(std::string::ToString::to_string(&__msg)) }} }} \
         struct __NrSeqDe(Vec<__NrVal>); \
         impl<'__vde> {sc}::de::SeqAccess<'__vde> for __NrSeqDe {{ \
             type Error = __NrValErr; \
             fn next_element_seed<__T: {sc}::de::DeserializeSeed<'__vde>>(&mut self, __seed: __T) -> core::result::Result<core::option::Option<__T::Value>, __NrValErr> {{ \
                 match self.0.pop() {{ \
                     core::option::Option::Some(__v) => core::result::Result::Ok(core::option::Option::Some(__seed.deserialize(__NrValDe(__v))?)), \
                     core::option::Option::None => core::result::Result::Ok(core::option::Option::None), \
                 }} \
             }} \
         }} \
         struct __NrMapDe(Vec<(String, __NrVal)>, core::option::Option<__NrVal>); \
         impl<'__vde> {sc}::de::MapAccess<'__vde> for __NrMapDe {{ \
             type Error = __NrValErr; \
             fn next_key_seed<__K: {sc}::de::DeserializeSeed<'__vde>>(&mut self, __seed: __K) -> core::result::Result<core::option::Option<__K::Value>, __NrValErr> {{ \
                 match self.0.pop() {{ \
                     core::option::Option::Some((__k, __v)) => {{ self.1 = core::option::Option::Some(__v); core::result::Result::Ok(core::option::Option::Some(__seed.deserialize(__NrValDe(__NrVal::Str(__k)))?)) }} \
                     core::option::Option::None => core::result::Result::Ok(core::option::Option::None), \
                 }} \
             }} \
             fn next_value_seed<__V: {sc}::de::DeserializeSeed<'__vde>>(&mut self, __seed: __V) -> core::result::Result<__V::Value, __NrValErr> {{ \
                 match self.1.take() {{ \
                     core::option::Option::Some(__v) => __seed.deserialize(__NrValDe(__v)), \
                     core::option::Option::None => core::result::Result::Err(<__NrValErr as {sc}::de::Error>::custom(\"missing map value\")), \
                 }} \
             }} \
         }} \
         struct __NrVarDe(core::option::Option<__NrVal>); \
         impl<'__vde> {sc}::de::VariantAccess<'__vde> for __NrVarDe {{ \
             type Error = __NrValErr; \
             fn unit_variant(self) -> core::result::Result<(), __NrValErr> {{ \
                 match self.0 {{ core::option::Option::None | core::option::Option::Some(__NrVal::Unit) => core::result::Result::Ok(()), _ => core::result::Result::Err(<__NrValErr as {sc}::de::Error>::custom(\"expected unit variant\")) }} \
             }} \
             fn newtype_variant_seed<__T: {sc}::de::DeserializeSeed<'__vde>>(self, __seed: __T) -> core::result::Result<__T::Value, __NrValErr> {{ \
                 match self.0 {{ core::option::Option::Some(__v) => __seed.deserialize(__NrValDe(__v)), core::option::Option::None => core::result::Result::Err(<__NrValErr as {sc}::de::Error>::custom(\"expected newtype variant\")) }} \
             }} \
             fn tuple_variant<__V: {sc}::de::Visitor<'__vde>>(self, _: usize, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ \
                 match self.0 {{ core::option::Option::Some(__v) => __NrValDe(__v).deserialize_seq(__vis), core::option::Option::None => core::result::Result::Err(<__NrValErr as {sc}::de::Error>::custom(\"expected tuple variant\")) }} \
             }} \
             fn struct_variant<__V: {sc}::de::Visitor<'__vde>>(self, _: &'static [&'static str], __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ \
                 match self.0 {{ core::option::Option::Some(__v) => __NrValDe(__v).deserialize_map(__vis), core::option::Option::None => core::result::Result::Err(<__NrValErr as {sc}::de::Error>::custom(\"expected struct variant\")) }} \
             }} \
         }} \
         struct __NrEnumDe(String, core::option::Option<__NrVal>); \
         impl<'__vde> {sc}::de::EnumAccess<'__vde> for __NrEnumDe {{ \
             type Error = __NrValErr; type Variant = __NrVarDe; \
             fn variant_seed<__V: {sc}::de::DeserializeSeed<'__vde>>(self, __seed: __V) -> core::result::Result<(__V::Value, __NrVarDe), __NrValErr> {{ \
                 let __v = __seed.deserialize(__NrValDe(__NrVal::Str(self.0)))?; \
                 core::result::Result::Ok((__v, __NrVarDe(self.1))) \
             }} \
         }} \
         struct __NrValDe(__NrVal); \
         impl<'__vde> {sc}::Deserializer<'__vde> for __NrValDe {{ \
             type Error = __NrValErr; \
             fn deserialize_any<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ \
                 match self.0 {{ \
                     __NrVal::Bool(__b) => __vis.visit_bool(__b), \
                     __NrVal::I64(__n) => __vis.visit_i64(__n), \
                     __NrVal::U64(__n) => __vis.visit_u64(__n), \
                     __NrVal::F64(__n) => __vis.visit_f64(__n), \
                     __NrVal::Str(__s) => __vis.visit_string(__s), \
                     __NrVal::Bytes(__b) => __vis.visit_byte_buf(__b), \
                     __NrVal::Unit => __vis.visit_unit(), \
                     __NrVal::None => __vis.visit_none(), \
                     __NrVal::Some(__v) => __vis.visit_some(__NrValDe(*__v)), \
                     __NrVal::Seq(mut __s) => {{ __s.reverse(); __vis.visit_seq(__NrSeqDe(__s)) }}, \
                     __NrVal::Map(mut __m) => {{ __m.reverse(); __vis.visit_map(__NrMapDe(__m, core::option::Option::None)) }}, \
                 }} \
             }} \
             fn deserialize_bool<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_i8<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_i16<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_i32<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_i64<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_u8<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_u16<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_u32<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_u64<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_f32<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_f64<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_char<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_str<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_string<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_bytes<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_byte_buf<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_option<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ \
                 match self.0 {{ __NrVal::Unit | __NrVal::None => __vis.visit_none(), __NrVal::Some(__v) => __vis.visit_some(__NrValDe(*__v)), __other => __vis.visit_some(__NrValDe(__other)) }} \
             }} \
             fn deserialize_unit<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ \
                 match self.0 {{ __NrVal::Unit | __NrVal::None => __vis.visit_unit(), _ => self.deserialize_any(__vis) }} \
             }} \
             fn deserialize_unit_struct<__V: {sc}::de::Visitor<'__vde>>(self, _: &'static str, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_unit(__vis) }} \
             fn deserialize_newtype_struct<__V: {sc}::de::Visitor<'__vde>>(self, _: &'static str, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ __vis.visit_newtype_struct(self) }} \
             fn deserialize_seq<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_tuple<__V: {sc}::de::Visitor<'__vde>>(self, _: usize, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_tuple_struct<__V: {sc}::de::Visitor<'__vde>>(self, _: &'static str, _: usize, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_map<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_struct<__V: {sc}::de::Visitor<'__vde>>(self, _: &'static str, _: &'static [&'static str], __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_enum<__V: {sc}::de::Visitor<'__vde>>(self, _: &'static str, _: &'static [&'static str], __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ \
                 match self.0 {{ \
                     __NrVal::Str(__s) => __vis.visit_enum(__NrEnumDe(__s, core::option::Option::None)), \
                     __NrVal::Map(mut __m) if __m.len() == 1 => {{ let (__k, __v) = __m.pop().unwrap(); __vis.visit_enum(__NrEnumDe(__k, core::option::Option::Some(__v))) }}, \
                     _ => core::result::Result::Err(<__NrValErr as {sc}::de::Error>::custom(\"expected enum\")), \
                 }} \
             }} \
             fn deserialize_identifier<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ self.deserialize_any(__vis) }} \
             fn deserialize_ignored_any<__V: {sc}::de::Visitor<'__vde>>(self, __vis: __V) -> core::result::Result<__V::Value, __NrValErr> {{ __vis.visit_unit() }} \
         }} "
    ));
}

fn emit_de_with_wrapper(out: &mut String, idx: usize, field_ty: &str, de_fn: &str, generics: &GenericSpec, sc: &str) -> String {
    let wname = format!("__NrDeWith{idx}");
    let mut impl_params = vec!["'__wde".to_string()];
    impl_params.extend(generics.raw_params.iter().cloned());
    let mut preds = Vec::new();
    if !generics.where_clause.is_empty() {
        let trimmed = generics
            .where_clause
            .strip_prefix("where")
            .unwrap_or(&generics.where_clause)
            .trim()
            .trim_end_matches(',');
        if !trimmed.is_empty() {
            preds.push(trimmed.to_string());
        }
    }
    for lt in &generics.lifetime_params {
        if lt != "'static" {
            preds.push(format!("'__wde: {lt}"));
        }
    }
    for tp in &generics.type_params {
        preds.push(format!("{tp}: {sc}::Deserialize<'__wde>"));
    }
    let wc = if preds.is_empty() {
        String::new()
    } else {
        format!(" where {}", preds.join(", "))
    };
    if generics.raw_params.is_empty() {
        out.push_str(&format!(
            "struct {wname}({field_ty}); \
             impl<'__wde> {sc}::Deserialize<'__wde> for {wname} {{ \
                 fn deserialize<__DW: {sc}::Deserializer<'__wde>>(__dw: __DW) -> core::result::Result<Self, __DW::Error> {{ \
                     core::result::Result::Ok({wname}({de_fn}(__dw)?)) \
                 }} \
             }} "
        ));
        wname
    } else {
        let gen_str = generics.raw_params.join(", ");
        let args_str = generics.arg_names.join(", ");
        let pt: Vec<String> = generics
            .lifetime_params
            .iter()
            .map(|lt| format!("&{lt} ()"))
            .chain(generics.type_params.iter().map(|tp| format!("*const {tp}")))
            .collect();
        let phantom = if pt.is_empty() {
            String::new()
        } else {
            format!(", core::marker::PhantomData<({},)>", pt.join(", "))
        };
        let phantom_init = if pt.is_empty() { "" } else { ", core::marker::PhantomData" };
        out.push_str(&format!(
            "struct {wname}<{gen_str}>({field_ty}{phantom}); \
             impl<{}> {sc}::Deserialize<'__wde> for {wname}<{args_str}>{wc} {{ \
                 fn deserialize<__DW: {sc}::Deserializer<'__wde>>(__dw: __DW) -> core::result::Result<Self, __DW::Error> {{ \
                     core::result::Result::Ok({wname}({de_fn}(__dw)?{phantom_init})) \
                 }} \
             }} ",
            impl_params.join(", ")
        ));
        format!("{wname}<{args_str}>")
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_named_fields_visitor_body(
    body: &mut String,
    vis_name: &str,
    ctor_prefix: &str,
    target_ty: &str,
    fs: &[FieldDetail],
    field_rule: RenameRule,
    container_default: &FieldDefault,
    deny_unknown: bool,
    generics: &GenericSpec,
    sc: &str,
    w_base: usize,
) -> (String, String, Vec<String>) {
    let parsed: Vec<(usize, &FieldDetail, SerdeField)> = fs.iter().enumerate().map(|(i, f)| (i, f, parse_serde_field(&f.attrs))).collect();
    let has_flatten = parsed.iter().any(|(_, _, fa)| !fa.skip_de && fa.flatten);
    let active: Vec<(usize, &FieldDetail, &SerdeField, String)> = parsed
        .iter()
        .filter(|(_, _, fa)| !fa.skip_de && !fa.flatten)
        .map(|(i, f, fa)| {
            let fnm = f.name.as_deref().unwrap_or("_");
            let wname = fa.rename_de.clone().unwrap_or_else(|| field_rule.apply_to_field(fnm));
            (*i, *f, fa, wname)
        })
        .collect();
    let wire_names: Vec<String> = active.iter().map(|(_, _, _, w)| w.clone()).collect();
    let fields_const = wire_names.iter().map(|w| string_literal(w)).collect::<Vec<_>>().join(", ");
    let mut de_with_tys: Vec<Option<String>> = vec![None; parsed.len()];
    for (i, f, fa) in &parsed {
        if !fa.skip_de
            && let Some(dfn) = &fa.de_with
        {
            de_with_tys[*i] = Some(emit_de_with_wrapper(body, w_base + *i, &f.ty, dfn, generics, sc));
        }
    }
    let (vdecl, vty, vctor) = visitor_decl_and_ctor(vis_name, target_ty, generics);
    let mut impl_params = vec!["'__de".to_string()];
    impl_params.extend(generics.raw_params.iter().cloned());
    let mut preds = Vec::new();
    if !generics.where_clause.is_empty() {
        let trimmed = generics
            .where_clause
            .strip_prefix("where")
            .unwrap_or(&generics.where_clause)
            .trim()
            .trim_end_matches(',');
        if !trimmed.is_empty() {
            preds.push(trimmed.to_string());
        }
    }
    for lt in &generics.lifetime_params {
        if lt != "'static" {
            preds.push(format!("'__de: {lt}"));
        }
    }
    for tp in &generics.type_params {
        preds.push(format!("{tp}: {sc}::Deserialize<'__de>"));
    }
    let wc = if preds.is_empty() {
        String::new()
    } else {
        format!(" where {}", preds.join(", "))
    };
    let full_target = generic_type_expr(target_ty, generics);
    let mut map_body = String::new();
    for (i, f, fa) in &parsed {
        if !fa.skip_de && !fa.flatten {
            map_body.push_str(&format!(
                "let mut __f{i}: core::option::Option<{}> = core::option::Option::None; ",
                f.ty
            ));
        }
    }
    if has_flatten {
        map_body.push_str("let mut __flat_entries: Vec<(String, __NrVal)> = Vec::new(); ");
        map_body
            .push_str("while let core::option::Option::Some((__k, __v)) = __map.next_entry::<String, __NrVal>()? { match __k.as_str() { ");
        for (i, f, fa, wname) in &active {
            let mut pats = vec![string_literal(wname)];
            for al in &fa.aliases {
                pats.push(string_literal(al));
            }
            let wlit = string_literal(wname);
            let de_expr = if let Some(wty) = &de_with_tys[*i] {
                format!(
                    "<{wty} as {sc}::Deserialize>::deserialize(__NrValDe(__v)).map_err(|__e| <__A::Error as {sc}::de::Error>::custom(__e.0))?.0"
                )
            } else {
                format!(
                    "<{} as {sc}::Deserialize>::deserialize(__NrValDe(__v)).map_err(|__e| <__A::Error as {sc}::de::Error>::custom(__e.0))?",
                    f.ty
                )
            };
            map_body.push_str(&format!(
                "{} => {{ if __f{i}.is_some() {{ return core::result::Result::Err(<__A::Error as {sc}::de::Error>::duplicate_field({wlit})); }} __f{i} = core::option::Option::Some({de_expr}); }} ",
                pats.join(" | ")
            ));
        }
        map_body.push_str("_ => { __flat_entries.push((__k, __v)); } } } ");
    } else {
        let fenum = format!("__NrField_{vis_name}_{}", clean_ident(target_ty));
        let fvis = format!("__NrFieldVis_{vis_name}_{}", clean_ident(target_ty));
        let mut fvars: Vec<String> = active.iter().map(|(i, _, _, _)| format!("__F{i}")).collect();
        if !deny_unknown {
            fvars.push("__Ignore".to_string());
        }
        let mut fmatch = String::new();
        for (i, _, fa, wname) in &active {
            let mut pats = vec![string_literal(wname)];
            for al in &fa.aliases {
                pats.push(string_literal(al));
            }
            fmatch.push_str(&format!("{} => core::result::Result::Ok({fenum}::__F{i}), ", pats.join(" | ")));
        }
        if deny_unknown {
            fmatch.push_str(&format!(
                "__other => core::result::Result::Err(<__E as {sc}::de::Error>::unknown_field(__other, &[{fields_const}]))"
            ));
        } else {
            fmatch.push_str(&format!("_ => core::result::Result::Ok({fenum}::__Ignore)"));
        }
        body.push_str(&format!(
            "enum {fenum} {{ {} }} \
             struct {fvis}; \
             impl<'__fde> {sc}::de::Visitor<'__fde> for {fvis} {{ \
                 type Value = {fenum}; \
                 fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"field identifier\") }} \
                 fn visit_str<__E: {sc}::de::Error>(self, __v: &str) -> core::result::Result<{fenum}, __E> {{ match __v {{ {fmatch} }} }} \
             }} \
             impl<'__fde> {sc}::Deserialize<'__fde> for {fenum} {{ \
                 fn deserialize<__FD: {sc}::Deserializer<'__fde>>(__fd: __FD) -> core::result::Result<Self, __FD::Error> {{ __fd.deserialize_identifier({fvis}) }} \
             }} ",
            fvars.join(", ")
        ));
        map_body.push_str(&format!(
            "while let core::option::Option::Some(__key) = __map.next_key::<{fenum}>()? {{ match __key {{ "
        ));
        for (i, f, _, wname) in &active {
            let wlit = string_literal(wname);
            let val_read = if let Some(wty) = &de_with_tys[*i] {
                format!("__map.next_value::<{wty}>()?.0")
            } else {
                format!("__map.next_value::<{}>()?", f.ty)
            };
            map_body.push_str(&format!(
                "{fenum}::__F{i} => {{ if __f{i}.is_some() {{ return core::result::Result::Err(<__A::Error as {sc}::de::Error>::duplicate_field({wlit})); }} __f{i} = core::option::Option::Some({val_read}); }} "
            ));
        }
        if !deny_unknown {
            map_body.push_str(&format!(
                "{fenum}::__Ignore => {{ let _ = __map.next_value::<{sc}::de::IgnoredAny>()?; }} "
            ));
        }
        map_body.push_str("} } ");
    }
    let uses_container_def =
        !matches!(container_default, FieldDefault::None) && active.iter().any(|(_, _, fa, _)| matches!(fa.default, FieldDefault::None));
    if uses_container_def {
        let def_call = match container_default {
            FieldDefault::Path(p) => format!("{p}()"),
            _ => format!("<{full_target} as core::default::Default>::default()"),
        };
        let cond = active
            .iter()
            .filter(|(_, _, fa, _)| matches!(fa.default, FieldDefault::None))
            .map(|(i, _, _, _)| format!("__f{i}.is_none()"))
            .collect::<Vec<_>>()
            .join(" || ");
        map_body.push_str(&format!(
            "let __cdef: core::option::Option<{full_target}> = if {cond} {{ core::option::Option::Some({def_call}) }} else {{ core::option::Option::None }}; "
        ));
    }
    let mut flat_count = parsed.iter().filter(|(_, _, fa)| !fa.skip_de && fa.flatten).count();
    let mut field_inits = Vec::new();
    for (i, f, fa) in &parsed {
        let fnm = f.name.as_deref().unwrap_or("_");
        if fa.skip_de {
            let init = match &fa.default {
                FieldDefault::Path(p) => format!("{p}()"),
                _ => "core::default::Default::default()".to_string(),
            };
            field_inits.push(format!("{fnm}: {init}"));
        } else if fa.flatten {
            flat_count -= 1;
            let map_expr = if flat_count == 0 {
                "__NrVal::Map(__flat_entries)".to_string()
            } else {
                "__sd_clone_val(&__NrVal::Map(__flat_entries))".to_string()
            };
            let init = if let Some(wty) = &de_with_tys[*i] {
                format!(
                    "<{wty} as {sc}::Deserialize>::deserialize(__NrValDe({map_expr})).map_err(|__e| <__A::Error as {sc}::de::Error>::custom(__e.0))?.0"
                )
            } else {
                format!(
                    "<{} as {sc}::Deserialize>::deserialize(__NrValDe({map_expr})).map_err(|__e| <__A::Error as {sc}::de::Error>::custom(__e.0))?",
                    f.ty
                )
            };
            field_inits.push(format!("{fnm}: {init}"));
        } else {
            let wname = fa.rename_de.clone().unwrap_or_else(|| field_rule.apply_to_field(fnm));
            let wlit = string_literal(&wname);
            let fallback = match &fa.default {
                FieldDefault::Path(p) => format!("{p}()"),
                FieldDefault::Default => "core::default::Default::default()".to_string(),
                FieldDefault::None => {
                    if uses_container_def {
                        format!("__cdef.as_ref().unwrap().{fnm}.clone()")
                    } else {
                        format!("return core::result::Result::Err(<__A::Error as {sc}::de::Error>::missing_field({wlit}))")
                    }
                }
            };
            map_body.push_str(&format!(
                "let __v{i} = match __f{i} {{ core::option::Option::Some(__v) => __v, core::option::Option::None => {fallback} }}; "
            ));
            field_inits.push(format!("{fnm}: __v{i}"));
        }
    }
    map_body.push_str(&format!("core::result::Result::Ok({ctor_prefix} {{ {} }})", field_inits.join(", ")));
    let mut seq_method = String::new();
    if !has_flatten && !uses_container_def {
        let mut sb = String::new();
        let mut seq_inits = Vec::new();
        let mut seq_idx = 0usize;
        for (i, f, fa) in &parsed {
            let fnm = f.name.as_deref().unwrap_or("_");
            if fa.skip_de {
                let init = match &fa.default {
                    FieldDefault::Path(p) => format!("{p}()"),
                    _ => "core::default::Default::default()".to_string(),
                };
                seq_inits.push(format!("{fnm}: {init}"));
            } else {
                let elem_read = if let Some(wty) = &de_with_tys[*i] {
                    format!(
                        "match __seq.next_element::<{wty}>()? {{ core::option::Option::Some(__w) => core::option::Option::Some(__w.0), core::option::Option::None => core::option::Option::None }}"
                    )
                } else {
                    format!("__seq.next_element::<{}>()?", f.ty)
                };
                let missing = match &fa.default {
                    FieldDefault::Path(p) => format!("{p}()"),
                    FieldDefault::Default => "core::default::Default::default()".to_string(),
                    FieldDefault::None => {
                        format!("return core::result::Result::Err(<__A::Error as {sc}::de::Error>::invalid_length({seq_idx}usize, &self))")
                    }
                };
                sb.push_str(&format!(
                    "let __s{i} = match {elem_read} {{ core::option::Option::Some(__v) => __v, core::option::Option::None => {missing} }}; "
                ));
                seq_inits.push(format!("{fnm}: __s{i}"));
                seq_idx += 1;
            }
        }
        sb.push_str(&format!("core::result::Result::Ok({ctor_prefix} {{ {} }})", seq_inits.join(", ")));
        seq_method = format!(
            "fn visit_seq<__A: {sc}::de::SeqAccess<'__de>>(self, mut __seq: __A) -> core::result::Result<Self::Value, __A::Error> {{ {sb} }} "
        );
    }
    body.push_str(&format!(
        "{vdecl} \
         impl<{}> {sc}::de::Visitor<'__de> for {vty}{wc} {{ \
             type Value = {full_target}; \
             fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"struct {target_ty}\") }} \
             {seq_method} \
             fn visit_map<__A: {sc}::de::MapAccess<'__de>>(self, mut __map: __A) -> core::result::Result<Self::Value, __A::Error> {{ {map_body} }} \
         }} ",
        impl_params.join(", ")
    ));
    (vctor, format!("&[{fields_const}]"), wire_names)
}

fn emit_serde_struct_de(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    let ca = parse_serde_container(container_attrs);
    let sc = &ca.crate_path;
    let hdr = serde_de_header(generics, sc, name, ca.bound_de.as_deref());
    let wire_type_name = ca.rename_de.as_deref().unwrap_or(clean_ident(name));
    let wire_type_lit = string_literal(wire_type_name);
    let full_target = generic_type_expr(name, generics);
    let mut body = String::new();
    if let Some(from_ty) = &ca.from_ty {
        body.push_str(&format!(
            "let __v = <{from_ty} as {sc}::Deserialize<'__de>>::deserialize(__deserializer)?; core::result::Result::Ok(core::convert::From::from(__v))"
        ));
    } else if let Some(tf_ty) = &ca.try_from_ty {
        body.push_str(&format!(
            "let __v = <{tf_ty} as {sc}::Deserialize<'__de>>::deserialize(__deserializer)?; core::convert::TryFrom::try_from(__v).map_err(<__D::Error as {sc}::de::Error>::custom)"
        ));
    } else if ca.transparent {
        match detail {
            FieldsDetail::Unit => {
                body.push_str(&format!(
                    "let _ = <() as {sc}::Deserialize<'__de>>::deserialize(__deserializer)?; core::result::Result::Ok({name})"
                ));
            }
            FieldsDetail::Tuple(fs) => {
                let mut exprs = Vec::new();
                for f in fs {
                    let fa = parse_serde_field(&f.attrs);
                    if fa.skip_de {
                        let d = match &fa.default {
                            FieldDefault::Path(p) => format!("{p}()"),
                            _ => "core::default::Default::default()".to_string(),
                        };
                        exprs.push(d);
                    } else if let Some(dfn) = fa.de_with {
                        exprs.push(format!("{dfn}(__deserializer)?"));
                    } else {
                        exprs.push(format!("<{} as {sc}::Deserialize<'__de>>::deserialize(__deserializer)?", f.ty));
                    }
                }
                body.push_str(&format!("core::result::Result::Ok({name}({}))", exprs.join(", ")));
            }
            FieldsDetail::Named(fs) => {
                let mut inits = Vec::new();
                for f in fs {
                    let fnm = f.name.as_deref().unwrap_or("_");
                    let fa = parse_serde_field(&f.attrs);
                    if fa.skip_de {
                        let d = match &fa.default {
                            FieldDefault::Path(p) => format!("{p}()"),
                            _ => "core::default::Default::default()".to_string(),
                        };
                        inits.push(format!("{fnm}: {d}"));
                    } else if let Some(dfn) = fa.de_with {
                        inits.push(format!("{fnm}: {dfn}(__deserializer)?"));
                    } else {
                        inits.push(format!(
                            "{fnm}: <{} as {sc}::Deserialize<'__de>>::deserialize(__deserializer)?",
                            f.ty
                        ));
                    }
                }
                body.push_str(&format!("core::result::Result::Ok({name} {{ {} }})", inits.join(", ")));
            }
        }
    } else {
        match detail {
            FieldsDetail::Unit => {
                let (vdecl, vty, vctor) = visitor_decl_and_ctor("__NrUnitVis", name, generics);
                let mut impl_params = vec!["'__de".to_string()];
                impl_params.extend(generics.raw_params.iter().cloned());
                body.push_str(&format!(
                    "{vdecl} \
                     impl<{}> {sc}::de::Visitor<'__de> for {vty} {{ \
                         type Value = {full_target}; \
                         fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"unit struct {name}\") }} \
                         fn visit_unit<__E: {sc}::de::Error>(self) -> core::result::Result<Self::Value, __E> {{ core::result::Result::Ok({name}) }} \
                     }} \
                     __deserializer.deserialize_unit_struct({wire_type_lit}, {vctor})",
                    impl_params.join(", ")
                ));
            }
            FieldsDetail::Tuple(fs) => {
                let parsed: Vec<(usize, &FieldDetail, SerdeField)> =
                    fs.iter().enumerate().map(|(i, f)| (i, f, parse_serde_field(&f.attrs))).collect();
                let active_count = parsed.iter().filter(|(_, _, fa)| !fa.skip_de).count();
                let (vdecl, vty, vctor) = visitor_decl_and_ctor("__NrTupVis", name, generics);
                let mut impl_params = vec!["'__de".to_string()];
                impl_params.extend(generics.raw_params.iter().cloned());
                let mut preds = Vec::new();
                if !generics.where_clause.is_empty() {
                    let trimmed = generics
                        .where_clause
                        .strip_prefix("where")
                        .unwrap_or(&generics.where_clause)
                        .trim()
                        .trim_end_matches(',');
                    if !trimmed.is_empty() {
                        preds.push(trimmed.to_string());
                    }
                }
                for lt in &generics.lifetime_params {
                    if lt != "'static" {
                        preds.push(format!("'__de: {lt}"));
                    }
                }
                for tp in &generics.type_params {
                    preds.push(format!("{tp}: {sc}::Deserialize<'__de>"));
                }
                let wc = if preds.is_empty() {
                    String::new()
                } else {
                    format!(" where {}", preds.join(", "))
                };
                if fs.len() == 1 && active_count == 1 {
                    let (_, f, fa) = &parsed[0];
                    let read_nt = if let Some(dfn) = &fa.de_with {
                        format!("{dfn}(__d2)?")
                    } else {
                        format!("<{} as {sc}::Deserialize<'__de>>::deserialize(__d2)?", f.ty)
                    };
                    let read_seq = if let Some(dfn) = &fa.de_with {
                        let wty = emit_de_with_wrapper(&mut body, 0, &f.ty, dfn, generics, sc);
                        format!(
                            "match __seq.next_element::<{wty}>()? {{ core::option::Option::Some(__w) => __w.0, core::option::Option::None => return core::result::Result::Err(<__A::Error as {sc}::de::Error>::invalid_length(0usize, &self)) }}"
                        )
                    } else {
                        format!(
                            "match __seq.next_element::<{}>()? {{ core::option::Option::Some(__v) => __v, core::option::Option::None => return core::result::Result::Err(<__A::Error as {sc}::de::Error>::invalid_length(0usize, &self)) }}",
                            f.ty
                        )
                    };
                    body.push_str(&format!(
                        "{vdecl} \
                         impl<{}> {sc}::de::Visitor<'__de> for {vty}{wc} {{ \
                             type Value = {full_target}; \
                             fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"tuple struct {name}\") }} \
                             fn visit_newtype_struct<__D2: {sc}::Deserializer<'__de>>(self, __d2: __D2) -> core::result::Result<Self::Value, __D2::Error> {{ core::result::Result::Ok({name}({read_nt})) }} \
                             fn visit_seq<__A: {sc}::de::SeqAccess<'__de>>(self, mut __seq: __A) -> core::result::Result<Self::Value, __A::Error> {{ core::result::Result::Ok({name}({read_seq})) }} \
                         }} \
                         __deserializer.deserialize_newtype_struct({wire_type_lit}, {vctor})",
                        impl_params.join(", ")
                    ));
                } else {
                    let mut de_with_tys: Vec<Option<String>> = vec![None; parsed.len()];
                    for (i, f, fa) in &parsed {
                        if !fa.skip_de
                            && let Some(dfn) = &fa.de_with
                        {
                            de_with_tys[*i] = Some(emit_de_with_wrapper(&mut body, *i, &f.ty, dfn, generics, sc));
                        }
                    }
                    let mut sb = String::new();
                    let mut elems = Vec::new();
                    let mut seq_idx = 0usize;
                    for (i, f, fa) in &parsed {
                        if fa.skip_de {
                            let d = match &fa.default {
                                FieldDefault::Path(p) => format!("{p}()"),
                                _ => "core::default::Default::default()".to_string(),
                            };
                            elems.push(d);
                        } else {
                            let read = if let Some(wty) = &de_with_tys[*i] {
                                format!(
                                    "match __seq.next_element::<{wty}>()? {{ core::option::Option::Some(__w) => core::option::Option::Some(__w.0), core::option::Option::None => core::option::Option::None }}"
                                )
                            } else {
                                format!("__seq.next_element::<{}>()?", f.ty)
                            };
                            let missing = match &fa.default {
                                FieldDefault::Path(p) => format!("{p}()"),
                                FieldDefault::Default => "core::default::Default::default()".to_string(),
                                FieldDefault::None => {
                                    format!(
                                        "return core::result::Result::Err(<__A::Error as {sc}::de::Error>::invalid_length({seq_idx}usize, &self))"
                                    )
                                }
                            };
                            sb.push_str(&format!(
                                "let __e{i} = match {read} {{ core::option::Option::Some(__v) => __v, core::option::Option::None => {missing} }}; "
                            ));
                            elems.push(format!("__e{i}"));
                            seq_idx += 1;
                        }
                    }
                    sb.push_str(&format!("core::result::Result::Ok({name}({}))", elems.join(", ")));
                    body.push_str(&format!(
                        "{vdecl} \
                         impl<{}> {sc}::de::Visitor<'__de> for {vty}{wc} {{ \
                             type Value = {full_target}; \
                             fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"tuple struct {name}\") }} \
                             fn visit_seq<__A: {sc}::de::SeqAccess<'__de>>(self, mut __seq: __A) -> core::result::Result<Self::Value, __A::Error> {{ {sb} }} \
                         }} \
                         __deserializer.deserialize_tuple_struct({wire_type_lit}, {active_count}usize, {vctor})",
                        impl_params.join(", ")
                    ));
                }
            }
            FieldsDetail::Named(fs) => {
                let has_flatten = fs.iter().any(|f| {
                    let fa = parse_serde_field(&f.attrs);
                    !fa.skip_de && fa.flatten
                });
                if has_flatten {
                    emit_nr_val_helpers(&mut body, sc);
                }
                let (vctor, fields_slice, _) = emit_named_fields_visitor_body(
                    &mut body,
                    "__NrStVis",
                    name,
                    name,
                    fs,
                    ca.rename_all_de,
                    &ca.default,
                    ca.deny_unknown_fields,
                    generics,
                    sc,
                    0,
                );
                if has_flatten {
                    body.push_str(&format!("__deserializer.deserialize_map({vctor})"));
                } else {
                    body.push_str(&format!(
                        "__deserializer.deserialize_struct({wire_type_lit}, {fields_slice}, {vctor})"
                    ));
                }
            }
        }
    }
    let body = qualify_serde_helpers(&body, name);
    out.push_str(&format!(
        "{hdr} {{ fn deserialize<__D: {sc}::Deserializer<'__de>>(__deserializer: __D) -> core::result::Result<Self, __D::Error> {{ use {sc}::de::DeserializeSeed as _; use {sc}::de::EnumAccess as _; use {sc}::de::MapAccess as _; use {sc}::de::SeqAccess as _; use {sc}::de::VariantAccess as _; use {sc}::de::Visitor as _; use {sc}::Deserializer as _; {body} }} }}\n"
    ));
}

fn emit_tuple_variant_visitor(
    body: &mut String,
    vis_name: &str,
    ctor_prefix: &str,
    target_ty: &str,
    fs: &[FieldDetail],
    generics: &GenericSpec,
    sc: &str,
) -> String {
    let (vdecl, vty, vctor) = visitor_decl_and_ctor(vis_name, target_ty, generics);
    let mut impl_params = vec!["'__de".to_string()];
    impl_params.extend(generics.raw_params.iter().cloned());
    let mut preds = Vec::new();
    if !generics.where_clause.is_empty() {
        let trimmed = generics
            .where_clause
            .strip_prefix("where")
            .unwrap_or(&generics.where_clause)
            .trim()
            .trim_end_matches(',');
        if !trimmed.is_empty() {
            preds.push(trimmed.to_string());
        }
    }
    for lt in &generics.lifetime_params {
        if lt != "'static" {
            preds.push(format!("'__de: {lt}"));
        }
    }
    for tp in &generics.type_params {
        preds.push(format!("{tp}: {sc}::Deserialize<'__de>"));
    }
    let wc = if preds.is_empty() {
        String::new()
    } else {
        format!(" where {}", preds.join(", "))
    };
    let full_target = generic_type_expr(target_ty, generics);
    let mut sb = String::new();
    let mut elems = Vec::new();
    for (i, f) in fs.iter().enumerate() {
        let fa = parse_serde_field(&f.attrs);
        if fa.skip_de {
            let d = match &fa.default {
                FieldDefault::Path(p) => format!("{p}()"),
                _ => "core::default::Default::default()".to_string(),
            };
            elems.push(d);
        } else {
            let missing = match &fa.default {
                FieldDefault::Path(p) => format!("{p}()"),
                FieldDefault::Default => "core::default::Default::default()".to_string(),
                FieldDefault::None => {
                    format!("return core::result::Result::Err(<__A::Error as {sc}::de::Error>::invalid_length({i}usize, &self))")
                }
            };
            sb.push_str(&format!(
                "let __e{i} = match __seq.next_element::<{}>()? {{ core::option::Option::Some(__v) => __v, core::option::Option::None => {missing} }}; ",
                f.ty
            ));
            elems.push(format!("__e{i}"));
        }
    }
    sb.push_str(&format!("core::result::Result::Ok({ctor_prefix}({}))", elems.join(", ")));
    body.push_str(&format!(
        "{vdecl} \
         impl<{}> {sc}::de::Visitor<'__de> for {vty}{wc} {{ \
             type Value = {full_target}; \
             fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"tuple variant\") }} \
             fn visit_seq<__A: {sc}::de::SeqAccess<'__de>>(self, mut __seq: __A) -> core::result::Result<Self::Value, __A::Error> {{ {sb} }} \
         }} ",
        impl_params.join(", ")
    ));
    vctor
}

fn emit_serde_enum_de(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let ca = parse_serde_container(container_attrs);
    let sc = &ca.crate_path;
    let hdr = serde_de_header(generics, sc, name, ca.bound_de.as_deref());
    let wire_type_name = ca.rename_de.as_deref().unwrap_or(clean_ident(name));
    let wire_type_lit = string_literal(wire_type_name);
    let full_target = generic_type_expr(name, generics);
    if let Some(from_ty) = &ca.from_ty {
        out.push_str(&format!(
            "{hdr} {{ fn deserialize<__D: {sc}::Deserializer<'__de>>(__deserializer: __D) -> core::result::Result<Self, __D::Error> {{ let __v = <{from_ty} as {sc}::Deserialize<'__de>>::deserialize(__deserializer)?; core::result::Result::Ok(core::convert::From::from(__v)) }} }}\n"
        ));
        return;
    }
    if let Some(tf_ty) = &ca.try_from_ty {
        out.push_str(&format!(
            "{hdr} {{ fn deserialize<__D: {sc}::Deserializer<'__de>>(__deserializer: __D) -> core::result::Result<Self, __D::Error> {{ let __v = <{tf_ty} as {sc}::Deserialize<'__de>>::deserialize(__deserializer)?; core::convert::TryFrom::try_from(__v).map_err(<__D::Error as {sc}::de::Error>::custom) }} }}\n"
        ));
        return;
    }
    let parsed_vars: Vec<(usize, &VariantSpec, SerdeVariant, String)> = variants
        .iter()
        .enumerate()
        .map(|(i, v)| {
            let va = parse_serde_variant(&v.attrs);
            let wname = va.rename_de.clone().unwrap_or_else(|| ca.rename_all_de.apply_to_variant(&v.name));
            (i, v, va, wname)
        })
        .filter(|(_, _, va, _)| !va.skip_de)
        .collect();
    if parsed_vars.is_empty() {
        out.push_str(&format!(
            "{hdr} {{ fn deserialize<__D: {sc}::Deserializer<'__de>>(_deserializer: __D) -> core::result::Result<Self, __D::Error> {{ core::result::Result::Err(<__D::Error as {sc}::de::Error>::custom(\"cannot deserialize empty enum\")) }} }}\n"
        ));
        return;
    }
    let other_var = parsed_vars.iter().find(|(_, _, va, _)| va.other);
    let var_names_const = parsed_vars
        .iter()
        .filter(|(_, _, va, _)| !va.other)
        .map(|(_, _, _, w)| string_literal(w))
        .collect::<Vec<_>>()
        .join(", ");
    let mut body = String::new();
    let mut w_counter = 0usize;
    if ca.untagged {
        emit_nr_val_helpers(&mut body, sc);
        body.push_str(&format!(
            "let __raw = <__NrVal as {sc}::Deserialize<'__de>>::deserialize(__deserializer)?; "
        ));
        for (i, v, va, _) in &parsed_vars {
            let frule = va.rename_all_de.unwrap_or(ca.rename_all_fields_de);
            match &v.detail {
                FieldsDetail::Unit => {
                    body.push_str(&format!(
                        "if let __NrVal::Unit | __NrVal::None = __raw {{ return core::result::Result::Ok(Self::{}); }} ",
                        v.name
                    ));
                }
                FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                    let fa = parse_serde_field(&fs[0].attrs);
                    let try_expr = if let Some(dfn) = fa.de_with.or(va.de_with.clone()) {
                        format!("{dfn}(__NrValDe(__sd_clone_val(&__raw)))")
                    } else {
                        format!(
                            "<{} as {sc}::Deserialize>::deserialize(__NrValDe(__sd_clone_val(&__raw)))",
                            fs[0].ty
                        )
                    };
                    body.push_str(&format!(
                        "if let core::result::Result::Ok(__v) = {try_expr} {{ return core::result::Result::Ok(Self::{}(__v)); }} ",
                        v.name
                    ));
                }
                FieldsDetail::Tuple(fs) => {
                    let vctor = emit_tuple_variant_visitor(
                        &mut body,
                        &format!("__NrUtTup{i}"),
                        &format!("{name}::{}", v.name),
                        name,
                        fs,
                        generics,
                        sc,
                    );
                    body.push_str(&format!(
                        "if let core::result::Result::Ok(__v) = __NrValDe(__sd_clone_val(&__raw)).deserialize_tuple({}usize, {vctor}) {{ return core::result::Result::Ok(__v); }} ",
                        fs.len()
                    ));
                }
                FieldsDetail::Named(fs) => {
                    let (vctor, fslice, _) = emit_named_fields_visitor_body(
                        &mut body,
                        &format!("__NrUtSt{i}"),
                        &format!("{name}::{}", v.name),
                        name,
                        fs,
                        frule,
                        &FieldDefault::None,
                        ca.deny_unknown_fields,
                        generics,
                        sc,
                        w_counter,
                    );
                    w_counter += fs.len() + 1;
                    body.push_str(&format!(
                        "if let core::result::Result::Ok(__v) = __NrValDe(__sd_clone_val(&__raw)).deserialize_struct({}, {fslice}, {vctor}) {{ return core::result::Result::Ok(__v); }} ",
                        string_literal(&v.name)
                    ));
                }
            }
        }
        body.push_str(&format!(
            "core::result::Result::Err(<__D::Error as {sc}::de::Error>::custom(\"data did not match any variant of untagged enum {name}\"))"
        ));
    } else if let (Some(tag_key), Some(content_key)) = (&ca.tag, &ca.content) {
        emit_nr_val_helpers(&mut body, sc);
        let tlit = string_literal(tag_key);
        let clit = string_literal(content_key);
        let mut match_arms = String::new();
        for (i, v, va, wname) in &parsed_vars {
            if va.other {
                continue;
            }
            let frule = va.rename_all_de.unwrap_or(ca.rename_all_fields_de);
            let mut pats = vec![string_literal(wname)];
            for al in &va.aliases {
                pats.push(string_literal(al));
            }
            match &v.detail {
                FieldsDetail::Unit => {
                    match_arms.push_str(&format!("{} => core::result::Result::Ok({name}::{}), ", pats.join(" | "), v.name));
                }
                FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                    match_arms.push_str(&format!(
                        "{} => {{ let __cv = match __cval {{ core::option::Option::Some(__c) => __c, core::option::Option::None => return core::result::Result::Err(<__A::Error as {sc}::de::Error>::missing_field({clit})) }}; let __v = <{} as {sc}::Deserialize>::deserialize(__NrValDe(__cv)).map_err(|__e| <__A::Error as {sc}::de::Error>::custom(__e.0))?; core::result::Result::Ok({name}::{}(__v)) }} ",
                        pats.join(" | "),
                        fs[0].ty,
                        v.name
                    ));
                }
                FieldsDetail::Tuple(fs) => {
                    let vctor = emit_tuple_variant_visitor(
                        &mut body,
                        &format!("__NrAdjDeTup{i}"),
                        &format!("{name}::{}", v.name),
                        name,
                        fs,
                        generics,
                        sc,
                    );
                    match_arms.push_str(&format!(
                        "{} => {{ let __cv = match __cval {{ core::option::Option::Some(__c) => __c, core::option::Option::None => return core::result::Result::Err(<__A::Error as {sc}::de::Error>::missing_field({clit})) }}; __NrValDe(__cv).deserialize_tuple({}usize, {vctor}).map_err(|__e| <__A::Error as {sc}::de::Error>::custom(__e.0)) }} ",
                        pats.join(" | "),
                        fs.len()
                    ));
                }
                FieldsDetail::Named(fs) => {
                    let (vctor, fslice, _) = emit_named_fields_visitor_body(
                        &mut body,
                        &format!("__NrAdjDeSt{i}"),
                        &format!("{name}::{}", v.name),
                        name,
                        fs,
                        frule,
                        &FieldDefault::None,
                        ca.deny_unknown_fields,
                        generics,
                        sc,
                        w_counter,
                    );
                    w_counter += fs.len() + 1;
                    match_arms.push_str(&format!(
                        "{} => {{ let __cv = match __cval {{ core::option::Option::Some(__c) => __c, core::option::Option::None => return core::result::Result::Err(<__A::Error as {sc}::de::Error>::missing_field({clit})) }}; __NrValDe(__cv).deserialize_struct({}, {fslice}, {vctor}).map_err(|__e| <__A::Error as {sc}::de::Error>::custom(__e.0)) }} ",
                        pats.join(" | "),
                        string_literal(&v.name)
                    ));
                }
            }
        }
        if let Some((_, ov, _, _)) = other_var {
            match_arms.push_str(&format!("_ => core::result::Result::Ok({name}::{})", ov.name));
        } else {
            match_arms.push_str(&format!(
                "__other => core::result::Result::Err(<__A::Error as {sc}::de::Error>::unknown_variant(__other, &[{var_names_const}]))"
            ));
        }
        let unk_arm = if ca.deny_unknown_fields {
            format!("__k => return core::result::Result::Err(<__A::Error as {sc}::de::Error>::unknown_field(__k, &[{tlit}, {clit}]))")
        } else {
            format!("_ => {{ let _ = __map.next_value::<{sc}::de::IgnoredAny>()?; }}")
        };
        let (vdecl, vty, vctor) = visitor_decl_and_ctor("__NrAdjVis", name, generics);
        let mut impl_params = vec!["'__de".to_string()];
        impl_params.extend(generics.raw_params.iter().cloned());
        let mut preds = Vec::new();
        for lt in &generics.lifetime_params {
            if lt != "'static" {
                preds.push(format!("'__de: {lt}"));
            }
        }
        for tp in &generics.type_params {
            preds.push(format!("{tp}: {sc}::Deserialize<'__de>"));
        }
        let wc = if preds.is_empty() {
            String::new()
        } else {
            format!(" where {}", preds.join(", "))
        };
        body.push_str(&format!(
            "{vdecl} \
             impl<{}> {sc}::de::Visitor<'__de> for {vty}{wc} {{ \
                 type Value = {full_target}; \
                 fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"adjacently tagged enum {name}\") }} \
                 fn visit_map<__A: {sc}::de::MapAccess<'__de>>(self, mut __map: __A) -> core::result::Result<Self::Value, __A::Error> {{ \
                     let mut __tval: core::option::Option<String> = core::option::Option::None; \
                     let mut __cval: core::option::Option<__NrVal> = core::option::Option::None; \
                     while let core::option::Option::Some(__k) = __map.next_key::<String>()? {{ \
                         match __k.as_str() {{ \
                             {tlit} => {{ if __tval.is_some() {{ return core::result::Result::Err(<__A::Error as {sc}::de::Error>::duplicate_field({tlit})); }} __tval = core::option::Option::Some(__map.next_value::<String>()?); }} \
                             {clit} => {{ if __cval.is_some() {{ return core::result::Result::Err(<__A::Error as {sc}::de::Error>::duplicate_field({clit})); }} __cval = core::option::Option::Some(__map.next_value::<__NrVal>()?); }} \
                             {unk_arm} \
                         }} \
                     }} \
                     let __tag = match __tval {{ core::option::Option::Some(__t) => __t, core::option::Option::None => return core::result::Result::Err(<__A::Error as {sc}::de::Error>::missing_field({tlit})) }}; \
                     match __tag.as_str() {{ {match_arms} }} \
                 }} \
             }} \
             __deserializer.deserialize_map({vctor})",
            impl_params.join(", ")
        ));
    } else if let Some(tag_key) = &ca.tag {
        emit_nr_val_helpers(&mut body, sc);
        let tlit = string_literal(tag_key);
        let mut match_arms = String::new();
        for (i, v, va, wname) in &parsed_vars {
            if va.other {
                continue;
            }
            let frule = va.rename_all_de.unwrap_or(ca.rename_all_fields_de);
            let mut pats = vec![string_literal(wname)];
            for al in &va.aliases {
                pats.push(string_literal(al));
            }
            match &v.detail {
                FieldsDetail::Unit => {
                    if ca.deny_unknown_fields {
                        match_arms.push_str(&format!(
                            "{} => {{ if !__rest.is_empty() {{ return core::result::Result::Err(<__A::Error as {sc}::de::Error>::unknown_field(&__rest[0].0, &[])); }} core::result::Result::Ok({name}::{}) }} ",
                            pats.join(" | "),
                            v.name
                        ));
                    } else {
                        match_arms.push_str(&format!("{} => core::result::Result::Ok({name}::{}), ", pats.join(" | "), v.name));
                    }
                }
                FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                    match_arms.push_str(&format!(
                        "{} => {{ let __v = <{} as {sc}::Deserialize>::deserialize(__NrValDe(__NrVal::Map(__rest))).map_err(|__e| <__A::Error as {sc}::de::Error>::custom(__e.0))?; core::result::Result::Ok({name}::{}(__v)) }} ",
                        pats.join(" | "),
                        fs[0].ty,
                        v.name
                    ));
                }
                FieldsDetail::Tuple(_) => {
                    match_arms.push_str(&format!(
                        "{} => core::result::Result::Err(<__A::Error as {sc}::de::Error>::custom(\"cannot deserialize tuple variant with internal tag\")), ",
                        pats.join(" | ")
                    ));
                }
                FieldsDetail::Named(fs) => {
                    let (vctor, fslice, _) = emit_named_fields_visitor_body(
                        &mut body,
                        &format!("__NrIntDeSt{i}"),
                        &format!("{name}::{}", v.name),
                        name,
                        fs,
                        frule,
                        &FieldDefault::None,
                        ca.deny_unknown_fields,
                        generics,
                        sc,
                        w_counter,
                    );
                    w_counter += fs.len() + 1;
                    match_arms.push_str(&format!(
                        "{} => __NrValDe(__NrVal::Map(__rest)).deserialize_struct({}, {fslice}, {vctor}).map_err(|__e| <__A::Error as {sc}::de::Error>::custom(__e.0)), ",
                        pats.join(" | "),
                        string_literal(&v.name)
                    ));
                }
            }
        }
        if let Some((_, ov, _, _)) = other_var {
            match_arms.push_str(&format!("_ => core::result::Result::Ok({name}::{})", ov.name));
        } else {
            match_arms.push_str(&format!(
                "__other => core::result::Result::Err(<__A::Error as {sc}::de::Error>::unknown_variant(__other, &[{var_names_const}]))"
            ));
        }
        let (vdecl, vty, vctor) = visitor_decl_and_ctor("__NrIntVis", name, generics);
        let mut impl_params = vec!["'__de".to_string()];
        impl_params.extend(generics.raw_params.iter().cloned());
        let mut preds = Vec::new();
        for lt in &generics.lifetime_params {
            if lt != "'static" {
                preds.push(format!("'__de: {lt}"));
            }
        }
        for tp in &generics.type_params {
            preds.push(format!("{tp}: {sc}::Deserialize<'__de>"));
        }
        let wc = if preds.is_empty() {
            String::new()
        } else {
            format!(" where {}", preds.join(", "))
        };
        body.push_str(&format!(
            "{vdecl} \
             impl<{}> {sc}::de::Visitor<'__de> for {vty}{wc} {{ \
                 type Value = {full_target}; \
                 fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"internally tagged enum {name}\") }} \
                 fn visit_map<__A: {sc}::de::MapAccess<'__de>>(self, mut __map: __A) -> core::result::Result<Self::Value, __A::Error> {{ \
                     let mut __tval: core::option::Option<String> = core::option::Option::None; \
                     let mut __rest: Vec<(String, __NrVal)> = Vec::new(); \
                     while let core::option::Option::Some((__k, __v)) = __map.next_entry::<String, __NrVal>()? {{ \
                         if __k.as_str() == {tlit} {{ \
                             if __tval.is_some() {{ return core::result::Result::Err(<__A::Error as {sc}::de::Error>::duplicate_field({tlit})); }} \
                             match __v {{ __NrVal::Str(__s) => __tval = core::option::Option::Some(__s), _ => return core::result::Result::Err(<__A::Error as {sc}::de::Error>::custom(\"expected string tag\")) }} \
                         }} else {{ __rest.push((__k, __v)); }} \
                     }} \
                     let __tag = match __tval {{ core::option::Option::Some(__t) => __t, core::option::Option::None => return core::result::Result::Err(<__A::Error as {sc}::de::Error>::missing_field({tlit})) }}; \
                     match __tag.as_str() {{ {match_arms} }} \
                 }} \
             }} \
             __deserializer.deserialize_map({vctor})",
            impl_params.join(", ")
        ));
    } else {
        let mut venum_vars: Vec<String> = parsed_vars.iter().map(|(i, _, _, _)| format!("__V{i}")).collect();
        let mut vmatch = String::new();
        for (i, _, va, wname) in &parsed_vars {
            if va.other {
                continue;
            }
            let mut pats = vec![string_literal(wname)];
            for al in &va.aliases {
                pats.push(string_literal(al));
            }
            vmatch.push_str(&format!("{} => core::result::Result::Ok(__NrVar::__V{i}), ", pats.join(" | ")));
        }
        if let Some((oi, _, _, _)) = other_var {
            vmatch.push_str(&format!("_ => core::result::Result::Ok(__NrVar::__V{oi})"));
        } else {
            vmatch.push_str(&format!(
                "__other => core::result::Result::Err(<__E as {sc}::de::Error>::unknown_variant(__other, &[{var_names_const}]))"
            ));
        }
        if venum_vars.is_empty() {
            venum_vars.push("__Empty".to_string());
        }
        body.push_str(&format!(
            "enum __NrVar {{ {} }} \
             struct __NrVarVis; \
             impl<'__vde> {sc}::de::Visitor<'__vde> for __NrVarVis {{ \
                 type Value = __NrVar; \
                 fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"variant identifier\") }} \
                 fn visit_str<__E: {sc}::de::Error>(self, __v: &str) -> core::result::Result<__NrVar, __E> {{ match __v {{ {vmatch} }} }} \
             }} \
             impl<'__vde> {sc}::Deserialize<'__vde> for __NrVar {{ \
                 fn deserialize<__VD: {sc}::Deserializer<'__vde>>(__vd: __VD) -> core::result::Result<Self, __VD::Error> {{ __vd.deserialize_identifier(__NrVarVis) }} \
             }} ",
            venum_vars.join(", ")
        ));
        let mut enum_arms = String::new();
        for (i, v, va, _) in &parsed_vars {
            let frule = va.rename_all_de.unwrap_or(ca.rename_all_fields_de);
            match &v.detail {
                FieldsDetail::Unit => {
                    enum_arms.push_str(&format!(
                        "__NrVar::__V{i} => {{ <__A::Variant as {sc}::de::VariantAccess>::unit_variant(__va)?; core::result::Result::Ok({name}::{}) }} ",
                        v.name
                    ));
                }
                FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                    let fa = parse_serde_field(&fs[0].attrs);
                    if let Some(dfn) = fa.de_with.or(va.de_with.clone()) {
                        let wty = emit_de_with_wrapper(&mut body, w_counter, &fs[0].ty, &dfn, generics, sc);
                        w_counter += 1;
                        enum_arms.push_str(&format!(
                            "__NrVar::__V{i} => core::result::Result::Ok({name}::{}(<__A::Variant as {sc}::de::VariantAccess>::newtype_variant::<{wty}>(__va)?.0)), ",
                            v.name
                        ));
                    } else {
                        enum_arms.push_str(&format!(
                            "__NrVar::__V{i} => core::result::Result::Ok({name}::{}(<__A::Variant as {sc}::de::VariantAccess>::newtype_variant::<{}>(__va)?)), ",
                            v.name, fs[0].ty
                        ));
                    }
                }
                FieldsDetail::Tuple(fs) => {
                    let vctor = emit_tuple_variant_visitor(
                        &mut body,
                        &format!("__NrExtTup{i}"),
                        &format!("{name}::{}", v.name),
                        name,
                        fs,
                        generics,
                        sc,
                    );
                    enum_arms.push_str(&format!(
                        "__NrVar::__V{i} => <__A::Variant as {sc}::de::VariantAccess>::tuple_variant(__va, {}usize, {vctor}), ",
                        fs.len()
                    ));
                }
                FieldsDetail::Named(fs) => {
                    let has_flat = fs.iter().any(|f| {
                        let fa = parse_serde_field(&f.attrs);
                        !fa.skip_de && fa.flatten
                    });
                    if has_flat && !body.contains("enum __NrVal") {
                        emit_nr_val_helpers(&mut body, sc);
                    }
                    let (vctor, fslice, _) = emit_named_fields_visitor_body(
                        &mut body,
                        &format!("__NrExtSt{i}"),
                        &format!("{name}::{}", v.name),
                        name,
                        fs,
                        frule,
                        &FieldDefault::None,
                        ca.deny_unknown_fields,
                        generics,
                        sc,
                        w_counter,
                    );
                    w_counter += fs.len() + 1;
                    enum_arms.push_str(&format!(
                        "__NrVar::__V{i} => <__A::Variant as {sc}::de::VariantAccess>::struct_variant(__va, {fslice}, {vctor}), "
                    ));
                }
            }
        }
        let (vdecl, vty, vctor) = visitor_decl_and_ctor("__NrEnumVis", name, generics);
        let mut impl_params = vec!["'__de".to_string()];
        impl_params.extend(generics.raw_params.iter().cloned());
        let mut preds = Vec::new();
        if !generics.where_clause.is_empty() {
            let trimmed = generics
                .where_clause
                .strip_prefix("where")
                .unwrap_or(&generics.where_clause)
                .trim()
                .trim_end_matches(',');
            if !trimmed.is_empty() {
                preds.push(trimmed.to_string());
            }
        }
        for lt in &generics.lifetime_params {
            if lt != "'static" {
                preds.push(format!("'__de: {lt}"));
            }
        }
        for tp in &generics.type_params {
            preds.push(format!("{tp}: {sc}::Deserialize<'__de>"));
        }
        let wc = if preds.is_empty() {
            String::new()
        } else {
            format!(" where {}", preds.join(", "))
        };
        body.push_str(&format!(
            "{vdecl} \
             impl<{}> {sc}::de::Visitor<'__de> for {vty}{wc} {{ \
                 type Value = {full_target}; \
                 fn expecting(&self, __f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __f.write_str(\"enum {name}\") }} \
                 fn visit_enum<__A: {sc}::de::EnumAccess<'__de>>(self, __data: __A) -> core::result::Result<Self::Value, __A::Error> {{ \
                     let (__var, __va) = __data.variant::<__NrVar>()?; \
                     match __var {{ {enum_arms} }} \
                 }} \
             }} \
             __deserializer.deserialize_enum({wire_type_lit}, &[{var_names_const}], {vctor})",
            impl_params.join(", ")
        ));
    }
    let body = qualify_serde_helpers(&body, name);
    out.push_str(&format!(
        "{hdr} {{ fn deserialize<__D: {sc}::Deserializer<'__de>>(__deserializer: __D) -> core::result::Result<Self, __D::Error> {{ use {sc}::de::DeserializeSeed as _; use {sc}::de::EnumAccess as _; use {sc}::de::MapAccess as _; use {sc}::de::SeqAccess as _; use {sc}::de::VariantAccess as _; use {sc}::de::Visitor as _; use {sc}::Deserializer as _; {body} }} }}\n"
    ));
}

enum ErrorAttr {
    None,
    Transparent,
    Format {
        template: String,
        positional: Vec<String>,
        named: Vec<(String, String)>,
    },
}

fn parse_error_attr(attrs: &[String]) -> ErrorAttr {
    for attr in attrs {
        let Some(inner) = attr_paren_inner(attr, "error") else {
            continue;
        };
        let trimmed = inner.trim();
        if trimmed == "transparent" {
            return ErrorAttr::Transparent;
        }
        let items = split_attr_items(trimmed);
        if items.is_empty() {
            continue;
        }
        let first = items[0].trim();
        let template = if let Some(s) = unescape(first) {
            s
        } else if let Some(concat_inner) = attr_paren_inner(first, "concat") {
            let mut joined = String::new();
            for p in split_attr_items(concat_inner) {
                if let Some(s) = unescape(p.trim()) {
                    joined.push_str(&s);
                }
            }
            joined
        } else {
            let mut joined = String::new();
            let mut cur = first;
            while let Some(q) = cur.find('"') {
                let rest = &cur[q..];
                let mut end_q = None;
                let mut esc = false;
                for (idx, ch) in rest[1..].char_indices() {
                    if esc {
                        esc = false;
                    } else if ch == '\\' {
                        esc = true;
                    } else if ch == '"' {
                        end_q = Some(idx + 2);
                        break;
                    }
                }
                if let Some(eq) = end_q {
                    if let Some(s) = unescape(&rest[..eq]) {
                        joined.push_str(&s);
                    }
                    cur = &rest[eq..];
                } else {
                    break;
                }
            }
            joined
        };
        let mut positional = Vec::new();
        let mut named = Vec::new();
        for item in &items[1..] {
            let t = item.trim();
            if let Some((k, v)) = t.split_once('=')
                && !k.contains('(')
                && !k.contains('.')
                && !v.starts_with('=')
                && k.trim().chars().all(|c| c == '_' || c.is_alphanumeric())
            {
                named.push((k.trim().to_string(), v.trim().to_string()));
            } else {
                positional.push(t.to_string());
            }
        }
        return ErrorAttr::Format {
            template,
            positional,
            named,
        };
    }
    ErrorAttr::None
}

fn has_field_attr(attrs: &[String], target: &str) -> bool {
    attrs.iter().any(|a| {
        let head = a.split('(').next().unwrap_or(a).trim();
        let last = head.rsplit("::").next().unwrap_or(head).trim();
        last == target
    })
}

fn rewrite_thiserror_arg(expr: &str, detail: &FieldsDetail) -> String {
    let mut out = String::with_capacity(expr.len() + 8);
    let bytes = expr.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'.'
            && (i == 0 || !bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_' && bytes[i - 1] != b')' && bytes[i - 1] != b']')
        {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
                end += 1;
            }
            if end > start {
                let tok = &expr[start..end];
                if tok.bytes().all(|b| b.is_ascii_digit()) {
                    out.push_str(&format!("__f{tok}"));
                    i = end;
                    continue;
                }
                if let FieldsDetail::Named(fs) = detail
                    && fs.iter().any(|f| f.name.as_deref() == Some(tok))
                {
                    out.push_str(&format!("__f_{}", clean_ident(tok)));
                    i = end;
                    continue;
                }
            }
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

fn emit_thiserror_fmt_body(err: &ErrorAttr, detail: &FieldsDetail) -> String {
    match err {
        ErrorAttr::None => "core::result::Result::Ok(())".to_string(),
        ErrorAttr::Transparent => match detail {
            FieldsDetail::Tuple(fs) if !fs.is_empty() => "core::fmt::Display::fmt(__f0, __fmt)".to_string(),
            FieldsDetail::Named(fs) if !fs.is_empty() => {
                let cf = clean_ident(fs[0].name.as_deref().unwrap_or("_"));
                format!("core::fmt::Display::fmt(__f_{cf}, __fmt)")
            }
            _ => "core::result::Result::Ok(())".to_string(),
        },
        ErrorAttr::Format {
            template,
            positional,
            named,
        } => {
            let Some(pieces) = parse_template(template) else {
                return format!("__fmt.write_str({})", string_literal(template));
            };
            let mut out = String::new();
            let mut next_pos = 0usize;
            for piece in pieces {
                match piece {
                    Piece::Literal(lit) => {
                        out.push_str(&format!("__fmt.write_str({})?; ", string_literal(&lit)));
                    }
                    Piece::Argument(arg_ref, spec) => {
                        let expr = match arg_ref {
                            ArgRef::Next => {
                                let idx = next_pos;
                                next_pos += 1;
                                if let Some(p) = positional.get(idx) {
                                    format!("&({})", rewrite_thiserror_arg(p, detail))
                                } else {
                                    format!("__f{idx}")
                                }
                            }
                            ArgRef::Index(idx) => {
                                if let Some(p) = positional.get(idx) {
                                    format!("&({})", rewrite_thiserror_arg(p, detail))
                                } else {
                                    format!("__f{idx}")
                                }
                            }
                            ArgRef::Name(n) => {
                                if let Some((_, v)) = named.iter().find(|(k, _)| k == &n) {
                                    format!("&({})", rewrite_thiserror_arg(v, detail))
                                } else {
                                    format!("__f_{}", clean_ident(&n))
                                }
                            }
                        };
                        let fmt_fn = match spec.ty.as_str() {
                            "?" | "x?" | "X?" => "core::fmt::Debug::fmt",
                            "x" => "core::fmt::LowerHex::fmt",
                            "X" => "core::fmt::UpperHex::fmt",
                            "o" => "core::fmt::Octal::fmt",
                            "b" => "core::fmt::Binary::fmt",
                            "p" => "core::fmt::Pointer::fmt",
                            "e" => "core::fmt::LowerExp::fmt",
                            "E" => "core::fmt::UpperExp::fmt",
                            _ => "core::fmt::Display::fmt",
                        };
                        out.push_str(&format!("{fmt_fn}({expr}, __fmt)?; "));
                    }
                }
            }
            out.push_str("core::result::Result::Ok(())");
            out
        }
    }
}

fn find_source_field(detail: &FieldsDetail) -> Option<(usize, &FieldDetail)> {
    let fs = match detail {
        FieldsDetail::Unit => return None,
        FieldsDetail::Tuple(fs) | FieldsDetail::Named(fs) => fs,
    };
    if let Some((i, f)) = fs
        .iter()
        .enumerate()
        .find(|(_, f)| has_field_attr(&f.attrs, "source") || has_field_attr(&f.attrs, "from"))
    {
        return Some((i, f));
    }
    if let FieldsDetail::Named(_) = detail {
        return fs.iter().enumerate().find(|(_, f)| f.name.as_deref() == Some("source"));
    }
    None
}

fn emit_source_expr(binding: &str, ty: &str) -> String {
    let t = ty.trim();
    if t.starts_with("Option<") || t.starts_with("core::option::Option<") || t.starts_with("std::option::Option<") {
        format!(
            "match {binding} {{ core::option::Option::Some(__e) => core::option::Option::Some(__e as &(dyn core::error::Error + 'static)), core::option::Option::None => core::option::Option::None }}"
        )
    } else if t.starts_with("Box<") || t.starts_with("alloc::boxed::Box<") || t.starts_with("std::boxed::Box<") {
        format!("core::option::Option::Some(&**{binding} as &(dyn core::error::Error + 'static))")
    } else {
        format!("core::option::Option::Some({binding} as &(dyn core::error::Error + 'static))")
    }
}

fn error_trait_header(generics: &GenericSpec, trait_path: &str, name: &str, extra_bounds: &[&str]) -> String {
    let gen_str = if generics.raw_params.is_empty() {
        String::new()
    } else {
        format!("<{}>", generics.raw_params.join(", "))
    };
    let args_str = if generics.arg_names.is_empty() {
        String::new()
    } else {
        format!("<{}>", generics.arg_names.join(", "))
    };
    let mut preds = Vec::new();
    if !generics.where_clause.is_empty() {
        let trimmed = generics
            .where_clause
            .strip_prefix("where")
            .unwrap_or(&generics.where_clause)
            .trim()
            .trim_end_matches(',');
        if !trimmed.is_empty() {
            preds.push(trimmed.to_string());
        }
    }
    for tp in &generics.type_params {
        for b in extra_bounds {
            preds.push(format!("{tp}: {b}"));
        }
    }
    if preds.is_empty() {
        format!("impl{gen_str} {trait_path} for {name}{args_str}")
    } else {
        format!("impl{gen_str} {trait_path} for {name}{args_str} where {}", preds.join(", "))
    }
}

fn emit_thiserror_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    let err_attr = parse_error_attr(container_attrs);
    if !matches!(err_attr, ErrorAttr::None) {
        let hdr = error_trait_header(generics, "core::fmt::Display", name, &["core::fmt::Display", "core::fmt::Debug"]);
        let bind = match detail {
            FieldsDetail::Unit => String::new(),
            FieldsDetail::Tuple(fs) => {
                let ps: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                format!("let Self({}) = self; ", ps.join(", "))
            }
            FieldsDetail::Named(fs) => {
                let ps: Vec<String> = fs
                    .iter()
                    .map(|f| {
                        let fnm = f.name.as_deref().unwrap_or("_");
                        format!("{fnm}: __f_{}", clean_ident(fnm))
                    })
                    .collect();
                format!("let Self {{ {} }} = self; ", ps.join(", "))
            }
        };
        let body = emit_thiserror_fmt_body(&err_attr, detail);
        out.push_str(&format!(
            "{hdr} {{ fn fmt(&self, __fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ {bind}{body} }} }}\n"
        ));
    }
    let err_hdr = error_trait_header(
        generics,
        "core::error::Error",
        name,
        &["core::fmt::Debug", "core::fmt::Display", "'static"],
    );
    if matches!(err_attr, ErrorAttr::Transparent) {
        let sbody = match detail {
            FieldsDetail::Tuple(fs) if !fs.is_empty() => "core::error::Error::source(&self.0)".to_string(),
            FieldsDetail::Named(fs) if !fs.is_empty() => {
                let fnm = fs[0].name.as_deref().unwrap_or("_");
                format!("core::error::Error::source(&self.{fnm})")
            }
            _ => "core::option::Option::None".to_string(),
        };
        out.push_str(&format!(
            "{err_hdr} {{ fn source(&self) -> core::option::Option<&(dyn core::error::Error + 'static)> {{ {sbody} }} }}\n"
        ));
    } else if let Some((idx, sf)) = find_source_field(detail) {
        let expr = match detail {
            FieldsDetail::Tuple(_) => emit_source_expr(&format!("&self.{idx}"), &sf.ty),
            FieldsDetail::Named(_) => emit_source_expr(&format!("&self.{}", sf.name.as_deref().unwrap_or("_")), &sf.ty),
            FieldsDetail::Unit => "core::option::Option::None".to_string(),
        };
        out.push_str(&format!(
            "{err_hdr} {{ fn source(&self) -> core::option::Option<&(dyn core::error::Error + 'static)> {{ {expr} }} }}\n"
        ));
    } else {
        out.push_str(&format!("{err_hdr} {{ fn source(&self) -> core::option::Option<&(dyn core::error::Error + 'static)> {{ core::option::Option::None }} }}\n"));
    }
    match detail {
        FieldsDetail::Tuple(fs) if fs.len() == 1 && has_field_attr(&fs[0].attrs, "from") => {
            let fhdr = error_trait_header(generics, &format!("core::convert::From<{}>", fs[0].ty), name, &[]);
            out.push_str(&format!(
                "{fhdr} {{ fn from(__source: {}) -> Self {{ Self(__source) }} }}\n",
                fs[0].ty
            ));
        }
        FieldsDetail::Named(fs) => {
            if let Some(ff) = fs.iter().find(|f| has_field_attr(&f.attrs, "from"))
                && fs.len() == 1
            {
                let fnm = ff.name.as_deref().unwrap_or("_");
                let fhdr = error_trait_header(generics, &format!("core::convert::From<{}>", ff.ty), name, &[]);
                out.push_str(&format!(
                    "{fhdr} {{ fn from(__source: {}) -> Self {{ Self {{ {fnm}: __source }} }} }}\n",
                    ff.ty
                ));
            }
        }
        _ => {}
    }
}

fn emit_thiserror_enum(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let container_err = parse_error_attr(container_attrs);
    let var_errs: Vec<ErrorAttr> = variants.iter().map(|v| parse_error_attr(&v.attrs)).collect();
    let has_display = !matches!(container_err, ErrorAttr::None) || var_errs.iter().any(|e| !matches!(e, ErrorAttr::None));
    if has_display {
        let hdr = error_trait_header(generics, "core::fmt::Display", name, &["core::fmt::Display", "core::fmt::Debug"]);
        if variants.is_empty() {
            out.push_str(&format!(
                "{hdr} {{ fn fmt(&self, _fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ match *self {{}} }} }}\n"
            ));
        } else {
            let mut arms = Vec::new();
            for (v, ve) in variants.iter().zip(var_errs.iter()) {
                let effective = if matches!(ve, ErrorAttr::None) { &container_err } else { ve };
                let pat = match &v.detail {
                    FieldsDetail::Unit => format!("Self::{}", v.name),
                    FieldsDetail::Tuple(fs) => {
                        let ps: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                        format!("Self::{}({})", v.name, ps.join(", "))
                    }
                    FieldsDetail::Named(fs) => {
                        let ps: Vec<String> = fs
                            .iter()
                            .map(|f| {
                                let fnm = f.name.as_deref().unwrap_or("_");
                                format!("{fnm}: __f_{}", clean_ident(fnm))
                            })
                            .collect();
                        format!("Self::{} {{ {} }}", v.name, ps.join(", "))
                    }
                };
                let body = emit_thiserror_fmt_body(effective, &v.detail);
                arms.push(format!("{pat} => {{ {body} }}"));
            }
            out.push_str(&format!(
                "{hdr} {{ fn fmt(&self, __fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ match self {{ {} }} }} }}\n",
                arms.join(", ")
            ));
        }
    }
    let err_hdr = error_trait_header(
        generics,
        "core::error::Error",
        name,
        &["core::fmt::Debug", "core::fmt::Display", "'static"],
    );
    let has_any_source = variants
        .iter()
        .zip(var_errs.iter())
        .any(|(v, ve)| matches!(ve, ErrorAttr::Transparent) || find_source_field(&v.detail).is_some());
    if has_any_source {
        let mut sarms = Vec::new();
        for (v, ve) in variants.iter().zip(var_errs.iter()) {
            if matches!(ve, ErrorAttr::Transparent) {
                match &v.detail {
                    FieldsDetail::Tuple(fs) if !fs.is_empty() => {
                        let mut ps = vec!["__f0".to_string()];
                        ps.extend((1..fs.len()).map(|_| "_".to_string()));
                        sarms.push(format!("Self::{}({}) => core::error::Error::source(__f0)", v.name, ps.join(", ")));
                    }
                    FieldsDetail::Named(fs) if !fs.is_empty() => {
                        let fnm = fs[0].name.as_deref().unwrap_or("_");
                        sarms.push(format!("Self::{} {{ {fnm}: __s, .. }} => core::error::Error::source(__s)", v.name));
                    }
                    _ => {}
                }
            } else if let Some((idx, sf)) = find_source_field(&v.detail) {
                match &v.detail {
                    FieldsDetail::Tuple(fs) => {
                        let ps: Vec<String> = (0..fs.len())
                            .map(|i| if i == idx { "__s".to_string() } else { "_".to_string() })
                            .collect();
                        let expr = emit_source_expr("__s", &sf.ty);
                        sarms.push(format!("Self::{}({}) => {expr}", v.name, ps.join(", ")));
                    }
                    FieldsDetail::Named(_) => {
                        let fnm = sf.name.as_deref().unwrap_or("_");
                        let expr = emit_source_expr("__s", &sf.ty);
                        sarms.push(format!("Self::{} {{ {fnm}: __s, .. }} => {expr}", v.name));
                    }
                    FieldsDetail::Unit => {}
                }
            }
        }
        sarms.push("_ => core::option::Option::None".to_string());
        out.push_str(&format!(
            "{err_hdr} {{ fn source(&self) -> core::option::Option<&(dyn core::error::Error + 'static)> {{ match self {{ {} }} }} }}\n",
            sarms.join(", ")
        ));
    } else {
        out.push_str(&format!("{err_hdr} {{ fn source(&self) -> core::option::Option<&(dyn core::error::Error + 'static)> {{ core::option::Option::None }} }}\n"));
    }
    for v in variants {
        match &v.detail {
            FieldsDetail::Tuple(fs) if fs.len() == 1 && has_field_attr(&fs[0].attrs, "from") => {
                let fhdr = error_trait_header(generics, &format!("core::convert::From<{}>", fs[0].ty), name, &[]);
                out.push_str(&format!(
                    "{fhdr} {{ fn from(__source: {}) -> Self {{ Self::{}(__source) }} }}\n",
                    fs[0].ty, v.name
                ));
            }
            FieldsDetail::Named(fs) if fs.len() == 1 && has_field_attr(&fs[0].attrs, "from") => {
                let fnm = fs[0].name.as_deref().unwrap_or("_");
                let fhdr = error_trait_header(generics, &format!("core::convert::From<{}>", fs[0].ty), name, &[]);
                out.push_str(&format!(
                    "{fhdr} {{ fn from(__source: {}) -> Self {{ Self::{} {{ {fnm}: __source }} }} }}\n",
                    fs[0].ty, v.name
                ));
            }
            _ => {}
        }
    }
}
