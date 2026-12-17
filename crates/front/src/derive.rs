use nanorust_syntax::{File, N, T};

struct GenericSpec {
    raw_params: Vec<String>,
    type_params: Vec<String>,
    arg_names: Vec<String>,
    where_clause: String,
}

enum FieldsShape {
    Unit,
    Tuple(usize),
    Named(Vec<String>),
}

struct VariantSpec {
    name: String,
    fields: FieldsShape,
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
        let mut generated = String::with_capacity(256);
        if kind == N::ItemStruct {
            let fields = parse_struct_fields(source, file, &src, cfg, node as u32);
            for tr in &traits {
                if standalone {
                    emit_standalone_struct_derive(&mut generated, tr, &name, &generics, &fields);
                } else {
                    emit_struct_derive(&mut generated, tr, &name, &generics, &fields, has_copy);
                }
            }
        } else if kind == N::ItemEnum {
            let variants = parse_enum_variants(source, file, &src, cfg, node as u32);
            for tr in &traits {
                if standalone {
                    emit_standalone_enum_derive(&mut generated, tr, &name, &generics, &variants);
                } else {
                    emit_enum_derive(&mut generated, tr, &name, &generics, &variants, has_copy);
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
            "Clone" | "Copy" | "Debug" | "PartialEq" | "Eq" | "Hash" | "PartialOrd" | "Ord" | "Default"
        ) && !out.iter().any(|existing| existing == tr)
        {
            out.push(tr.to_string());
        }
    }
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
        type_params,
        arg_names,
        where_clause,
    }
}

fn parse_struct_fields(
    source: &str,
    file: &File,
    src: &crate::syn::Src,
    cfg: Option<&[(String, Option<String>)]>,
    node: u32,
) -> FieldsShape {
    let mut named = Vec::new();
    let mut tuple_count = 0usize;
    for child in children_of(file, node) {
        match file.ast.kind[child as usize] {
            N::NamedField => {
                if crate::collect::cfg_off(src, cfg, child) {
                    continue;
                }
                let lo = file.ast.lo[child as usize] as usize;
                let hi = file.ast.hi[child as usize] as usize;
                if let Some(colon) = (lo..hi).find(|&t| file.tokens.kind[t] == T::Colon)
                    && colon > lo
                    && file.tokens.kind[colon - 1].is_ident_like()
                {
                    named.push(tok_text(source, file, colon - 1).to_string());
                }
            }
            N::TupleField => {
                if crate::collect::cfg_off(src, cfg, child) {
                    continue;
                }
                tuple_count += 1;
            }
            _ => {}
        }
    }
    if !named.is_empty() {
        FieldsShape::Named(named)
    } else if tuple_count > 0 {
        FieldsShape::Tuple(tuple_count)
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
            FieldsShape::Named(Vec::new())
        } else if has_paren {
            FieldsShape::Tuple(0)
        } else {
            FieldsShape::Unit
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
        let mut tuple_count = 0usize;
        let mut attr_hi = file.ast.lo[child as usize] as usize;
        for vc in children_of(file, child) {
            match file.ast.kind[vc as usize] {
                N::Attr => {
                    let txt = node_text(source, file, vc);
                    let inner = txt.trim_start_matches("#[").trim_end_matches(']').trim();
                    if inner == "default" || inner.ends_with("::default") {
                        is_default = true;
                    }
                    let ahi = file.ast.hi[vc as usize] as usize;
                    if ahi > attr_hi {
                        attr_hi = ahi;
                    }
                }
                N::NamedField => {
                    if crate::collect::cfg_off(src, cfg, vc) {
                        continue;
                    }
                    let lo = file.ast.lo[vc as usize] as usize;
                    let hi = file.ast.hi[vc as usize] as usize;
                    if let Some(colon) = (lo..hi).find(|&t| file.tokens.kind[t] == T::Colon)
                        && colon > lo
                        && file.tokens.kind[colon - 1].is_ident_like()
                    {
                        named.push(tok_text(source, file, colon - 1).to_string());
                    }
                }
                N::TupleField => {
                    if crate::collect::cfg_off(src, cfg, vc) {
                        continue;
                    }
                    tuple_count += 1;
                }
                _ => {}
            }
        }
        let hi = file.ast.hi[child as usize] as usize;
        let Some(name_tok) = (attr_hi..hi).find(|&t| file.tokens.kind[t].is_ident_like()) else {
            continue;
        };
        let vname = tok_text(source, file, name_tok).to_string();
        let fields = if !named.is_empty() {
            FieldsShape::Named(named)
        } else if tuple_count > 0 {
            FieldsShape::Tuple(tuple_count)
        } else if name_tok + 1 < hi && file.tokens.kind[name_tok + 1] == T::OpenBrace {
            FieldsShape::Named(Vec::new())
        } else if name_tok + 1 < hi && file.tokens.kind[name_tok + 1] == T::OpenParen {
            FieldsShape::Tuple(0)
        } else {
            FieldsShape::Unit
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
