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
}

pub fn synthesize(source: &str, file: &File) -> Option<String> {
    let ast = &file.ast;
    let toks = &file.tokens;
    let mut insertions: Vec<(usize, String)> = Vec::new();
    for node in 0..ast.kind.len() {
        let kind = ast.kind[node];
        if kind != N::ItemStruct && kind != N::ItemEnum && kind != N::ItemUnion {
            continue;
        }
        let traits = collect_derive_traits(source, file, node as u32);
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
        let has_copy = traits.iter().any(|t| t == "Copy");
        let mut generated = String::new();
        if kind == N::ItemStruct {
            let fields = parse_struct_fields(source, file, node as u32);
            for tr in &traits {
                emit_struct_derive(&mut generated, tr, &name, &generics, &fields, has_copy);
            }
        } else if kind == N::ItemEnum {
            let variants = parse_enum_variants(source, file, node as u32);
            for tr in &traits {
                emit_enum_derive(&mut generated, tr, &name, &generics, &variants, has_copy);
            }
        } else {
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

fn collect_derive_traits(source: &str, file: &File, node: u32) -> Vec<String> {
    let mut out = Vec::new();
    for child in children_of(file, node) {
        if file.ast.kind[child as usize] != N::Attr {
            continue;
        }
        let text = node_text(source, file, child);
        let Some(pos) = text.find("derive") else {
            continue;
        };
        let after = &text[pos + "derive".len()..];
        let Some(open) = after.find('(') else {
            continue;
        };
        let Some(close) = after.rfind(')') else {
            continue;
        };
        if open >= close {
            continue;
        }
        for part in after[open + 1..close].split(',') {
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
                            let clean = txt.split('=').next().unwrap_or(txt).trim();
                            let pname = clean.split(':').next().unwrap_or(clean).trim().to_string();
                            raw_params.push(clean.to_string());
                            type_params.push(pname.clone());
                            arg_names.push(pname);
                        }
                        N::ConstParam => {
                            let clean = txt.split('=').next().unwrap_or(txt).trim();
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

fn parse_struct_fields(source: &str, file: &File, node: u32) -> FieldsShape {
    let mut named = Vec::new();
    let mut tuple_count = 0usize;
    for child in children_of(file, node) {
        match file.ast.kind[child as usize] {
            N::NamedField => {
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
        FieldsShape::Unit
    }
}

fn parse_enum_variants(source: &str, file: &File, node: u32) -> Vec<VariantSpec> {
    let mut out = Vec::new();
    for child in children_of(file, node) {
        if file.ast.kind[child as usize] != N::Variant {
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
        } else {
            FieldsShape::Unit
        };
        out.push(VariantSpec {
            name: vname,
            fields,
            is_default,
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
            let body = if has_copy {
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
                FieldsShape::Unit => "true".to_string(),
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
            let body = match fields {
                FieldsShape::Unit => format!("__f.write_str(\"{name}\")"),
                FieldsShape::Tuple(n) => {
                    let mut s = format!("__f.write_str(\"{name}(\")?; ");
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
                    let mut s = format!("__f.write_str(\"{name} {{{{ \")?; ");
                    for (i, f) in fs.iter().enumerate() {
                        if i > 0 {
                            s.push_str("__f.write_str(\", \")?; ");
                        }
                        s.push_str(&format!("__f.write_str(\"{f}: \")?; core::fmt::Debug::fmt(&self.{f}, __f)?; "));
                    }
                    s.push_str("__f.write_str(\" }}\")");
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
            if has_copy {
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
                    FieldsShape::Named(fs) => {
                        let pats: Vec<String> = fs.iter().map(|f| format!("{f}: __f_{f}")).collect();
                        let exprs: Vec<String> = fs.iter().map(|f| format!("{f}: core::clone::Clone::clone(__f_{f})")).collect();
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
                    FieldsShape::Named(fs) => {
                        let pa: Vec<String> = fs.iter().map(|f| format!("{f}: __a_{f}")).collect();
                        let pb: Vec<String> = fs.iter().map(|f| format!("{f}: __b_{f}")).collect();
                        let eqs: Vec<String> = fs.iter().map(|f| format!("core::cmp::PartialEq::eq(__a_{f}, __b_{f})")).collect();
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
            let mut disc_arms = Vec::new();
            for (idx, v) in variants.iter().enumerate() {
                let pat = match &v.fields {
                    FieldsShape::Unit => format!("Self::{}", v.name),
                    FieldsShape::Tuple(_) => format!("Self::{}(..)", v.name),
                    FieldsShape::Named(_) => format!("Self::{} {{ .. }}", v.name),
                };
                disc_arms.push(format!("{pat} => {idx}usize"));
            }
            let disc = disc_arms.join(", ");
            let mut cmp_arms = Vec::new();
            for v in variants {
                match &v.fields {
                    FieldsShape::Unit => {}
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
                        let pa: Vec<String> = fs.iter().map(|f| format!("{f}: __a_{f}")).collect();
                        let pb: Vec<String> = fs.iter().map(|f| format!("{f}: __b_{f}")).collect();
                        let mut body = String::new();
                        for f in fs {
                            body.push_str(&format!(
                                "match core::cmp::PartialOrd::partial_cmp(__a_{f}, __b_{f}) {{ core::option::Option::Some(core::cmp::Ordering::Equal) => {{}} __ord => return __ord, }} "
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
                "{hdr} {{ fn partial_cmp(&self, other: &Self) -> core::option::Option<core::cmp::Ordering> {{ let __d0: usize = match self {{ {disc} }}; let __d1: usize = match other {{ {disc} }}; match core::cmp::Ord::cmp(&__d0, &__d1) {{ core::cmp::Ordering::Equal => match (self, other) {{ {} }}, __ord => core::option::Option::Some(__ord) }} }} }}\n",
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
            let mut disc_arms = Vec::new();
            for (idx, v) in variants.iter().enumerate() {
                let pat = match &v.fields {
                    FieldsShape::Unit => format!("Self::{}", v.name),
                    FieldsShape::Tuple(_) => format!("Self::{}(..)", v.name),
                    FieldsShape::Named(_) => format!("Self::{} {{ .. }}", v.name),
                };
                disc_arms.push(format!("{pat} => {idx}usize"));
            }
            let disc = disc_arms.join(", ");
            let mut cmp_arms = Vec::new();
            for v in variants {
                match &v.fields {
                    FieldsShape::Unit => {}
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
                        let pa: Vec<String> = fs.iter().map(|f| format!("{f}: __a_{f}")).collect();
                        let pb: Vec<String> = fs.iter().map(|f| format!("{f}: __b_{f}")).collect();
                        let mut body = String::new();
                        for f in fs {
                            body.push_str(&format!(
                                "match core::cmp::Ord::cmp(__a_{f}, __b_{f}) {{ core::cmp::Ordering::Equal => {{}} __ord => return __ord, }} "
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
                "{hdr} {{ fn cmp(&self, other: &Self) -> core::cmp::Ordering {{ let __d0: usize = match self {{ {disc} }}; let __d1: usize = match other {{ {disc} }}; match core::cmp::Ord::cmp(&__d0, &__d1) {{ core::cmp::Ordering::Equal => match (self, other) {{ {} }}, __ord => __ord }} }} }}\n",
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
                    FieldsShape::Tuple(n) => {
                        let pats: Vec<String> = (0..*n).map(|i| format!("__f{i}")).collect();
                        let mut body = format!("core::hash::Hash::hash(&{idx}usize, __state); ");
                        for i in 0..*n {
                            body.push_str(&format!("core::hash::Hash::hash(__f{i}, __state); "));
                        }
                        arms.push(format!("Self::{}({}) => {{ {body} }}", v.name, pats.join(", ")));
                    }
                    FieldsShape::Named(fs) => {
                        let pats: Vec<String> = fs.iter().map(|f| format!("{f}: __f_{f}")).collect();
                        let mut body = format!("core::hash::Hash::hash(&{idx}usize, __state); ");
                        for f in fs {
                            body.push_str(&format!("core::hash::Hash::hash(__f_{f}, __state); "));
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
                match &v.fields {
                    FieldsShape::Unit => {
                        arms.push(format!("Self::{} => __f.write_str(\"{}\")", v.name, v.name));
                    }
                    FieldsShape::Tuple(n) => {
                        let pats: Vec<String> = (0..*n).map(|i| format!("__f{i}")).collect();
                        let mut body = format!("__f.write_str(\"{}(\")?; ", v.name);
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
                        let pats: Vec<String> = fs.iter().map(|f| format!("{f}: __f_{f}")).collect();
                        let mut body = format!("__f.write_str(\"{} {{{{ \")?; ", v.name);
                        for (i, f) in fs.iter().enumerate() {
                            if i > 0 {
                                body.push_str("__f.write_str(\", \")?; ");
                            }
                            body.push_str(&format!("__f.write_str(\"{f}: \")?; core::fmt::Debug::fmt(__f_{f}, __f)?; "));
                        }
                        body.push_str("__f.write_str(\" }}\")");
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
