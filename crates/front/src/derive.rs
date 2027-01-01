use nanorust_syntax::builtin::{ArgRef, Piece, parse_template, string_literal, unescape};
use nanorust_syntax::{File, N, T};

#[derive(Clone)]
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

impl FieldsDetail {
    fn qualify_self(&mut self, name: &str, generics: &GenericSpec) {
        let (Self::Named(fields) | Self::Tuple(fields)) = self else {
            return;
        };
        for field in fields {
            if !field.ty.contains("Self") {
                continue;
            }
            let mut tokens = nanorust_syntax::Tokens::default();
            nanorust_syntax::lex(&field.ty, nanorust_syntax::Edition::E2024, &mut tokens);
            let owner = generic_type_expr(name, generics);
            for (i, &kind) in tokens.kind.iter().enumerate().rev() {
                if kind == T::KwSelfType {
                    field.ty.replace_range(tokens.start[i] as usize..tokens.end[i] as usize, &owner);
                }
            }
        }
    }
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
        let has_copy = traits.iter().any(|t| t.name == "Copy");
        let has_error = traits.iter().any(|t| t.name == "Error");
        let has_zeroize = traits.iter().any(|t| t.name == "Zeroize");
        let has_zeroize_on_drop = traits.iter().any(|t| t.name == "ZeroizeOnDrop");
        let has_rlp_wrapper = traits.iter().any(|t| t.name == "RlpEncodableWrapper");
        let container_attrs = collect_item_attrs(source, file, cfg, node as u32);
        let vis = src
            .first_child_of_kind(node as u32, N::Vis)
            .map_or("", |v| node_text(source, file, v));
        let mut generated = String::with_capacity(256);
        let mut clap_args_emitted = false;
        let mut clap_subcmd_emitted = false;
        let mut zc_try_emitted = false;
        let mut zc_zeros_emitted = false;
        if kind == N::ItemStruct {
            let (fields, mut detail) = parse_struct_fields_detail(source, file, &src, cfg, node as u32);
            detail.qualify_self(&name, &generics);
            for tr in &traits {
                match tr.name.as_str() {
                    "JsonSchema" => {
                        if let Some(provider) = derive_provider(&src, tr, node as u32) {
                            emit_json_schema(
                                &mut generated,
                                &provider,
                                &name,
                                &generics,
                                &container_attrs,
                                SchemaItem::Struct(&detail),
                            );
                        }
                    }
                    "Serialize" => emit_serde_struct_ser(&mut generated, &name, &generics, &detail, &container_attrs, vis),
                    "Deserialize" => emit_serde_struct_de(&mut generated, &name, &generics, &detail, &container_attrs),
                    "SerializeDisplay" => emit_serde_with_serialize_display(&mut generated, &name, &generics),
                    "DeserializeFromStr" => emit_serde_with_deserialize_from_str(&mut generated, &name, &generics),
                    "Error" => emit_thiserror_struct(&mut generated, &name, &generics, &detail, &container_attrs),
                    "From" if !has_error => emit_derive_more_from_struct(&mut generated, &name, &generics, &detail, &container_attrs),
                    "Into" => emit_derive_more_into_struct(&mut generated, &name, &generics, &detail),
                    "TryInto" => emit_derive_more_try_into_struct(&mut generated, &name, &generics, &detail),
                    "Deref" => emit_derive_more_deref_struct(&mut generated, &name, &generics, &detail, &container_attrs),
                    "DerefMut" => emit_derive_more_deref_mut_struct(&mut generated, &name, &generics, &detail, &container_attrs),
                    "AsRef" => emit_derive_more_as_ref_struct(&mut generated, &name, &generics, &detail),
                    "AsMut" => emit_derive_more_as_mut_struct(&mut generated, &name, &generics, &detail),
                    "Index" => emit_derive_more_index_struct(&mut generated, &name, &generics, &detail),
                    "IndexMut" => emit_derive_more_index_mut_struct(&mut generated, &name, &generics, &detail),
                    "Display" => emit_derive_more_display_struct(&mut generated, &name, &generics, &detail, &container_attrs),
                    "Constructor" => emit_derive_more_constructor_struct(&mut generated, &name, &generics, &detail),
                    "FromStr" => emit_derive_more_from_str_struct(&mut generated, &name, &generics, &detail),
                    "IntoIterator" => emit_derive_more_into_iter_struct(&mut generated, &name, &generics, &detail),
                    "LowerHex" | "UpperHex" | "Binary" | "Octal" | "LowerExp" | "UpperExp" | "Pointer" => {
                        emit_derive_more_fmt_struct(&mut generated, &tr.name, &name, &generics, &detail);
                    }
                    "Add" | "Sub" | "BitAnd" | "BitOr" | "BitXor" => {
                        emit_derive_more_binop_struct(&mut generated, &tr.name, &name, &generics, &detail);
                    }
                    "AddAssign" | "SubAssign" | "BitAndAssign" | "BitOrAssign" | "BitXorAssign" => {
                        emit_derive_more_assignop_struct(&mut generated, &tr.name, &name, &generics, &detail);
                    }
                    "Mul" | "Div" | "Rem" | "Shl" | "Shr" => {
                        emit_derive_more_mulop_struct(&mut generated, &tr.name, &name, &generics, &detail, &container_attrs);
                    }
                    "MulAssign" | "DivAssign" | "RemAssign" | "ShlAssign" | "ShrAssign" => {
                        emit_derive_more_mulassign_struct(&mut generated, &tr.name, &name, &generics, &detail, &container_attrs);
                    }
                    "Neg" | "Not" => emit_derive_more_unary_struct(&mut generated, &tr.name, &name, &generics, &detail),
                    "Pod" | "Zeroable" | "NoUninit" | "AnyBitPattern" => {
                        emit_bytemuck_marker(&mut generated, &tr.name, &name, &generics, &container_attrs);
                    }
                    "TransparentWrapper" => {
                        emit_bytemuck_transparent_wrapper(&mut generated, &name, &generics, &detail, &container_attrs);
                    }
                    "Immutable" | "Unaligned" | "IntoBytes" | "AsBytes" | "KnownLayout" | "TryFromBytes" | "FromZeros" | "FromBytes" => {
                        emit_zerocopy_trait(
                            &mut generated,
                            &tr.name,
                            &name,
                            &generics,
                            &container_attrs,
                            &mut zc_try_emitted,
                            &mut zc_zeros_emitted,
                        );
                    }
                    "Zeroize" => {
                        emit_zeroize_struct(&mut generated, &name, &generics, &detail, &container_attrs, has_zeroize_on_drop);
                    }
                    "ZeroizeOnDrop" => {
                        emit_zeroize_on_drop_struct(&mut generated, &name, &generics, &detail, &container_attrs, has_zeroize);
                    }
                    "RlpEncodable" => emit_rlp_encodable_struct(&mut generated, &name, &generics, &detail, &container_attrs),
                    "RlpDecodable" => emit_rlp_decodable_struct(&mut generated, &name, &generics, &detail, &container_attrs),
                    "RlpEncodableWrapper" => emit_rlp_encodable_wrapper(&mut generated, &name, &generics, &detail, &container_attrs),
                    "RlpDecodableWrapper" => emit_rlp_decodable_wrapper(&mut generated, &name, &generics, &detail, &container_attrs),
                    "RlpMaxEncodedLen" => {
                        emit_rlp_max_encoded_len_struct(&mut generated, &name, &generics, &detail, &container_attrs, has_rlp_wrapper);
                    }
                    "Arbitrary" => emit_arbitrary_struct(&mut generated, &name, &generics, &detail),
                    "Compact" => emit_reth_compact_struct(&mut generated, &name, &generics, &detail, &container_attrs),
                    "Message" => emit_prost_message_struct(&mut generated, &name, &generics, &detail),
                    "Args" => {
                        if !clap_args_emitted {
                            clap_args_emitted = true;
                            emit_clap_args_struct(&mut generated, &name, &generics, &detail, &container_attrs);
                        }
                    }
                    "Parser" => {
                        if !clap_args_emitted {
                            clap_args_emitted = true;
                            emit_clap_args_struct(&mut generated, &name, &generics, &detail, &container_attrs);
                        }
                        emit_clap_parser_struct(&mut generated, &name, &generics, &container_attrs);
                    }
                    _ if standalone => emit_standalone_struct_derive(&mut generated, &tr.name, &name, &generics, &fields),
                    _ => emit_struct_derive(&mut generated, &tr.name, &name, &generics, &fields, has_copy),
                }
            }
        } else if kind == N::ItemEnum {
            let mut variants = parse_enum_variants(source, file, &src, cfg, node as u32);
            for variant in &mut variants {
                variant.detail.qualify_self(&name, &generics);
            }
            for tr in &traits {
                match tr.name.as_str() {
                    "JsonSchema" => {
                        if let Some(provider) = derive_provider(&src, tr, node as u32) {
                            emit_json_schema(
                                &mut generated,
                                &provider,
                                &name,
                                &generics,
                                &container_attrs,
                                SchemaItem::Enum(&variants),
                            );
                        }
                    }
                    "Serialize" => emit_serde_enum_ser(&mut generated, &name, &generics, &variants, &container_attrs, vis),
                    "Deserialize" => {
                        emit_serde_enum_de(&mut generated, &name, &generics, &variants, &container_attrs, vis);
                    }
                    "SerializeDisplay" => emit_serde_with_serialize_display(&mut generated, &name, &generics),
                    "DeserializeFromStr" => emit_serde_with_deserialize_from_str(&mut generated, &name, &generics),
                    "Error" => emit_thiserror_enum(&mut generated, &name, &generics, &variants, &container_attrs),
                    "From" if !has_error => emit_derive_more_from_enum(&mut generated, &name, &generics, &variants),
                    "TryInto" => emit_derive_more_try_into_enum(&mut generated, &name, &generics, &variants),
                    "IsVariant" => emit_derive_more_is_variant_enum(&mut generated, &name, &generics, &variants),
                    "Unwrap" => emit_derive_more_unwrap_enum(&mut generated, &name, &generics, &variants),
                    "TryUnwrap" => emit_derive_more_try_unwrap_enum(&mut generated, &name, &generics, &variants),
                    "Neg" | "Not" => emit_derive_more_unary_enum(&mut generated, &tr.name, &name, &generics, &variants),
                    "Display" => {
                        if is_strum_display(&tr.raw, &container_attrs, &variants, source) {
                            emit_strum_display(&mut generated, &name, &generics, &variants, &container_attrs);
                        } else {
                            emit_derive_more_display_enum(&mut generated, &name, &generics, &variants, &container_attrs);
                        }
                    }
                    "EnumString" => emit_strum_enum_string(&mut generated, &name, &generics, &variants, &container_attrs),
                    "AsRefStr" => emit_strum_as_ref_str(&mut generated, &name, &generics, &variants, &container_attrs),
                    "IntoStaticStr" => emit_strum_into_static_str(&mut generated, &name, &generics, &variants, &container_attrs),
                    "EnumIter" => emit_strum_enum_iter(&mut generated, &name, &generics, &variants, &container_attrs),
                    "EnumCount" => emit_strum_enum_count(&mut generated, &name, &generics, &variants, &container_attrs),
                    "VariantNames" => emit_strum_variant_names(&mut generated, &name, &generics, &variants, &container_attrs),
                    "VariantArray" => emit_strum_variant_array(&mut generated, &name, &generics, &variants, &container_attrs),
                    "FromRepr" => emit_strum_from_repr(&mut generated, &name, &generics, &variants, &container_attrs),
                    "EnumProperty" => emit_strum_enum_property(&mut generated, &name, &generics, &variants, &container_attrs),
                    "EnumIs" => emit_strum_enum_is(&mut generated, &name, &generics, &variants),
                    "Pod" | "Zeroable" | "NoUninit" | "AnyBitPattern" => {
                        emit_bytemuck_marker(&mut generated, &tr.name, &name, &generics, &container_attrs);
                    }
                    "Immutable" | "Unaligned" | "IntoBytes" | "AsBytes" | "KnownLayout" | "TryFromBytes" | "FromZeros" | "FromBytes" => {
                        emit_zerocopy_trait(
                            &mut generated,
                            &tr.name,
                            &name,
                            &generics,
                            &container_attrs,
                            &mut zc_try_emitted,
                            &mut zc_zeros_emitted,
                        );
                    }
                    "Zeroize" => {
                        emit_zeroize_enum(&mut generated, &name, &generics, &variants, &container_attrs, has_zeroize_on_drop);
                    }
                    "ZeroizeOnDrop" => {
                        emit_zeroize_on_drop_enum(&mut generated, &name, &generics, &variants, &container_attrs, has_zeroize);
                    }
                    "Arbitrary" => emit_arbitrary_enum(&mut generated, &name, &generics, &variants),
                    "Compact" => emit_reth_compact_enum(&mut generated, &name, &generics, &variants, &container_attrs),
                    "Enumeration" => emit_prost_enumeration(&mut generated, &name, &generics, &variants),
                    "ValueEnum" => emit_clap_value_enum(&mut generated, &name, &generics, &variants, &container_attrs),
                    "Subcommand" => {
                        if !clap_subcmd_emitted {
                            clap_subcmd_emitted = true;
                            emit_clap_subcommand_enum(&mut generated, &name, &generics, &variants, &container_attrs);
                        }
                    }
                    "Parser" => {
                        if !clap_subcmd_emitted {
                            clap_subcmd_emitted = true;
                            emit_clap_subcommand_enum(&mut generated, &name, &generics, &variants, &container_attrs);
                        }
                        emit_clap_parser_enum(&mut generated, &name, &generics, &container_attrs);
                    }
                    _ if standalone => emit_standalone_enum_derive(&mut generated, &tr.name, &name, &generics, &variants),
                    _ => emit_enum_derive(&mut generated, &tr.name, &name, &generics, &variants, has_copy),
                }
            }
        } else if !standalone {
            for tr in &traits {
                match tr.name.as_str() {
                    "Copy" => {
                        let hdr = impl_header(&generics, "core::marker::Copy", &name, "core::marker::Copy");
                        generated.push_str(&format!("{hdr} {{}}\n"));
                    }
                    "Clone" if has_copy => {
                        let hdr = impl_header(&generics, "core::clone::Clone", &name, "core::clone::Clone");
                        generated.push_str(&format!("{hdr} {{ fn clone(&self) -> Self {{ *self }} }}\n"));
                    }
                    "Pod" | "Zeroable" | "NoUninit" | "AnyBitPattern" => {
                        emit_bytemuck_marker(&mut generated, &tr.name, &name, &generics, &container_attrs);
                    }
                    "Immutable" | "Unaligned" | "IntoBytes" | "AsBytes" | "KnownLayout" | "TryFromBytes" | "FromZeros" | "FromBytes" => {
                        emit_zerocopy_trait(
                            &mut generated,
                            &tr.name,
                            &name,
                            &generics,
                            &container_attrs,
                            &mut zc_try_emitted,
                            &mut zc_zeros_emitted,
                        );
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

struct DeriveEntry {
    raw: String,
    name: String,
}

fn push_derive_list(list_str: &str, out: &mut Vec<DeriveEntry>) {
    for part in list_str.split(',') {
        let raw = part.trim();
        let tr = raw.rsplit("::").next().unwrap_or("").trim();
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
                | "JsonSchema"
                | "Serialize"
                | "Deserialize"
                | "Error"
                | "From"
                | "Display"
                | "Deref"
                | "DerefMut"
                | "AsRef"
                | "AsMut"
                | "Into"
                | "TryInto"
                | "Index"
                | "IndexMut"
                | "Parser"
                | "Subcommand"
                | "Args"
                | "ValueEnum"
                | "EnumString"
                | "AsRefStr"
                | "EnumIter"
                | "IntoStaticStr"
                | "EnumCount"
                | "VariantNames"
                | "VariantArray"
                | "FromRepr"
                | "EnumProperty"
                | "EnumIs"
                | "Constructor"
                | "IsVariant"
                | "Unwrap"
                | "TryUnwrap"
                | "FromStr"
                | "IntoIterator"
                | "LowerHex"
                | "UpperHex"
                | "Binary"
                | "Octal"
                | "LowerExp"
                | "UpperExp"
                | "Pointer"
                | "Add"
                | "Sub"
                | "Mul"
                | "Div"
                | "Rem"
                | "BitAnd"
                | "BitOr"
                | "BitXor"
                | "Shl"
                | "Shr"
                | "AddAssign"
                | "SubAssign"
                | "MulAssign"
                | "DivAssign"
                | "RemAssign"
                | "BitAndAssign"
                | "BitOrAssign"
                | "BitXorAssign"
                | "ShlAssign"
                | "ShrAssign"
                | "Neg"
                | "Not"
                | "Pod"
                | "Zeroable"
                | "TransparentWrapper"
                | "NoUninit"
                | "AnyBitPattern"
                | "FromBytes"
                | "IntoBytes"
                | "AsBytes"
                | "KnownLayout"
                | "Immutable"
                | "Unaligned"
                | "TryFromBytes"
                | "FromZeros"
                | "Zeroize"
                | "ZeroizeOnDrop"
                | "RlpEncodable"
                | "RlpDecodable"
                | "RlpEncodableWrapper"
                | "RlpDecodableWrapper"
                | "RlpMaxEncodedLen"
                | "Arbitrary"
                | "Compact"
                | "Message"
                | "Enumeration"
                | "SerializeDisplay"
                | "DeserializeFromStr"
        ) && !out.iter().any(|existing| existing.name == tr)
        {
            out.push(DeriveEntry {
                raw: raw.to_string(),
                name: tr.to_string(),
            });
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

fn extract_derives_from_attr(inner: &str, cfg: Option<&[(String, Option<String>)]>, out: &mut Vec<DeriveEntry>) {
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

fn collect_derive_traits(source: &str, file: &File, cfg: Option<&[(String, Option<String>)]>, node: u32) -> Vec<DeriveEntry> {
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
    let src = crate::syn::Src {
        source,
        tokens: &file.tokens,
        ast: &file.ast,
    };
    let hi = src.hi(field_node) as usize;
    let mut attrs = Vec::new();
    for ch in src.children_of_kind(field_node, N::Attr) {
        let txt = node_text(source, file, ch);
        let inner = txt.trim_start_matches("#[").trim_end_matches(']').trim();
        expand_attr_inners(inner, cfg, &mut attrs);
    }
    let colon = src.after_attrs(field_node) as usize + 1;
    if colon >= hi || file.tokens.kind[colon] != T::Colon || !file.tokens.kind[colon - 1].is_ident_like() {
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

fn emit_struct_default(out: &mut String, name: &str, generics: &GenericSpec, fields: &FieldsShape, trait_path: &str) {
    let hdr = impl_header(generics, trait_path, name, trait_path);
    let default = format!("{trait_path}::default()");
    let body = match fields {
        FieldsShape::Unit => "Self".to_string(),
        FieldsShape::Tuple(n) => format!("Self({})", vec![default; *n].join(", ")),
        FieldsShape::Named(fs) => {
            let items: Vec<String> = fs.iter().map(|f| format!("{f}: {default}")).collect();
            format!("Self {{ {} }}", items.join(", "))
        }
    };
    out.push_str(&format!("{hdr} {{ fn default() -> Self {{ {body} }} }}\n"));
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
        "Default" => emit_struct_default(out, name, generics, fields, "core::default::Default"),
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
        "Default" => emit_struct_default(out, name, generics, fields, "crate::__sa_rt::Default"),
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
        "Default" => {
            let mut defaults = variants.iter().filter(|v| v.is_default);
            let Some(v) = defaults.next() else { return };
            if defaults.next().is_some() || !matches!(v.fields, FieldsShape::Unit) {
                return;
            }
            let hdr = impl_header(generics, "crate::__sa_rt::Default", name, "crate::__sa_rt::Default");
            out.push_str(&format!("{hdr} {{ fn default() -> Self {{ Self::{} }} }}\n", v.name));
        }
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
    remote: Option<String>,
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
            remote: None,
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

fn derive_provider(src: &crate::syn::Src, entry: &DeriveEntry, node: u32) -> Option<String> {
    if let Some((provider, _)) = entry.raw.rsplit_once("::") {
        return Some(provider.trim().to_string());
    }
    fn provider(src: &crate::syn::Src, tree: u32, prefix: &str, name: &str) -> Option<String> {
        let mut path = prefix.to_string();
        if let Some(p) = src.first_child_of_kind(tree, N::Path) {
            for seg in crate::collect::segments(src, p) {
                if !path.is_empty() {
                    path.push_str("::");
                }
                path.push_str(crate::collect::seg_name(src, seg));
            }
        }
        let nested = src.children_of_kind(tree, N::UseTree);
        if nested.is_empty() {
            let (owner, leaf) = path.rsplit_once("::")?;
            return (leaf == name).then(|| owner.to_string());
        }
        nested.into_iter().find_map(|child| provider(src, child, &path, name))
    }
    let mut scope = src.ast.root();
    while let Some(module) = src
        .children_of_kind(scope, N::ItemMod)
        .into_iter()
        .find(|&m| src.lo(m) < src.lo(node) && src.hi(m) >= src.hi(node))
    {
        scope = module;
    }
    src.children_of_kind(scope, N::ItemUse).into_iter().find_map(|item| {
        let tree = src.first_child_of_kind(item, N::UseTree)?;
        provider(src, tree, "", &entry.name)
    })
}

fn json_schema_object(path: &str, fields: &[FieldDetail], attrs: &SerdeContainer) -> String {
    let mut body = format!("let mut __object = {path}::struct_object({});", attrs.deny_unknown_fields);
    match &attrs.default {
        FieldDefault::None => {}
        FieldDefault::Default => body.push_str("let __defaults = Self::default();"),
        FieldDefault::Path(f) => body.push_str(&format!("let __defaults = {f}();")),
    }
    let mut flattened = String::new();
    for field in fields {
        let fa = parse_serde_field(&field.attrs);
        if fa.skip_de && fa.skip_ser {
            continue;
        }
        let ty = &field.ty;
        if fa.flatten {
            flattened.push_str(&format!(".flatten({path}::flattened::<{ty}>(__generator))"));
            continue;
        }
        let member = field.name.as_deref().expect("named field");
        let key = fa.rename_de.unwrap_or_else(|| attrs.rename_all_de.apply_to_field(member));
        let mut schema = format!("__generator.subschema_for::<{ty}>()");
        if fa.skip_de {
            schema = format!("{path}::read_only({schema})");
        } else if fa.skip_ser {
            schema = format!("{path}::write_only({schema})");
        }
        let default = match fa.default {
            _ if fa.skip_ser => None,
            FieldDefault::Default => Some(format!("<{ty} as core::default::Default>::default()")),
            FieldDefault::Path(f) => Some(format!("{f}()")),
            FieldDefault::None if !matches!(attrs.default, FieldDefault::None) => Some(format!("__defaults.{member}")),
            FieldDefault::None => None,
        };
        let has_default = default.is_some();
        if let Some(value) = default {
            let mut val = format!("Some({path}::default_value(&__value))");
            if let Some(skip) = fa.skip_ser_if {
                val = format!("if {skip}(&__value) {{ None }} else {{ {val} }}");
            }
            schema = format!("{path}::with_default({schema}, {{ let __value: {ty} = {value}; {val} }})");
        }
        body.push_str(&format!(
            "{path}::insert_property::<{ty}>(&mut __object, {key:?}, {has_default}, {schema});"
        ));
    }
    format!("{body} {path}::Schema::Object(__object){flattened}")
}

enum SchemaItem<'a> {
    Struct(&'a FieldsDetail),
    Enum(&'a [VariantSpec]),
}

fn emit_json_schema(out: &mut String, provider: &str, name: &str, generics: &GenericSpec, attrs: &[String], item: SchemaItem<'_>) {
    let ca = parse_serde_container(attrs);
    let path = format!("{provider}::__private::json_schema");
    let body = match item {
        SchemaItem::Struct(FieldsDetail::Named(fields)) if !ca.transparent => json_schema_object(&path, fields, &ca),
        SchemaItem::Enum(variants)
            if !ca.untagged && ca.tag.is_none() && variants.iter().all(|v| matches!(v.detail, FieldsDetail::Unit)) =>
        {
            let names = variants
                .iter()
                .filter_map(|v| {
                    let va = parse_serde_variant(&v.attrs);
                    (!va.skip_de).then(|| format!("{:?}", va.rename_de.unwrap_or_else(|| ca.rename_all_de.apply_to_variant(&v.name))))
                })
                .collect::<Vec<_>>();
            format!("{path}::string_enum(&[{}])", names.join(", "))
        }
        _ => return,
    };
    let trait_path = format!("{path}::JsonSchema");
    let header = impl_header(generics, &trait_path, name, &trait_path);
    let base = ca.rename_de.as_deref().unwrap_or(clean_ident(name));
    let mut schema_name = format!("let mut __name = {base:?}.to_owned();");
    if ca.rename_de.is_none() {
        for (i, ty) in generics.type_params.iter().enumerate() {
            let sep = if i == 0 { "_for_" } else { "_and_" };
            schema_name.push_str(&format!(
                "__name.push_str({sep:?}); __name.push_str(&<{ty} as {trait_path}>::schema_name());"
            ));
        }
    }
    schema_name.push_str("__name");
    out.push_str(&format!(
        "{header} {{
        fn schema_name() -> std::string::String {{ {schema_name} }}
        fn schema_id() -> std::borrow::Cow<'static, str> {{ std::borrow::Cow::Borrowed(std::any::type_name::<Self>()) }}
        fn json_schema(__generator: &mut {path}::SchemaGenerator) -> {path}::Schema {{ {body} }}
    }}"
    ));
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
                    "remote" => out.remote = Some(v),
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

fn serde_ser_header(generics: &GenericSpec, ca: &SerdeContainer, name: &str, vis: &str) -> (String, &'static str) {
    let sc = &ca.crate_path;
    let custom_bound = ca.bound_ser.as_deref();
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
    let bounds = if preds.is_empty() {
        String::new()
    } else {
        format!(" where {}", preds.join(", "))
    };
    if ca.remote.as_deref() == Some("Self") {
        (
            format!("impl{gen_str} {name}{args_str}{bounds} {{ {vis} fn serialize<__S: {sc}::Serializer>(__remote: &Self"),
            "__remote",
        )
    } else {
        (
            format!("impl{gen_str} {sc}::Serialize for {name}{args_str}{bounds} {{ fn serialize<__S: {sc}::Serializer>(&self"),
            "self",
        )
    }
}

fn serde_de_header(generics: &GenericSpec, sc: &str, name: &str, custom_bound: Option<&str>) -> String {
    let mut params = vec!["'__de".to_string()];
    params.extend(generics.raw_params.iter().cloned());
    let gen_str = format!("<{}>", params.join(", "));
    let (_, args_str, mut preds) = generic_parts(generics);
    serde_de_bounds(&mut preds, generics, sc, custom_bound);
    if preds.is_empty() {
        format!("impl{gen_str} {sc}::Deserialize<'__de> for {name}{args_str}")
    } else {
        format!(
            "impl{gen_str} {sc}::Deserialize<'__de> for {name}{args_str} where {}",
            preds.join(", ")
        )
    }
}

fn serde_de_bounds(preds: &mut Vec<String>, generics: &GenericSpec, sc: &str, custom_bound: Option<&str>) {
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

fn emit_serde_struct_ser(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    detail: &FieldsDetail,
    container_attrs: &[String],
    vis: &str,
) {
    let ca = parse_serde_container(container_attrs);
    let sc = &ca.crate_path;
    let (hdr, object) = serde_ser_header(generics, &ca, name, vis);
    let wire_type_name = ca.rename_ser.as_deref().unwrap_or(clean_ident(name));
    let wire_type_lit = string_literal(wire_type_name);
    let mut body = String::new();
    if let Some(into_ty) = &ca.into_ty {
        body.push_str(&format!(
            "let __v: {into_ty} = core::convert::Into::into(core::clone::Clone::clone({object})); {sc}::Serialize::serialize(&__v, __serializer)"
        ));
    } else if ca.transparent {
        match detail {
            FieldsDetail::Tuple(fs) => {
                if let Some((idx, f)) = fs.iter().enumerate().find(|(_, f)| !parse_serde_field(&f.attrs).skip_ser) {
                    let fa = parse_serde_field(&f.attrs);
                    if let Some(sfn) = fa.ser_with {
                        body.push_str(&format!("{sfn}(&{object}.{idx}, __serializer)"));
                    } else {
                        body.push_str(&format!("{sc}::Serialize::serialize(&{object}.{idx}, __serializer)"));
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
                        body.push_str(&format!("{sfn}(&{object}.{fname}, __serializer)"));
                    } else {
                        body.push_str(&format!("{sc}::Serialize::serialize(&{object}.{fname}, __serializer)"));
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
                            format!("&{wn}(&{object}.{idx}, core::marker::PhantomData)")
                        } else {
                            format!("&{w}(&{object}.{idx})")
                        };
                        body.push_str(&format!("__serializer.serialize_newtype_struct({wire_type_lit}, {expr})"));
                    } else {
                        body.push_str(&format!("__serializer.serialize_newtype_struct({wire_type_lit}, &{object}.{idx})"));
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
                                format!("&{wn}(&{object}.{idx}, core::marker::PhantomData)")
                            } else {
                                format!("&{w}(&{object}.{idx})")
                            }
                        } else {
                            format!("&{object}.{idx}")
                        };
                        if let Some(pred) = &fa.skip_ser_if {
                            body.push_str(&format!(
                                "if !({pred})(&{object}.{idx}) {{ <__S::SerializeTupleStruct as {sc}::ser::SerializeTupleStruct>::serialize_field(&mut __state, {val_expr})?; }} "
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
                                    "if !({pred})(&{object}.{fname}) {{ {sc}::Serialize::serialize(&{object}.{fname}, __NrFlatSer::<_, __S::Error>(&mut __map, core::marker::PhantomData))?; }} "
                                ));
                            } else {
                                body.push_str(&format!(
                                    "{sc}::Serialize::serialize(&{object}.{fname}, __NrFlatSer::<_, __S::Error>(&mut __map, core::marker::PhantomData))?; "
                                ));
                            }
                        } else {
                            let wname = fa.rename_ser.clone().unwrap_or_else(|| ca.rename_all_ser.apply_to_field(fname));
                            let wlit = string_literal(&wname);
                            let val_expr = if let Some(sfn) = &fa.ser_with {
                                let w = emit_ser_with_wrapper(&mut body, *idx, &f.ty, sfn, generics, sc);
                                if let Some(wn) = w.strip_suffix("_PHANTOM") {
                                    format!("&{wn}(&{object}.{fname}, core::marker::PhantomData)")
                                } else {
                                    format!("&{w}(&{object}.{fname})")
                                }
                            } else {
                                format!("&{object}.{fname}")
                            };
                            if let Some(pred) = &fa.skip_ser_if {
                                body.push_str(&format!(
                                    "if !({pred})(&{object}.{fname}) {{ <__S::SerializeMap as {sc}::ser::SerializeMap>::serialize_entry(&mut __map, {wlit}, {val_expr})?; }} "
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
                                body.push_str(&format!("if !({pred})(&{object}.{fname}) {{ __len += 1; }} "));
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
                                format!("&{wn}(&{object}.{fname}, core::marker::PhantomData)")
                            } else {
                                format!("&{w}(&{object}.{fname})")
                            }
                        } else {
                            format!("&{object}.{fname}")
                        };
                        if let Some(pred) = &fa.skip_ser_if {
                            body.push_str(&format!(
                                "if !({pred})(&{object}.{fname}) {{ <__S::SerializeStruct as {sc}::ser::SerializeStruct>::serialize_field(&mut __state, {wlit}, {val_expr})?; }} "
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
        "{hdr}, __serializer: __S) -> core::result::Result<__S::Ok, __S::Error> {{ use {sc}::ser::SerializeMap as _; use {sc}::ser::SerializeStruct as _; use {sc}::ser::SerializeTupleStruct as _; {body} }} }}\n"
    ));
}

fn emit_serde_enum_ser(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    variants: &[VariantSpec],
    container_attrs: &[String],
    vis: &str,
) {
    let ca = parse_serde_container(container_attrs);
    let sc = &ca.crate_path;
    let (hdr, object) = serde_ser_header(generics, &ca, name, vis);
    let wire_type_name = ca.rename_ser.as_deref().unwrap_or(clean_ident(name));
    let wire_type_lit = string_literal(wire_type_name);
    if let Some(into_ty) = &ca.into_ty {
        out.push_str(&format!(
            "{hdr}, __serializer: __S) -> core::result::Result<__S::Ok, __S::Error> {{ let __v: {into_ty} = core::convert::Into::into(core::clone::Clone::clone({object})); {sc}::Serialize::serialize(&__v, __serializer) }} }}\n"
        ));
        return;
    }
    if variants.is_empty() {
        out.push_str(&format!(
            "{hdr}, _serializer: __S) -> core::result::Result<__S::Ok, __S::Error> {{ match *{object} {{}} }} }}\n"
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
    let body = qualify_serde_helpers(&format!("{preamble} match {object} {{ {} }}", arms.join(", ")), name);
    out.push_str(&format!(
        "{hdr}, __serializer: __S) -> core::result::Result<__S::Ok, __S::Error> {{ use {sc}::ser::SerializeMap as _; use {sc}::ser::SerializeStruct as _; use {sc}::ser::SerializeStructVariant as _; use {sc}::ser::SerializeTuple as _; use {sc}::ser::SerializeTupleVariant as _; {body} }} }}\n"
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
                    } else if fa.de_with.is_none()
                        && f.ty.split_once('<').is_some_and(|(name, _)| {
                            matches!(
                                name.trim().trim_start_matches("::"),
                                "Option" | "core::option::Option" | "std::option::Option"
                            )
                        })
                    {
                        "core::option::Option::None".to_string()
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

fn serde_enum_de_header(ca: &SerdeContainer, owner: &str, target: &str, generics: &GenericSpec, vis: &str) -> String {
    let sc = &ca.crate_path;
    if ca.remote.is_none() {
        let hdr = serde_de_header(generics, sc, owner, ca.bound_de.as_deref());
        return format!(
            "{hdr} {{ fn deserialize<__D: {sc}::Deserializer<'__de>>(__deserializer: __D) -> core::result::Result<Self, __D::Error>"
        );
    }
    let (params, args, _) = generic_parts(generics);
    let where_clause = &generics.where_clause;
    let mut bounds = Vec::new();
    serde_de_bounds(&mut bounds, generics, sc, ca.bound_de.as_deref());
    let method_bounds = if bounds.is_empty() {
        String::new()
    } else {
        format!(" where {}", bounds.join(", "))
    };
    format!(
        "impl{params} {owner}{args} {where_clause} {{ {vis} fn deserialize<'__de, __D: {sc}::Deserializer<'__de>>(__deserializer: __D) -> core::result::Result<{target}, __D::Error>{method_bounds}"
    )
}

fn emit_serde_enum_de(
    out: &mut String,
    owner: &str,
    generics: &GenericSpec,
    variants: &[VariantSpec],
    container_attrs: &[String],
    vis: &str,
) {
    let ca = parse_serde_container(container_attrs);
    let sc = &ca.crate_path;
    let name = ca.remote.as_deref().filter(|&path| path != "Self").unwrap_or(owner);
    let wire_type_name = ca.rename_de.as_deref().unwrap_or(clean_ident(owner));
    let wire_type_lit = string_literal(wire_type_name);
    let full_target = generic_type_expr(name, generics);
    let hdr = serde_enum_de_header(&ca, owner, &full_target, generics, vis);
    if let Some(from_ty) = &ca.from_ty {
        out.push_str(&format!(
            "{hdr} {{ let __v = <{from_ty} as {sc}::Deserialize<'__de>>::deserialize(__deserializer)?; core::result::Result::Ok(core::convert::From::from(__v)) }} }}\n"
        ));
        return;
    }
    if let Some(tf_ty) = &ca.try_from_ty {
        out.push_str(&format!(
            "{hdr} {{ let __v = <{tf_ty} as {sc}::Deserialize<'__de>>::deserialize(__deserializer)?; core::convert::TryFrom::try_from(__v).map_err(<__D::Error as {sc}::de::Error>::custom) }} }}\n"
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
            "{hdr} {{ core::result::Result::Err(<__D::Error as {sc}::de::Error>::custom(\"cannot deserialize empty enum\")) }} }}\n"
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
                        "if let __NrVal::Unit | __NrVal::None = __raw {{ return core::result::Result::Ok({name}::{}); }} ",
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
                        "if let core::result::Result::Ok(__v) = {try_expr} {{ return core::result::Result::Ok({name}::{}(__v)); }} ",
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
    let body = qualify_serde_helpers(&body, owner);
    out.push_str(&format!(
        "{hdr} {{ use {sc}::de::DeserializeSeed as _; use {sc}::de::EnumAccess as _; use {sc}::de::MapAccess as _; use {sc}::de::SeqAccess as _; use {sc}::de::VariantAccess as _; use {sc}::de::Visitor as _; use {sc}::Deserializer as _; {body} }} }}\n"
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

fn has_attr_flag(attrs: &[String], target: &str, flag: &str) -> bool {
    for attr in attrs {
        let a = attr.trim();
        let last = a.rsplit("::").next().unwrap_or(a).trim();
        if last == target && flag.is_empty() {
            return true;
        }
        if let Some(inner) = attr_paren_inner(a, target) {
            if flag.is_empty() {
                return true;
            }
            for item in split_attr_items(inner) {
                if item == flag {
                    return true;
                }
            }
        }
    }
    false
}

fn find_attr_kv(attrs: &[String], target: &str, key: &str) -> Option<String> {
    for attr in attrs {
        if let Some(inner) = attr_paren_inner(attr, target) {
            for item in split_attr_items(inner) {
                if let Some((k, v)) = parse_kv_str(item)
                    && k == key
                {
                    return Some(v);
                }
            }
        }
    }
    None
}

fn generic_parts(generics: &GenericSpec) -> (String, String, Vec<String>) {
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
    (gen_str, args_str, preds)
}

fn build_impl_header(generics: &GenericSpec, extra_params: &[&str], trait_path: &str, target_ty: &str, extra_preds: &[String]) -> String {
    let mut all_params: Vec<String> = generics.raw_params.clone();
    for p in extra_params {
        all_params.push((*p).to_string());
    }
    let gen_str = if all_params.is_empty() {
        String::new()
    } else {
        format!("<{}>", all_params.join(", "))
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
    for p in extra_preds {
        preds.push(p.clone());
    }
    if preds.is_empty() {
        format!("impl{gen_str} {trait_path} for {target_ty}")
    } else {
        format!("impl{gen_str} {trait_path} for {target_ty} where {}", preds.join(", "))
    }
}

fn self_ty_str(name: &str, generics: &GenericSpec) -> String {
    if generics.arg_names.is_empty() {
        name.to_string()
    } else {
        format!("{name}<{}>", generics.arg_names.join(", "))
    }
}

fn detail_fields(detail: &FieldsDetail) -> &[FieldDetail] {
    match detail {
        FieldsDetail::Unit => &[],
        FieldsDetail::Tuple(fs) | FieldsDetail::Named(fs) => fs,
    }
}

fn field_access_expr(detail: &FieldsDetail, idx: usize) -> String {
    match detail {
        FieldsDetail::Tuple(_) => format!("{idx}"),
        FieldsDetail::Named(fs) => fs[idx].name.clone().unwrap_or_else(|| format!("{idx}")),
        FieldsDetail::Unit => String::new(),
    }
}

fn select_single_field<'a>(detail: &'a FieldsDetail, attr_names: &[&str]) -> Option<(usize, &'a FieldDetail)> {
    let fs = detail_fields(detail);
    if fs.is_empty() {
        return None;
    }
    for an in attr_names {
        if let Some((i, f)) = fs.iter().enumerate().find(|(_, f)| has_attr_flag(&f.attrs, an, "")) {
            return Some((i, f));
        }
    }
    if fs.len() == 1 {
        return Some((0, &fs[0]));
    }
    None
}

type DisplaySpec = (String, Vec<String>, Vec<(String, String)>);

fn parse_display_attr(attrs: &[String]) -> (Option<DisplaySpec>, RenameRule) {
    let mut fmt_spec = None;
    let mut rename_all = RenameRule::None;
    for attr in attrs {
        let Some(inner) = attr_paren_inner(attr, "display") else {
            continue;
        };
        let items = split_attr_items(inner);
        if items.is_empty() {
            continue;
        }
        let mut tpl: Option<String> = None;
        let mut start_idx = 0usize;
        if let Some(s) = unescape(items[0]) {
            tpl = Some(s);
            start_idx = 1;
        } else if let Some((k, v)) = parse_kv_str(items[0]) {
            if k == "fmt" {
                tpl = Some(v);
                start_idx = 1;
            } else if k == "rename_all" {
                rename_all = RenameRule::from_str(&v);
                start_idx = 1;
            }
        }
        let mut positional = Vec::new();
        let mut named = Vec::new();
        for item in &items[start_idx..] {
            if let Some((k, v)) = parse_kv_str(item)
                && k == "rename_all"
            {
                rename_all = RenameRule::from_str(&v);
                continue;
            }
            if let Some((k, v)) = item.split_once('=') {
                let key = k.trim();
                if !key.is_empty() && key.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !item.contains("==") {
                    named.push((key.to_string(), v.trim().to_string()));
                    continue;
                }
            }
            positional.push((*item).to_string());
        }
        if let Some(t) = tpl {
            fmt_spec = Some((t, positional, named));
        }
    }
    (fmt_spec, rename_all)
}

fn emit_display_template(template: &str, positional: &[String], named: &[(String, String)], detail: &FieldsDetail) -> String {
    let Some(pieces) = parse_template(template) else {
        return format!("core::fmt::Formatter::write_str(__fmt, {})", string_literal(template));
    };
    let mut out = String::new();
    let mut next_pos = 0usize;
    for piece in pieces {
        match piece {
            Piece::Literal(lit) => {
                if !lit.is_empty() {
                    out.push_str(&format!("core::fmt::Formatter::write_str(__fmt, {})?; ", string_literal(&lit)));
                }
            }
            Piece::Argument(arg, spec) => {
                let expr = match arg {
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
                        } else if let Some(rest) = n.strip_prefix('_')
                            && rest.chars().all(|c| c.is_ascii_digit())
                            && !rest.is_empty()
                        {
                            format!("__f{rest}")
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

fn emit_derive_more_from_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    if has_attr_flag(container_attrs, "from", "skip") || has_attr_flag(container_attrs, "from", "ignore") {
        return;
    }
    let forward = has_attr_flag(container_attrs, "from", "forward");
    let target = self_ty_str(name, generics);
    match detail {
        FieldsDetail::Unit => {}
        FieldsDetail::Tuple(fs) if fs.len() == 1 => {
            if has_attr_flag(&fs[0].attrs, "from", "skip") || has_attr_flag(&fs[0].attrs, "from", "ignore") {
                return;
            }
            let f_fwd = forward || has_attr_flag(&fs[0].attrs, "from", "forward");
            if f_fwd {
                let hdr = build_impl_header(
                    generics,
                    &["__FromT"],
                    "core::convert::From<__FromT>",
                    &target,
                    &[format!("__FromT: core::convert::Into<{}>", fs[0].ty)],
                );
                out.push_str(&format!(
                    "{hdr} {{ fn from(__v: __FromT) -> Self {{ Self(core::convert::Into::into(__v)) }} }}\n"
                ));
            } else {
                let hdr = build_impl_header(generics, &[], &format!("core::convert::From<{}>", fs[0].ty), &target, &[]);
                out.push_str(&format!("{hdr} {{ fn from(__v: {}) -> Self {{ Self(__v) }} }}\n", fs[0].ty));
            }
        }
        FieldsDetail::Named(fs) if fs.len() == 1 => {
            if has_attr_flag(&fs[0].attrs, "from", "skip") || has_attr_flag(&fs[0].attrs, "from", "ignore") {
                return;
            }
            let fnm = fs[0].name.as_deref().unwrap_or("_");
            let f_fwd = forward || has_attr_flag(&fs[0].attrs, "from", "forward");
            if f_fwd {
                let hdr = build_impl_header(
                    generics,
                    &["__FromT"],
                    "core::convert::From<__FromT>",
                    &target,
                    &[format!("__FromT: core::convert::Into<{}>", fs[0].ty)],
                );
                out.push_str(&format!(
                    "{hdr} {{ fn from(__v: __FromT) -> Self {{ Self {{ {fnm}: core::convert::Into::into(__v) }} }} }}\n"
                ));
            } else {
                let hdr = build_impl_header(generics, &[], &format!("core::convert::From<{}>", fs[0].ty), &target, &[]);
                out.push_str(&format!(
                    "{hdr} {{ fn from(__v: {}) -> Self {{ Self {{ {fnm}: __v }} }} }}\n",
                    fs[0].ty
                ));
            }
        }
        FieldsDetail::Tuple(fs) if fs.len() > 1 => {
            let tys: Vec<&str> = fs.iter().map(|f| f.ty.as_str()).collect();
            let tuple_ty = format!("({})", tys.join(", "));
            let args: Vec<String> = (0..fs.len()).map(|i| format!("__v.{i}")).collect();
            let hdr = build_impl_header(generics, &[], &format!("core::convert::From<{tuple_ty}>"), &target, &[]);
            out.push_str(&format!(
                "{hdr} {{ fn from(__v: {tuple_ty}) -> Self {{ Self({}) }} }}\n",
                args.join(", ")
            ));
        }
        FieldsDetail::Named(fs) if fs.len() > 1 => {
            let tys: Vec<&str> = fs.iter().map(|f| f.ty.as_str()).collect();
            let tuple_ty = format!("({})", tys.join(", "));
            let inits: Vec<String> = fs
                .iter()
                .enumerate()
                .map(|(i, f)| format!("{}: __v.{i}", f.name.as_deref().unwrap_or("_")))
                .collect();
            let hdr = build_impl_header(generics, &[], &format!("core::convert::From<{tuple_ty}>"), &target, &[]);
            out.push_str(&format!(
                "{hdr} {{ fn from(__v: {tuple_ty}) -> Self {{ Self {{ {} }} }} }}\n",
                inits.join(", ")
            ));
        }
        _ => {}
    }
}

fn emit_derive_more_from_enum(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec]) {
    let target = self_ty_str(name, generics);
    let mut ty_counts: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut candidates: Vec<(usize, String, bool)> = Vec::new();
    for (idx, v) in variants.iter().enumerate() {
        if has_attr_flag(&v.attrs, "from", "ignore") || has_attr_flag(&v.attrs, "from", "skip") {
            continue;
        }
        let explicit = has_attr_flag(&v.attrs, "from", "");
        let from_ty = match &v.detail {
            FieldsDetail::Tuple(fs) if fs.len() == 1 => Some(fs[0].ty.clone()),
            FieldsDetail::Named(fs) if fs.len() == 1 => Some(fs[0].ty.clone()),
            FieldsDetail::Tuple(fs) if fs.len() > 1 && explicit => {
                let tys: Vec<&str> = fs.iter().map(|f| f.ty.as_str()).collect();
                Some(format!("({})", tys.join(", ")))
            }
            FieldsDetail::Named(fs) if fs.len() > 1 && explicit => {
                let tys: Vec<&str> = fs.iter().map(|f| f.ty.as_str()).collect();
                Some(format!("({})", tys.join(", ")))
            }
            _ => None,
        };
        if let Some(ft) = from_ty {
            *ty_counts.entry(ft.clone()).or_insert(0) += 1;
            candidates.push((idx, ft, explicit));
        }
    }
    let mut emitted_tys: Vec<String> = Vec::new();
    for (idx, ft, explicit) in candidates {
        if ty_counts.get(&ft).copied().unwrap_or(0) > 1 && !explicit {
            continue;
        }
        if emitted_tys.contains(&ft) {
            continue;
        }
        emitted_tys.push(ft.clone());
        let v = &variants[idx];
        let hdr = build_impl_header(generics, &[], &format!("core::convert::From<{ft}>"), &target, &[]);
        match &v.detail {
            FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                out.push_str(&format!("{hdr} {{ fn from(__v: {ft}) -> Self {{ Self::{}(__v) }} }}\n", v.name));
            }
            FieldsDetail::Named(fs) if fs.len() == 1 => {
                let fnm = fs[0].name.as_deref().unwrap_or("_");
                out.push_str(&format!(
                    "{hdr} {{ fn from(__v: {ft}) -> Self {{ Self::{} {{ {fnm}: __v }} }} }}\n",
                    v.name
                ));
            }
            FieldsDetail::Tuple(fs) => {
                let args: Vec<String> = (0..fs.len()).map(|i| format!("__v.{i}")).collect();
                out.push_str(&format!(
                    "{hdr} {{ fn from(__v: {ft}) -> Self {{ Self::{}({}) }} }}\n",
                    v.name,
                    args.join(", ")
                ));
            }
            FieldsDetail::Named(fs) => {
                let inits: Vec<String> = fs
                    .iter()
                    .enumerate()
                    .map(|(i, f)| format!("{}: __v.{i}", f.name.as_deref().unwrap_or("_")))
                    .collect();
                out.push_str(&format!(
                    "{hdr} {{ fn from(__v: {ft}) -> Self {{ Self::{} {{ {} }} }} }}\n",
                    v.name,
                    inits.join(", ")
                ));
            }
            FieldsDetail::Unit => {}
        }
    }
}

fn emit_derive_more_into_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let target = self_ty_str(name, generics);
    match detail {
        FieldsDetail::Unit => {}
        FieldsDetail::Tuple(fs) if fs.len() == 1 => {
            let hdr = build_impl_header(generics, &[], &format!("core::convert::Into<{}>", fs[0].ty), &target, &[]);
            out.push_str(&format!("{hdr} {{ fn into(self) -> {} {{ self.0 }} }}\n", fs[0].ty));
        }
        FieldsDetail::Named(fs) if fs.len() == 1 => {
            let fnm = fs[0].name.as_deref().unwrap_or("_");
            let hdr = build_impl_header(generics, &[], &format!("core::convert::Into<{}>", fs[0].ty), &target, &[]);
            out.push_str(&format!("{hdr} {{ fn into(self) -> {} {{ self.{fnm} }} }}\n", fs[0].ty));
        }
        FieldsDetail::Tuple(fs) if fs.len() > 1 => {
            let tys: Vec<&str> = fs.iter().map(|f| f.ty.as_str()).collect();
            let tuple_ty = format!("({})", tys.join(", "));
            let exprs: Vec<String> = (0..fs.len()).map(|i| format!("self.{i}")).collect();
            let hdr = build_impl_header(generics, &[], &format!("core::convert::Into<{tuple_ty}>"), &target, &[]);
            out.push_str(&format!("{hdr} {{ fn into(self) -> {tuple_ty} {{ ({}) }} }}\n", exprs.join(", ")));
        }
        FieldsDetail::Named(fs) if fs.len() > 1 => {
            let tys: Vec<&str> = fs.iter().map(|f| f.ty.as_str()).collect();
            let tuple_ty = format!("({})", tys.join(", "));
            let exprs: Vec<String> = fs.iter().map(|f| format!("self.{}", f.name.as_deref().unwrap_or("_"))).collect();
            let hdr = build_impl_header(generics, &[], &format!("core::convert::Into<{tuple_ty}>"), &target, &[]);
            out.push_str(&format!("{hdr} {{ fn into(self) -> {tuple_ty} {{ ({}) }} }}\n", exprs.join(", ")));
        }
        _ => {}
    }
}

fn emit_derive_more_try_into_enum(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec]) {
    let target = self_ty_str(name, generics);
    let mut ty_counts: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut items: Vec<(usize, String)> = Vec::new();
    for (idx, v) in variants.iter().enumerate() {
        if has_attr_flag(&v.attrs, "try_into", "ignore") || has_attr_flag(&v.attrs, "try_into", "skip") {
            continue;
        }
        let target_ty = match &v.detail {
            FieldsDetail::Tuple(fs) if fs.len() == 1 => Some(fs[0].ty.clone()),
            FieldsDetail::Named(fs) if fs.len() == 1 => Some(fs[0].ty.clone()),
            _ => None,
        };
        if let Some(tt) = target_ty {
            *ty_counts.entry(tt.clone()).or_insert(0) += 1;
            items.push((idx, tt));
        }
    }
    for (idx, tt) in items {
        if ty_counts.get(&tt).copied().unwrap_or(0) > 1 {
            continue;
        }
        let v = &variants[idx];
        let hdr = build_impl_header(generics, &[], &format!("core::convert::TryInto<{tt}>"), &target, &[]);
        let pat_arm = match &v.detail {
            FieldsDetail::Tuple(_) => format!("Self::{}(__v) => core::result::Result::Ok(__v)", v.name),
            FieldsDetail::Named(fs) => {
                let fnm = fs[0].name.as_deref().unwrap_or("_");
                format!("Self::{} {{ {fnm}: __v }} => core::result::Result::Ok(__v)", v.name)
            }
            FieldsDetail::Unit => continue,
        };
        let fallback = if variants.len() > 1 {
            ", _ => core::result::Result::Err(\"variant mismatch\")"
        } else {
            ""
        };
        out.push_str(&format!(
            "{hdr} {{ type Error = &'static str; fn try_into(self) -> core::result::Result<{tt}, Self::Error> {{ match self {{ {pat_arm}{fallback} }} }} }}\n"
        ));
    }
}

fn emit_derive_more_deref_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    let Some((idx, field)) = select_single_field(detail, &["deref"]) else {
        return;
    };
    let target = self_ty_str(name, generics);
    let acc = field_access_expr(detail, idx);
    let forward = has_attr_flag(container_attrs, "deref", "forward") || has_attr_flag(&field.attrs, "deref", "forward");
    if forward {
        let hdr = build_impl_header(
            generics,
            &[],
            "core::ops::Deref",
            &target,
            &[format!("{}: core::ops::Deref", field.ty)],
        );
        out.push_str(&format!(
            "{hdr} {{ type Target = <{} as core::ops::Deref>::Target; fn deref(&self) -> &Self::Target {{ core::ops::Deref::deref(&self.{acc}) }} }}\n",
            field.ty
        ));
    } else {
        let hdr = build_impl_header(generics, &[], "core::ops::Deref", &target, &[]);
        out.push_str(&format!(
            "{hdr} {{ type Target = {}; fn deref(&self) -> &Self::Target {{ &self.{acc} }} }}\n",
            field.ty
        ));
    }
}

fn emit_derive_more_deref_mut_struct(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    detail: &FieldsDetail,
    container_attrs: &[String],
) {
    let Some((idx, field)) = select_single_field(detail, &["deref_mut", "deref"]) else {
        return;
    };
    let target = self_ty_str(name, generics);
    let acc = field_access_expr(detail, idx);
    let forward = has_attr_flag(container_attrs, "deref_mut", "forward")
        || has_attr_flag(container_attrs, "deref", "forward")
        || has_attr_flag(&field.attrs, "deref_mut", "forward")
        || has_attr_flag(&field.attrs, "deref", "forward");
    if forward {
        let hdr = build_impl_header(
            generics,
            &[],
            "core::ops::DerefMut",
            &target,
            &[format!("{}: core::ops::DerefMut", field.ty)],
        );
        out.push_str(&format!(
            "{hdr} {{ fn deref_mut(&mut self) -> &mut Self::Target {{ core::ops::DerefMut::deref_mut(&mut self.{acc}) }} }}\n"
        ));
    } else {
        let hdr = build_impl_header(generics, &[], "core::ops::DerefMut", &target, &[]);
        out.push_str(&format!(
            "{hdr} {{ fn deref_mut(&mut self) -> &mut Self::Target {{ &mut self.{acc} }} }}\n"
        ));
    }
}

fn emit_derive_more_as_ref_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let fs = detail_fields(detail);
    if fs.is_empty() {
        return;
    }
    let target = self_ty_str(name, generics);
    let marked: Vec<(usize, &FieldDetail)> = fs
        .iter()
        .enumerate()
        .filter(|(_, f)| has_attr_flag(&f.attrs, "as_ref", ""))
        .collect();
    let targets: Vec<(usize, &FieldDetail)> = if !marked.is_empty() {
        marked
    } else if fs.len() == 1 {
        vec![(0, &fs[0])]
    } else {
        return;
    };
    for (idx, field) in targets {
        let acc = field_access_expr(detail, idx);
        if has_attr_flag(&field.attrs, "as_ref", "forward") {
            let hdr = build_impl_header(
                generics,
                &["__AsRefT: ?core::marker::Sized"],
                "core::convert::AsRef<__AsRefT>",
                &target,
                &[format!("{}: core::convert::AsRef<__AsRefT>", field.ty)],
            );
            out.push_str(&format!(
                "{hdr} {{ fn as_ref(&self) -> &__AsRefT {{ core::convert::AsRef::as_ref(&self.{acc}) }} }}\n"
            ));
        } else {
            let hdr = build_impl_header(generics, &[], &format!("core::convert::AsRef<{}>", field.ty), &target, &[]);
            out.push_str(&format!("{hdr} {{ fn as_ref(&self) -> &{} {{ &self.{acc} }} }}\n", field.ty));
        }
    }
}

fn emit_derive_more_as_mut_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let fs = detail_fields(detail);
    if fs.is_empty() {
        return;
    }
    let target = self_ty_str(name, generics);
    let marked: Vec<(usize, &FieldDetail)> = fs
        .iter()
        .enumerate()
        .filter(|(_, f)| has_attr_flag(&f.attrs, "as_mut", ""))
        .collect();
    let targets: Vec<(usize, &FieldDetail)> = if !marked.is_empty() {
        marked
    } else if fs.len() == 1 {
        vec![(0, &fs[0])]
    } else {
        return;
    };
    for (idx, field) in targets {
        let acc = field_access_expr(detail, idx);
        if has_attr_flag(&field.attrs, "as_mut", "forward") {
            let hdr = build_impl_header(
                generics,
                &["__AsMutT: ?core::marker::Sized"],
                "core::convert::AsMut<__AsMutT>",
                &target,
                &[format!("{}: core::convert::AsMut<__AsMutT>", field.ty)],
            );
            out.push_str(&format!(
                "{hdr} {{ fn as_mut(&mut self) -> &mut __AsMutT {{ core::convert::AsMut::as_mut(&mut self.{acc}) }} }}\n"
            ));
        } else {
            let hdr = build_impl_header(generics, &[], &format!("core::convert::AsMut<{}>", field.ty), &target, &[]);
            out.push_str(&format!(
                "{hdr} {{ fn as_mut(&mut self) -> &mut {} {{ &mut self.{acc} }} }}\n",
                field.ty
            ));
        }
    }
}

fn slice_index_elem_ty(ty: &str) -> Option<String> {
    if let Some(inner) = is_vec_ty(ty) {
        return Some(inner);
    }
    let t = ty.trim();
    for prefix in &["Box<[", "alloc::boxed::Box<[", "std::boxed::Box<["] {
        if let Some(rest) = t.strip_prefix(prefix)
            && let Some(inner) = rest.strip_suffix("]>")
        {
            return Some(inner.trim().to_string());
        }
    }
    let stripped = t.strip_prefix("&mut ").or_else(|| t.strip_prefix('&')).map(str::trim).unwrap_or(t);
    if let Some(rest) = stripped.strip_prefix('[')
        && let Some(inner) = rest.strip_suffix(']')
    {
        if let Some((elem, _)) = inner.split_once(';') {
            return Some(elem.trim().to_string());
        }
        return Some(inner.trim().to_string());
    }
    None
}

fn emit_derive_more_index_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let Some((idx, field)) = select_single_field(detail, &["index"]) else {
        return;
    };
    let target = self_ty_str(name, generics);
    let acc = field_access_expr(detail, idx);
    if let Some(elem) = slice_index_elem_ty(&field.ty) {
        let param = format!("__Idx: core::slice::SliceIndex<[{elem}]>");
        let hdr = build_impl_header(generics, &[&param], "core::ops::Index<__Idx>", &target, &[]);
        out.push_str(&format!(
            "{hdr} {{ type Output = <__Idx as core::slice::SliceIndex<[{elem}]>>::Output; fn index(&self, __idx: __Idx) -> &Self::Output {{ &self.{acc}[__idx] }} }}\n"
        ));
        return;
    }
    let hdr = build_impl_header(
        generics,
        &["__Idx"],
        "core::ops::Index<__Idx>",
        &target,
        &[format!("{}: core::ops::Index<__Idx>", field.ty)],
    );
    out.push_str(&format!(
        "{hdr} {{ type Output = <{fty} as core::ops::Index<__Idx>>::Output; fn index(&self, __idx: __Idx) -> &Self::Output {{ &self.{acc}[__idx] }} }}\n",
        fty = field.ty
    ));
}

fn emit_derive_more_index_mut_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let Some((idx, field)) = select_single_field(detail, &["index_mut", "index"]) else {
        return;
    };
    let target = self_ty_str(name, generics);
    let acc = field_access_expr(detail, idx);
    if let Some(elem) = slice_index_elem_ty(&field.ty) {
        let param = format!("__Idx: core::slice::SliceIndex<[{elem}]>");
        let hdr = build_impl_header(generics, &[&param], "core::ops::IndexMut<__Idx>", &target, &[]);
        out.push_str(&format!(
            "{hdr} {{ fn index_mut(&mut self, __idx: __Idx) -> &mut Self::Output {{ &mut self.{acc}[__idx] }} }}\n"
        ));
        return;
    }
    let hdr = build_impl_header(
        generics,
        &["__Idx"],
        "core::ops::IndexMut<__Idx>",
        &target,
        &[format!("{}: core::ops::IndexMut<__Idx>", field.ty)],
    );
    out.push_str(&format!(
        "{hdr} {{ fn index_mut(&mut self, __idx: __Idx) -> &mut Self::Output {{ &mut self.{acc}[__idx] }} }}\n"
    ));
}

fn emit_derive_more_display_struct(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    detail: &FieldsDetail,
    container_attrs: &[String],
) {
    let (fmt_spec, rename_all) = parse_display_attr(container_attrs);
    let hdr = error_trait_header(generics, "core::fmt::Display", name, &["core::fmt::Display"]);
    if let Some((tpl, pos, named)) = fmt_spec {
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
        let body = emit_display_template(&tpl, &pos, &named, detail);
        out.push_str(&format!(
            "{hdr} {{ fn fmt(&self, __fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ {bind}{body} }} }}\n"
        ));
    } else {
        let body = match detail {
            FieldsDetail::Unit => format!(
                "core::fmt::Formatter::write_str(__fmt, {})",
                string_literal(&rename_all.apply_to_variant(name))
            ),
            FieldsDetail::Tuple(fs) if fs.len() == 1 => "core::fmt::Display::fmt(&self.0, __fmt)".to_string(),
            FieldsDetail::Named(fs) if fs.len() == 1 => {
                let fnm = fs[0].name.as_deref().unwrap_or("_");
                format!("core::fmt::Display::fmt(&self.{fnm}, __fmt)")
            }
            _ => format!(
                "core::fmt::Formatter::write_str(__fmt, {})",
                string_literal(&rename_all.apply_to_variant(name))
            ),
        };
        out.push_str(&format!(
            "{hdr} {{ fn fmt(&self, __fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ {body} }} }}\n"
        ));
    }
}

fn emit_derive_more_display_enum(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    variants: &[VariantSpec],
    container_attrs: &[String],
) {
    let (_, container_rule) = parse_display_attr(container_attrs);
    let hdr = error_trait_header(generics, "core::fmt::Display", name, &["core::fmt::Display"]);
    if variants.is_empty() {
        out.push_str(&format!(
            "{hdr} {{ fn fmt(&self, _fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ match *self {{}} }} }}\n"
        ));
        return;
    }
    let mut arms = Vec::new();
    for v in variants {
        let (vfmt, _) = parse_display_attr(&v.attrs);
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
        let body = if let Some((tpl, pos, named)) = vfmt {
            emit_display_template(&tpl, &pos, &named, &v.detail)
        } else {
            match &v.detail {
                FieldsDetail::Unit => format!(
                    "core::fmt::Formatter::write_str(__fmt, {})",
                    string_literal(&container_rule.apply_to_variant(&v.name))
                ),
                FieldsDetail::Tuple(fs) if fs.len() == 1 => "core::fmt::Display::fmt(__f0, __fmt)".to_string(),
                FieldsDetail::Named(fs) if fs.len() == 1 => {
                    let fnm = clean_ident(fs[0].name.as_deref().unwrap_or("_"));
                    format!("core::fmt::Display::fmt(__f_{fnm}, __fmt)")
                }
                _ => format!(
                    "core::fmt::Formatter::write_str(__fmt, {})",
                    string_literal(&container_rule.apply_to_variant(&v.name))
                ),
            }
        };
        arms.push(format!("{pat} => {{ {body} }}"));
    }
    out.push_str(&format!(
        "{hdr} {{ fn fmt(&self, __fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ match self {{ {} }} }} }}\n",
        arms.join(", ")
    ));
}

fn is_strum_display(raw: &str, container_attrs: &[String], variants: &[VariantSpec], source: &str) -> bool {
    if raw.contains("strum") {
        return true;
    }
    if raw.contains("derive_more") {
        return false;
    }
    if has_attr_flag(container_attrs, "strum", "") || variants.iter().any(|v| has_attr_flag(&v.attrs, "strum", "")) {
        return true;
    }
    if has_attr_flag(container_attrs, "display", "") || variants.iter().any(|v| has_attr_flag(&v.attrs, "display", "")) {
        return false;
    }
    source.contains("strum") && !source.contains("derive_more")
}

struct StrumContainer {
    crate_path: String,
    serialize_all: RenameRule,
    ascii_ci: bool,
}

fn parse_strum_container(attrs: &[String]) -> StrumContainer {
    let mut out = StrumContainer {
        crate_path: "strum".to_string(),
        serialize_all: RenameRule::None,
        ascii_ci: false,
    };
    for attr in attrs {
        let Some(inner) = attr_paren_inner(attr, "strum") else {
            continue;
        };
        for item in split_attr_items(inner) {
            if item == "ascii_case_insensitive" {
                out.ascii_ci = true;
            } else if let Some((k, v)) = parse_kv_str(item) {
                match k {
                    "crate" => out.crate_path = v,
                    "serialize_all" => out.serialize_all = RenameRule::from_str(&v),
                    _ => {}
                }
            }
        }
    }
    out
}

struct StrumVariant {
    display_str: String,
    match_strs: Vec<String>,
    disabled: bool,
    is_default: bool,
    ascii_ci: bool,
}

fn parse_strum_variant(v: &VariantSpec, container: &StrumContainer) -> StrumVariant {
    let mut to_str: Option<String> = None;
    let mut serializes: Vec<String> = Vec::new();
    let mut disabled = false;
    let mut is_default = false;
    let mut ascii_ci = container.ascii_ci;
    for attr in &v.attrs {
        let Some(inner) = attr_paren_inner(attr, "strum") else {
            continue;
        };
        for item in split_attr_items(inner) {
            match item {
                "disabled" => disabled = true,
                "default" => is_default = true,
                "ascii_case_insensitive" => ascii_ci = true,
                _ => {
                    if let Some((k, val)) = parse_kv_str(item) {
                        match k {
                            "to_string" => to_str = Some(val),
                            "serialize" => serializes.push(val),
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    let default_name = container.serialize_all.apply_to_variant(&v.name);
    let display_str = to_str
        .clone()
        .or_else(|| serializes.last().cloned())
        .unwrap_or_else(|| default_name.clone());
    let mut match_strs = Vec::new();
    if let Some(ts) = to_str {
        match_strs.push(ts);
    }
    for s in serializes {
        if !match_strs.contains(&s) {
            match_strs.push(s);
        }
    }
    if match_strs.is_empty() {
        match_strs.push(default_name);
    }
    StrumVariant {
        display_str,
        match_strs,
        disabled,
        is_default,
        ascii_ci,
    }
}

fn variant_ignore_pat(v: &VariantSpec) -> String {
    match &v.fields {
        FieldsShape::Unit => format!("Self::{}", v.name),
        FieldsShape::Tuple(_) => format!("Self::{}(..)", v.name),
        FieldsShape::Named(_) => format!("Self::{} {{ .. }}", v.name),
    }
}

fn variant_default_ctor(v: &VariantSpec) -> String {
    match &v.detail {
        FieldsDetail::Unit => format!("Self::{}", v.name),
        FieldsDetail::Tuple(fs) => {
            let args: Vec<&str> = (0..fs.len()).map(|_| "core::default::Default::default()").collect();
            format!("Self::{}({})", v.name, args.join(", "))
        }
        FieldsDetail::Named(fs) => {
            let inits: Vec<String> = fs
                .iter()
                .map(|f| format!("{}: core::default::Default::default()", f.name.as_deref().unwrap_or("_")))
                .collect();
            format!("Self::{} {{ {} }}", v.name, inits.join(", "))
        }
    }
}

fn emit_strum_display(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let sc = parse_strum_container(container_attrs);
    let hdr = build_impl_header(generics, &[], "core::fmt::Display", &self_ty_str(name, generics), &[]);
    if variants.is_empty() {
        out.push_str(&format!(
            "{hdr} {{ fn fmt(&self, _fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ match *self {{}} }} }}\n"
        ));
        return;
    }
    let mut arms = Vec::new();
    for v in variants {
        let sv = parse_strum_variant(v, &sc);
        if sv.display_str.contains('{') {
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
            let body = emit_display_template(&sv.display_str, &[], &[], &v.detail);
            arms.push(format!("{pat} => {{ {body} }}"));
        } else {
            let pat = variant_ignore_pat(v);
            arms.push(format!(
                "{pat} => core::fmt::Formatter::write_str(__fmt, {})",
                string_literal(&sv.display_str)
            ));
        }
    }
    out.push_str(&format!(
        "{hdr} {{ fn fmt(&self, __fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ match self {{ {} }} }} }}\n",
        arms.join(", ")
    ));
}

fn emit_strum_as_ref_str(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let sc = parse_strum_container(container_attrs);
    let hdr = build_impl_header(generics, &[], "core::convert::AsRef<str>", &self_ty_str(name, generics), &[]);
    if variants.is_empty() {
        out.push_str(&format!("{hdr} {{ fn as_ref(&self) -> &'static str {{ match *self {{}} }} }}\n"));
        return;
    }
    let mut arms = Vec::new();
    for v in variants {
        let sv = parse_strum_variant(v, &sc);
        arms.push(format!("{} => {}", variant_ignore_pat(v), string_literal(&sv.display_str)));
    }
    out.push_str(&format!(
        "{hdr} {{ fn as_ref(&self) -> &'static str {{ match self {{ {} }} }} }}\n",
        arms.join(", ")
    ));
}

fn emit_strum_into_static_str(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let sc = parse_strum_container(container_attrs);
    let target = self_ty_str(name, generics);
    let mut arms = Vec::new();
    for v in variants {
        let sv = parse_strum_variant(v, &sc);
        let pat = match &v.fields {
            FieldsShape::Unit => format!("{name}::{}", v.name),
            FieldsShape::Tuple(_) => format!("{name}::{}(..)", v.name),
            FieldsShape::Named(_) => format!("{name}::{} {{ .. }}", v.name),
        };
        arms.push(format!("{pat} => {}", string_literal(&sv.display_str)));
    }
    let body = if arms.is_empty() {
        "match *__v {}".to_string()
    } else {
        format!("match __v {{ {} }}", arms.join(", "))
    };
    let hdr_owned = build_impl_header(generics, &[], &format!("core::convert::From<{target}>"), "&'static str", &[]);
    out.push_str(&format!("{hdr_owned} {{ fn from(__v: {target}) -> &'static str {{ {body} }} }}\n"));
    let hdr_ref = build_impl_header(
        generics,
        &["'__strum_a"],
        &format!("core::convert::From<&'__strum_a {target}>"),
        "&'static str",
        &[],
    );
    out.push_str(&format!(
        "{hdr_ref} {{ fn from(__v: &'__strum_a {target}) -> &'static str {{ {body} }} }}\n"
    ));
}

fn emit_strum_enum_string(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let sc = parse_strum_container(container_attrs);
    let target = self_ty_str(name, generics);
    let hdr = build_impl_header(generics, &[], "core::str::FromStr", &target, &[]);
    let mut stmts = String::new();
    let mut default_arm: Option<String> = None;
    for v in variants {
        let sv = parse_strum_variant(v, &sc);
        if sv.disabled {
            continue;
        }
        if sv.is_default {
            match &v.detail {
                FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                    default_arm = Some(format!(
                        "core::result::Result::Ok(Self::{}(core::convert::From::from(__s)))",
                        v.name
                    ));
                }
                FieldsDetail::Named(fs) if fs.len() == 1 => {
                    let fnm = fs[0].name.as_deref().unwrap_or("_");
                    default_arm = Some(format!(
                        "core::result::Result::Ok(Self::{} {{ {fnm}: core::convert::From::from(__s) }})",
                        v.name
                    ));
                }
                _ => {
                    default_arm = Some(format!("core::result::Result::Ok({})", variant_default_ctor(v)));
                }
            }
            continue;
        }
        let ctor = variant_default_ctor(v);
        let conds: Vec<String> = sv
            .match_strs
            .iter()
            .map(|s| {
                if sv.ascii_ci {
                    format!("__s.eq_ignore_ascii_case({})", string_literal(s))
                } else {
                    format!("__s == {}", string_literal(s))
                }
            })
            .collect();
        stmts.push_str(&format!(
            "if {} {{ return core::result::Result::Ok({ctor}); }} ",
            conds.join(" || ")
        ));
    }
    let fallback = default_arm.unwrap_or_else(|| format!("core::result::Result::Err({}::ParseError::VariantNotFound)", sc.crate_path));
    out.push_str(&format!(
        "{hdr} {{ type Err = {}::ParseError; fn from_str(__s: &str) -> core::result::Result<Self, Self::Err> {{ {stmts}{fallback} }} }}\n",
        sc.crate_path
    ));
}

fn emit_strum_enum_iter(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let sc = parse_strum_container(container_attrs);
    let target = self_ty_str(name, generics);
    let iter_name = format!("{name}Iter");
    let (gen_str, args_str, _) = generic_parts(generics);
    let active: Vec<&VariantSpec> = variants.iter().filter(|v| !parse_strum_variant(v, &sc).disabled).collect();
    let count = active.len();
    let iter_ty = if generics.arg_names.is_empty() {
        iter_name.clone()
    } else {
        format!("{iter_name}{args_str}")
    };
    let marker_field = if generics.arg_names.is_empty() {
        String::new()
    } else {
        format!(", _marker: core::marker::PhantomData<{target}>")
    };
    let marker_init = if generics.arg_names.is_empty() {
        String::new()
    } else {
        ", _marker: core::marker::PhantomData".to_string()
    };
    let mut arms = Vec::new();
    for (idx, v) in active.iter().enumerate() {
        let ctor = match &v.detail {
            FieldsDetail::Unit => format!("{name}::{}", v.name),
            FieldsDetail::Tuple(fs) => {
                let args: Vec<&str> = (0..fs.len()).map(|_| "core::default::Default::default()").collect();
                format!("{name}::{}({})", v.name, args.join(", "))
            }
            FieldsDetail::Named(fs) => {
                let inits: Vec<String> = fs
                    .iter()
                    .map(|f| format!("{}: core::default::Default::default()", f.name.as_deref().unwrap_or("_")))
                    .collect();
                format!("{name}::{} {{ {} }}", v.name, inits.join(", "))
            }
        };
        arms.push(format!("{idx}usize => core::option::Option::Some({ctor})"));
    }
    arms.push("_ => core::option::Option::None".to_string());
    let get_body = format!("match __idx {{ {} }}", arms.join(", "));
    out.push_str(&format!(
        "pub struct {iter_name}{gen_str} {{ idx: usize, back_idx: usize{marker_field} }}\n"
    ));
    let clone_hdr = build_impl_header(generics, &[], "core::clone::Clone", &iter_ty, &[]);
    out.push_str(&format!(
        "{clone_hdr} {{ fn clone(&self) -> Self {{ Self {{ idx: self.idx, back_idx: self.back_idx{marker_init} }} }} }}\n"
    ));
    let iter_hdr = build_impl_header(generics, &[], "core::iter::Iterator", &iter_ty, &[]);
    out.push_str(&format!(
        "{iter_hdr} {{ type Item = {target}; fn next(&mut self) -> core::option::Option<Self::Item> {{ if self.idx >= self.back_idx {{ return core::option::Option::None; }} let __idx = self.idx; self.idx += 1; {get_body} }} fn size_hint(&self) -> (usize, core::option::Option<usize>) {{ let __rem = self.back_idx.saturating_sub(self.idx); (__rem, core::option::Option::Some(__rem)) }} }}\n"
    ));
    let dei_hdr = build_impl_header(generics, &[], "core::iter::DoubleEndedIterator", &iter_ty, &[]);
    out.push_str(&format!(
        "{dei_hdr} {{ fn next_back(&mut self) -> core::option::Option<Self::Item> {{ if self.idx >= self.back_idx {{ return core::option::Option::None; }} self.back_idx -= 1; let __idx = self.back_idx; {get_body} }} }}\n"
    ));
    let esi_hdr = build_impl_header(generics, &[], "core::iter::ExactSizeIterator", &iter_ty, &[]);
    out.push_str(&format!(
        "{esi_hdr} {{ fn len(&self) -> usize {{ self.back_idx.saturating_sub(self.idx) }} }}\n"
    ));
    let fused_hdr = build_impl_header(generics, &[], "core::iter::FusedIterator", &iter_ty, &[]);
    out.push_str(&format!("{fused_hdr} {{}}\n"));
    let iei_hdr = build_impl_header(generics, &[], &format!("{}::IntoEnumIterator", sc.crate_path), &target, &[]);
    out.push_str(&format!(
        "{iei_hdr} {{ type Iterator = {iter_ty}; fn iter() -> Self::Iterator {{ {iter_name} {{ idx: 0usize, back_idx: {count}usize{marker_init} }} }} }}\n"
    ));
}

struct RlpOpts {
    crate_path: String,
    trailing: bool,
    no_gaps: bool,
    canonical: bool,
}

fn parse_rlp_opts(attrs: &[String]) -> RlpOpts {
    let mut out = RlpOpts {
        crate_path: "alloy_rlp".to_string(),
        trailing: false,
        no_gaps: false,
        canonical: false,
    };
    for attr in attrs {
        let Some(inner) = attr_paren_inner(attr, "rlp") else {
            continue;
        };
        for item in split_attr_items(inner) {
            if item == "trailing" {
                out.trailing = true;
            } else if let Some(rest) = item.strip_prefix("trailing")
                && let Some(sub) = rest.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')'))
            {
                out.trailing = true;
                for s in split_attr_items(sub) {
                    if s == "no_gaps" {
                        out.no_gaps = true;
                    } else if s == "canonical" {
                        out.canonical = true;
                    }
                }
            } else if let Some((k, v)) = parse_kv_str(item)
                && k == "crate"
            {
                out.crate_path = v;
            }
        }
    }
    out
}

fn is_option_ty(ty: &str) -> Option<String> {
    let t = ty.trim();
    for prefix in &["Option<", "core::option::Option<", "std::option::Option<"] {
        if let Some(rest) = t.strip_prefix(prefix)
            && let Some(inner) = rest.strip_suffix('>')
        {
            return Some(inner.trim().to_string());
        }
    }
    None
}

fn is_vec_ty(ty: &str) -> Option<String> {
    let t = ty.trim();
    for prefix in &["Vec<", "alloc::vec::Vec<", "std::vec::Vec<"] {
        if let Some(rest) = t.strip_prefix(prefix)
            && let Some(inner) = rest.strip_suffix('>')
        {
            return Some(inner.trim().to_string());
        }
    }
    None
}

fn rlp_field_skip(f: &FieldDetail) -> bool {
    has_attr_flag(&f.attrs, "rlp", "skip") || has_attr_flag(&f.attrs, "rlp", "default")
}

fn emit_rlp_encodable_wrapper(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    let opts = parse_rlp_opts(container_attrs);
    let rc = &opts.crate_path;
    let fs = detail_fields(detail);
    let active: Vec<(usize, &FieldDetail)> = fs.iter().enumerate().filter(|(_, f)| !rlp_field_skip(f)).collect();
    let Some(&(idx, _)) = active.first() else {
        return;
    };
    let acc = field_access_expr(detail, idx);
    let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {rc}::Encodable")).collect();
    let hdr = build_impl_header(generics, &[], &format!("{rc}::Encodable"), &self_ty_str(name, generics), &preds);
    out.push_str(&format!(
        "{hdr} {{ fn encode(&self, __out: &mut dyn {rc}::BufMut) {{ {rc}::Encodable::encode(&self.{acc}, __out); }} fn length(&self) -> usize {{ {rc}::Encodable::length(&self.{acc}) }} }}\n"
    ));
}

fn emit_rlp_decodable_wrapper(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    let opts = parse_rlp_opts(container_attrs);
    let rc = &opts.crate_path;
    let fs = detail_fields(detail);
    let active: Vec<usize> = fs.iter().enumerate().filter(|(_, f)| !rlp_field_skip(f)).map(|(i, _)| i).collect();
    let Some(&aidx) = active.first() else {
        return;
    };
    let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {rc}::Decodable")).collect();
    let hdr = build_impl_header(generics, &[], &format!("{rc}::Decodable"), &self_ty_str(name, generics), &preds);
    let ctor = match detail {
        FieldsDetail::Unit => "Self".to_string(),
        FieldsDetail::Tuple(fs) => {
            let parts: Vec<String> = (0..fs.len())
                .map(|i| {
                    if i == aidx {
                        format!("{rc}::Decodable::decode(__buf)?")
                    } else {
                        "core::default::Default::default()".to_string()
                    }
                })
                .collect();
            format!("Self({})", parts.join(", "))
        }
        FieldsDetail::Named(fs) => {
            let parts: Vec<String> = fs
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    let fnm = f.name.as_deref().unwrap_or("_");
                    if i == aidx {
                        format!("{fnm}: {rc}::Decodable::decode(__buf)?")
                    } else {
                        format!("{fnm}: core::default::Default::default()")
                    }
                })
                .collect();
            format!("Self {{ {} }}", parts.join(", "))
        }
    };
    out.push_str(&format!(
        "{hdr} {{ fn decode(__buf: &mut &[u8]) -> {rc}::Result<Self> {{ core::result::Result::Ok({ctor}) }} }}\n"
    ));
}

fn emit_rlp_encodable_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    let opts = parse_rlp_opts(container_attrs);
    let rc = &opts.crate_path;
    let fs = detail_fields(detail);
    let active: Vec<(usize, &FieldDetail)> = fs.iter().enumerate().filter(|(_, f)| !rlp_field_skip(f)).collect();
    let trailing_start = if opts.trailing {
        let mut s = active.len();
        while s > 0 && is_option_ty(&active[s - 1].1.ty).is_some() {
            s -= 1;
        }
        s
    } else {
        active.len()
    };
    let mut len_body = String::from("let mut __plen = 0usize; ");
    let mut enc_body = String::new();
    for &(idx, _) in &active[..trailing_start] {
        let acc = field_access_expr(detail, idx);
        len_body.push_str(&format!("__plen += {rc}::Encodable::length(&self.{acc}); "));
        enc_body.push_str(&format!("{rc}::Encodable::encode(&self.{acc}, __out); "));
    }
    if trailing_start < active.len() {
        let trailing = &active[trailing_start..];
        let mut last_some_checks = String::from("let mut __last_some = 0usize; ");
        for (ti, &(idx, _)) in trailing.iter().enumerate() {
            let acc = field_access_expr(detail, idx);
            last_some_checks.push_str(&format!("if self.{acc}.is_some() {{ __last_some = {}usize; }} ", ti + 1));
        }
        len_body.push_str(&last_some_checks);
        enc_body.push_str(&last_some_checks);
        for (ti, &(idx, _)) in trailing.iter().enumerate() {
            let acc = field_access_expr(detail, idx);
            len_body.push_str(&format!(
                "if {ti}usize < __last_some {{ match &self.{acc} {{ core::option::Option::Some(__v) => {{ __plen += {rc}::Encodable::length(__v); }} core::option::Option::None => {{ __plen += 1usize; }} }} }} "
            ));
            enc_body.push_str(&format!(
                "if {ti}usize < __last_some {{ match &self.{acc} {{ core::option::Option::Some(__v) => {{ {rc}::Encodable::encode(__v, __out); }} core::option::Option::None => {{ {rc}::Encodable::encode(&\"\", __out); }} }} }} "
            ));
        }
    }
    let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {rc}::Encodable")).collect();
    let hdr = build_impl_header(generics, &[], &format!("{rc}::Encodable"), &self_ty_str(name, generics), &preds);
    out.push_str(&format!(
        "{hdr} {{ fn encode(&self, __out: &mut dyn {rc}::BufMut) {{ {len_body} let __hdr = {rc}::Header {{ list: true, payload_length: __plen }}; __hdr.encode(__out); {enc_body} }} fn length(&self) -> usize {{ {len_body} let __hdr = {rc}::Header {{ list: true, payload_length: __plen }}; __hdr.length() + __plen }} }}\n"
    ));
}

fn emit_rlp_decodable_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    let opts = parse_rlp_opts(container_attrs);
    let rc = &opts.crate_path;
    let fs = detail_fields(detail);
    let active_indices: Vec<usize> = fs.iter().enumerate().filter(|(_, f)| !rlp_field_skip(f)).map(|(i, _)| i).collect();
    let trailing_start_active = if opts.trailing {
        let mut s = active_indices.len();
        while s > 0 && is_option_ty(&fs[active_indices[s - 1]].ty).is_some() {
            s -= 1;
        }
        s
    } else {
        active_indices.len()
    };
    let trailing_set: Vec<usize> = active_indices[trailing_start_active..].to_vec();
    let mut field_inits = Vec::new();
    for (idx, f) in fs.iter().enumerate() {
        let expr = if rlp_field_skip(f) {
            "core::default::Default::default()".to_string()
        } else if trailing_set.contains(&idx) {
            if opts.no_gaps {
                format!(
                    "if __started_len - __b.len() < __hdr.payload_length {{ core::option::Option::Some({rc}::Decodable::decode(__b)?) }} else {{ core::option::Option::None }}"
                )
            } else if opts.canonical {
                format!(
                    "if __started_len - __b.len() < __hdr.payload_length {{ if __b.first().copied() == core::option::Option::Some(0x80u8) {{ *__b = &__b[1..]; if __started_len - __b.len() >= __hdr.payload_length {{ return core::result::Result::Err({rc}::Error::Custom(\"non-canonical trailing None\")); }} core::option::Option::None }} else {{ core::option::Option::Some({rc}::Decodable::decode(__b)?) }} }} else {{ core::option::Option::None }}"
                )
            } else {
                format!(
                    "if __started_len - __b.len() < __hdr.payload_length {{ if __b.first().copied() == core::option::Option::Some(0x80u8) {{ *__b = &__b[1..]; core::option::Option::None }} else {{ core::option::Option::Some({rc}::Decodable::decode(__b)?) }} }} else {{ core::option::Option::None }}"
                )
            }
        } else {
            format!("{rc}::Decodable::decode(__b)?")
        };
        match detail {
            FieldsDetail::Named(_) => {
                let fnm = f.name.as_deref().unwrap_or("_");
                field_inits.push(format!("{fnm}: {expr}"));
            }
            FieldsDetail::Tuple(_) => field_inits.push(expr),
            FieldsDetail::Unit => {}
        }
    }
    let ctor = match detail {
        FieldsDetail::Unit => "Self".to_string(),
        FieldsDetail::Tuple(_) => format!("Self({})", field_inits.join(", ")),
        FieldsDetail::Named(_) => format!("Self {{ {} }}", field_inits.join(", ")),
    };
    let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {rc}::Decodable")).collect();
    let hdr = build_impl_header(generics, &[], &format!("{rc}::Decodable"), &self_ty_str(name, generics), &preds);
    out.push_str(&format!(
        "{hdr} {{ fn decode(__b: &mut &[u8]) -> {rc}::Result<Self> {{ let __hdr = {rc}::Header::decode(__b)?; if !__hdr.list {{ return core::result::Result::Err({rc}::Error::UnexpectedString); }} let __started_len = __b.len(); if __started_len < __hdr.payload_length {{ return core::result::Result::Err({rc}::Error::InputTooShort); }} let __this = {ctor}; let __consumed = __started_len - __b.len(); if __consumed != __hdr.payload_length {{ return core::result::Result::Err({rc}::Error::ListLengthMismatch {{ expected: __hdr.payload_length, got: __consumed }}); }} core::result::Result::Ok(__this) }} }}\n"
    ));
}

struct ClapContainer {
    crate_path: String,
    name: Option<String>,
    about: Option<String>,
    version: Option<String>,
    rename_all: RenameRule,
}

fn parse_clap_container(attrs: &[String]) -> ClapContainer {
    let mut out = ClapContainer {
        crate_path: "clap".to_string(),
        name: None,
        about: None,
        version: None,
        rename_all: RenameRule::KebabCase,
    };
    for attr in attrs {
        let Some(inner) = attr_paren_inner(attr, "command").or_else(|| attr_paren_inner(attr, "clap")) else {
            continue;
        };
        for item in split_attr_items(inner) {
            if let Some((k, v)) = parse_kv_str(item) {
                match k {
                    "crate" => out.crate_path = v,
                    "name" => out.name = Some(v),
                    "about" => out.about = Some(v),
                    "version" => out.version = Some(v),
                    "rename_all" => out.rename_all = RenameRule::from_str(&v),
                    _ => {}
                }
            }
        }
    }
    out
}

struct ClapField {
    id: String,
    long: Option<String>,
    short: Option<char>,
    default_value: Option<String>,
    default_value_t: Option<Option<String>>,
    value_enum: bool,
    flatten: bool,
    subcommand: bool,
    skip: bool,
    help: Option<String>,
}

fn parse_clap_field(f: &FieldDetail, idx: usize) -> ClapField {
    let raw_name = f
        .name
        .as_deref()
        .map(clean_ident)
        .map(str::to_string)
        .unwrap_or_else(|| format!("arg{idx}"));
    let mut out = ClapField {
        id: raw_name.clone(),
        long: None,
        short: None,
        default_value: None,
        default_value_t: None,
        value_enum: false,
        flatten: false,
        subcommand: false,
        skip: false,
        help: None,
    };
    for attr in &f.attrs {
        if let Some(inner) = attr_paren_inner(attr, "command").or_else(|| attr_paren_inner(attr, "clap")) {
            for item in split_attr_items(inner) {
                match item {
                    "flatten" => out.flatten = true,
                    "subcommand" => out.subcommand = true,
                    _ => {}
                }
            }
        }
        let Some(inner) = attr_paren_inner(attr, "arg").or_else(|| attr_paren_inner(attr, "clap")) else {
            continue;
        };
        for item in split_attr_items(inner) {
            match item {
                "long" => out.long = Some(RenameRule::KebabCase.apply_to_field(&raw_name)),
                "short" => {
                    if let Some(c) = raw_name.chars().next() {
                        out.short = Some(c);
                    }
                }
                "value_enum" => out.value_enum = true,
                "flatten" => out.flatten = true,
                "subcommand" => out.subcommand = true,
                "skip" => out.skip = true,
                "default_value_t" => out.default_value_t = Some(None),
                _ => {
                    if let Some((k, v)) = parse_kv_str(item) {
                        match k {
                            "id" => out.id = v,
                            "long" => out.long = Some(v),
                            "default_value" => out.default_value = Some(v),
                            "help" => out.help = Some(v),
                            _ => {}
                        }
                    } else if let Some((k, v)) = item.split_once('=') {
                        let key = k.trim();
                        let val = v.trim();
                        match key {
                            "short" => {
                                let trimmed = val.trim_matches('\'');
                                if let Some(c) = trimmed.chars().next() {
                                    out.short = Some(c);
                                }
                            }
                            "default_value_t" => out.default_value_t = Some(Some(val.to_string())),
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    out
}

fn emit_clap_value_enum(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let cc = parse_clap_container(container_attrs);
    let cp = &cc.crate_path;
    let target = self_ty_str(name, generics);
    let mut variant_exprs = Vec::new();
    let mut pv_arms = Vec::new();
    for v in variants {
        let mut skip = false;
        let mut vname = cc.rename_all.apply_to_variant(&v.name);
        let mut aliases = Vec::new();
        for attr in &v.attrs {
            let Some(inner) = attr_paren_inner(attr, "value").or_else(|| attr_paren_inner(attr, "clap")) else {
                continue;
            };
            for item in split_attr_items(inner) {
                if item == "skip" {
                    skip = true;
                } else if let Some((k, val)) = parse_kv_str(item) {
                    match k {
                        "name" => vname = val,
                        "alias" => aliases.push(val),
                        _ => {}
                    }
                }
            }
        }
        if skip || !matches!(v.fields, FieldsShape::Unit) {
            pv_arms.push(format!("{} => core::option::Option::None", variant_ignore_pat(v)));
            continue;
        }
        variant_exprs.push(format!("Self::{}", v.name));
        let mut pv = format!("{cp}::builder::PossibleValue::new({})", string_literal(&vname));
        for al in aliases {
            pv.push_str(&format!(".alias({})", string_literal(&al)));
        }
        pv_arms.push(format!("Self::{} => core::option::Option::Some({pv})", v.name));
    }
    let hdr = build_impl_header(generics, &[], &format!("{cp}::ValueEnum"), &target, &[]);
    out.push_str(&format!(
        "{hdr} {{ fn value_variants<'__a>() -> &'__a [Self] {{ &[{}] }} fn to_possible_value(&self) -> core::option::Option<{cp}::builder::PossibleValue> {{ match self {{ {} }} }} }}\n",
        variant_exprs.join(", "),
        pv_arms.join(", ")
    ));
}

fn emit_clap_fields_augment(aug: &mut String, fs: &[FieldDetail], cp: &str) {
    for (idx, f) in fs.iter().enumerate() {
        let cf = parse_clap_field(f, idx);
        if cf.skip {
            continue;
        }
        if cf.flatten {
            aug.push_str(&format!("__cmd = <{} as {cp}::Args>::augment_args(__cmd); ", f.ty));
            continue;
        }
        if cf.subcommand {
            if let Some(inner) = is_option_ty(&f.ty) {
                aug.push_str(&format!("__cmd = <{inner} as {cp}::Subcommand>::augment_subcommands(__cmd); "));
            } else {
                aug.push_str(&format!(
                    "__cmd = <{} as {cp}::Subcommand>::augment_subcommands(__cmd).subcommand_required(true); ",
                    f.ty
                ));
            }
            continue;
        }
        let id_lit = string_literal(&cf.id);
        aug.push_str(&format!("let mut __arg = {cp}::Arg::new({id_lit}); "));
        if let Some(long_nm) = &cf.long {
            aug.push_str(&format!("__arg = __arg.long({}); ", string_literal(long_nm)));
        }
        if let Some(sh) = cf.short {
            aug.push_str(&format!("__arg = __arg.short({sh:?}); "));
        }
        if let Some(help) = &cf.help {
            aug.push_str(&format!("__arg = __arg.help({}); ", string_literal(help)));
        }
        if let Some(dv) = &cf.default_value {
            aug.push_str(&format!("__arg = __arg.default_value({}); ", string_literal(dv)));
        }
        let ty_trim = f.ty.trim();
        if ty_trim == "bool" {
            aug.push_str(&format!("__arg = __arg.action({cp}::ArgAction::SetTrue); "));
        } else if let Some(inner) = is_vec_ty(ty_trim) {
            aug.push_str(&format!("__arg = __arg.action({cp}::ArgAction::Append); "));
            if cf.value_enum {
                aug.push_str(&format!(
                    "__arg = __arg.value_parser({cp}::builder::EnumValueParser::<{inner}>::new()); "
                ));
            } else if inner != "String" && inner != "std::string::String" && inner != "alloc::string::String" {
                aug.push_str(&format!(
                    "__arg = __arg.value_parser({cp}::builder::ValueParser::new(|__s: &str| <{inner} as core::str::FromStr>::from_str(__s))); "
                ));
            }
        } else if let Some(inner) = is_option_ty(ty_trim) {
            if cf.value_enum {
                aug.push_str(&format!(
                    "__arg = __arg.value_parser({cp}::builder::EnumValueParser::<{inner}>::new()); "
                ));
            } else if inner != "String" && inner != "std::string::String" && inner != "alloc::string::String" {
                aug.push_str(&format!(
                    "__arg = __arg.value_parser({cp}::builder::ValueParser::new(|__s: &str| <{inner} as core::str::FromStr>::from_str(__s))); "
                ));
            }
        } else {
            if cf.default_value.is_none() && cf.default_value_t.is_none() {
                aug.push_str("__arg = __arg.required(true); ");
            }
            if cf.value_enum {
                aug.push_str(&format!(
                    "__arg = __arg.value_parser({cp}::builder::EnumValueParser::<{ty_trim}>::new()); "
                ));
            } else if ty_trim != "String" && ty_trim != "std::string::String" && ty_trim != "alloc::string::String" {
                aug.push_str(&format!(
                    "__arg = __arg.value_parser({cp}::builder::ValueParser::new(|__s: &str| <{ty_trim} as core::str::FromStr>::from_str(__s))); "
                ));
            }
        }
        aug.push_str("__cmd = __cmd.arg(__arg); ");
    }
}

fn emit_clap_field_extract(f: &FieldDetail, idx: usize, cp: &str, matches_var: &str) -> String {
    let cf = parse_clap_field(f, idx);
    if cf.skip {
        return "core::default::Default::default()".to_string();
    }
    if cf.flatten {
        return format!("<{} as {cp}::FromArgMatches>::from_arg_matches({matches_var})?", f.ty);
    }
    if cf.subcommand {
        if let Some(inner) = is_option_ty(&f.ty) {
            return format!(
                "if {matches_var}.subcommand().is_some() {{ core::option::Option::Some(<{inner} as {cp}::FromArgMatches>::from_arg_matches({matches_var})?) }} else {{ core::option::Option::None }}"
            );
        }
        return format!("<{} as {cp}::FromArgMatches>::from_arg_matches({matches_var})?", f.ty);
    }
    let id_lit = string_literal(&cf.id);
    let ty_trim = f.ty.trim();
    if ty_trim == "bool" {
        format!("{matches_var}.get_flag({id_lit})")
    } else if let Some(inner) = is_vec_ty(ty_trim) {
        format!("{matches_var}.get_many::<{inner}>({id_lit}).map(|__it| __it.cloned().collect()).unwrap_or_default()")
    } else if let Some(inner) = is_option_ty(ty_trim) {
        format!("{matches_var}.get_one::<{inner}>({id_lit}).cloned()")
    } else if let Some(default_opt) = cf.default_value_t {
        let def_expr = default_opt.unwrap_or_else(|| "core::default::Default::default()".to_string());
        format!("{matches_var}.get_one::<{ty_trim}>({id_lit}).cloned().unwrap_or_else(|| {def_expr})")
    } else {
        format!(
            "{matches_var}.get_one::<{ty_trim}>({id_lit}).cloned().ok_or_else(|| {cp}::Error::raw({cp}::error::ErrorKind::MissingRequiredArgument, {}))?",
            string_literal(&format!("missing argument: {}", cf.id))
        )
    }
}

fn emit_clap_args_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    let cc = parse_clap_container(container_attrs);
    let cp = &cc.crate_path;
    let target = self_ty_str(name, generics);
    let fs = detail_fields(detail);
    let mut aug = String::new();
    emit_clap_fields_augment(&mut aug, fs, cp);
    let args_hdr = build_impl_header(generics, &[], &format!("{cp}::Args"), &target, &[]);
    out.push_str(&format!(
        "{args_hdr} {{ fn augment_args(mut __cmd: {cp}::Command) -> {cp}::Command {{ {aug} __cmd }} fn augment_args_for_update(__cmd: {cp}::Command) -> {cp}::Command {{ <Self as {cp}::Args>::augment_args(__cmd) }} }}\n"
    ));
    let mut inits = Vec::new();
    for (idx, f) in fs.iter().enumerate() {
        let expr = emit_clap_field_extract(f, idx, cp, "__matches");
        match detail {
            FieldsDetail::Named(_) => {
                let fnm = f.name.as_deref().unwrap_or("_");
                inits.push(format!("{fnm}: {expr}"));
            }
            FieldsDetail::Tuple(_) => inits.push(expr),
            FieldsDetail::Unit => {}
        }
    }
    let ctor = match detail {
        FieldsDetail::Unit => "Self".to_string(),
        FieldsDetail::Tuple(_) => format!("Self({})", inits.join(", ")),
        FieldsDetail::Named(_) => format!("Self {{ {} }}", inits.join(", ")),
    };
    let fam_hdr = build_impl_header(generics, &[], &format!("{cp}::FromArgMatches"), &target, &[]);
    out.push_str(&format!(
        "{fam_hdr} {{ fn from_arg_matches(__matches: &{cp}::ArgMatches) -> core::result::Result<Self, {cp}::Error> {{ core::result::Result::Ok({ctor}) }} fn update_from_arg_matches(&mut self, __matches: &{cp}::ArgMatches) -> core::result::Result<(), {cp}::Error> {{ *self = <Self as {cp}::FromArgMatches>::from_arg_matches(__matches)?; core::result::Result::Ok(()) }} }}\n"
    ));
}

fn emit_clap_subcommand_enum(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let cc = parse_clap_container(container_attrs);
    let cp = &cc.crate_path;
    let target = self_ty_str(name, generics);
    let mut aug = String::new();
    let mut has_checks = Vec::new();
    let mut match_arms = Vec::new();
    let mut flatten_arms = Vec::new();
    for v in variants {
        let flatten = has_attr_flag(&v.attrs, "command", "flatten") || has_attr_flag(&v.attrs, "clap", "flatten");
        if flatten
            && let FieldsDetail::Tuple(fs) = &v.detail
            && fs.len() == 1
        {
            let inner = &fs[0].ty;
            aug.push_str(&format!("__cmd = <{inner} as {cp}::Subcommand>::augment_subcommands(__cmd); "));
            has_checks.push(format!("<{inner} as {cp}::Subcommand>::has_subcommand(__name)"));
            flatten_arms.push(format!(
                "if <{inner} as {cp}::Subcommand>::has_subcommand(__sub_name) {{ return core::result::Result::Ok(Self::{}(<{inner} as {cp}::FromArgMatches>::from_arg_matches(__matches)?)); }} ",
                v.name
            ));
            continue;
        }
        let vname = find_attr_kv(&v.attrs, "command", "name")
            .or_else(|| find_attr_kv(&v.attrs, "clap", "name"))
            .unwrap_or_else(|| cc.rename_all.apply_to_variant(&v.name));
        let vlit = string_literal(&vname);
        has_checks.push(format!("__name == {vlit}"));
        aug.push_str(&format!("let mut __sub = {cp}::Command::new({vlit}); "));
        match &v.detail {
            FieldsDetail::Unit => {
                match_arms.push(format!("{vlit} => core::result::Result::Ok(Self::{})", v.name));
            }
            FieldsDetail::Tuple(fs) if fs.len() == 1 => {
                let inner = &fs[0].ty;
                aug.push_str(&format!("__sub = <{inner} as {cp}::Args>::augment_args(__sub); "));
                match_arms.push(format!(
                    "{vlit} => core::result::Result::Ok(Self::{}(<{inner} as {cp}::FromArgMatches>::from_arg_matches(__sub_matches)?))",
                    v.name
                ));
            }
            FieldsDetail::Tuple(fs) => {
                let mut sub_aug = String::new();
                emit_clap_fields_augment(&mut sub_aug, fs, cp);
                let sub_aug = sub_aug.replace("__cmd", "__sub");
                aug.push_str(&sub_aug);
                let inits: Vec<String> = fs
                    .iter()
                    .enumerate()
                    .map(|(i, f)| emit_clap_field_extract(f, i, cp, "__sub_matches"))
                    .collect();
                match_arms.push(format!(
                    "{vlit} => core::result::Result::Ok(Self::{}({}))",
                    v.name,
                    inits.join(", ")
                ));
            }
            FieldsDetail::Named(fs) => {
                let mut sub_aug = String::new();
                emit_clap_fields_augment(&mut sub_aug, fs, cp);
                let sub_aug = sub_aug.replace("__cmd", "__sub");
                aug.push_str(&sub_aug);
                let inits: Vec<String> = fs
                    .iter()
                    .enumerate()
                    .map(|(i, f)| {
                        let fnm = f.name.as_deref().unwrap_or("_");
                        format!("{fnm}: {}", emit_clap_field_extract(f, i, cp, "__sub_matches"))
                    })
                    .collect();
                match_arms.push(format!(
                    "{vlit} => core::result::Result::Ok(Self::{} {{ {} }})",
                    v.name,
                    inits.join(", ")
                ));
            }
        }
        aug.push_str("__cmd = __cmd.subcommand(__sub); ");
    }
    let has_expr = if has_checks.is_empty() {
        "false".to_string()
    } else {
        has_checks.join(" || ")
    };
    let sub_hdr = build_impl_header(generics, &[], &format!("{cp}::Subcommand"), &target, &[]);
    out.push_str(&format!(
        "{sub_hdr} {{ fn augment_subcommands(mut __cmd: {cp}::Command) -> {cp}::Command {{ {aug} __cmd }} fn augment_subcommands_for_update(__cmd: {cp}::Command) -> {cp}::Command {{ <Self as {cp}::Subcommand>::augment_subcommands(__cmd) }} fn has_subcommand(__name: &str) -> bool {{ {has_expr} }} }}\n"
    ));
    let fallback_arm = format!(
        "_ => {{ {} core::result::Result::Err({cp}::Error::raw({cp}::error::ErrorKind::InvalidSubcommand, \"unknown subcommand\")) }}",
        flatten_arms.join(" ")
    );
    match_arms.push(fallback_arm);
    let fam_hdr = build_impl_header(generics, &[], &format!("{cp}::FromArgMatches"), &target, &[]);
    out.push_str(&format!(
        "{fam_hdr} {{ fn from_arg_matches(__matches: &{cp}::ArgMatches) -> core::result::Result<Self, {cp}::Error> {{ let core::option::Option::Some((__sub_name, __sub_matches)) = __matches.subcommand() else {{ return core::result::Result::Err({cp}::Error::raw({cp}::error::ErrorKind::MissingSubcommand, \"missing subcommand\")); }}; match __sub_name {{ {} }} }} fn update_from_arg_matches(&mut self, __matches: &{cp}::ArgMatches) -> core::result::Result<(), {cp}::Error> {{ *self = <Self as {cp}::FromArgMatches>::from_arg_matches(__matches)?; core::result::Result::Ok(()) }} }}\n",
        match_arms.join(", ")
    ));
}

fn emit_clap_parser_struct(out: &mut String, name: &str, generics: &GenericSpec, container_attrs: &[String]) {
    let cc = parse_clap_container(container_attrs);
    let cp = &cc.crate_path;
    let target = self_ty_str(name, generics);
    let cmd_name = cc.name.unwrap_or_else(|| RenameRule::KebabCase.apply_to_variant(name));
    let mut build = format!("let mut __cmd = {cp}::Command::new({}); ", string_literal(&cmd_name));
    if let Some(about) = &cc.about {
        build.push_str(&format!("__cmd = __cmd.about({}); ", string_literal(about)));
    }
    if let Some(ver) = &cc.version {
        build.push_str(&format!("__cmd = __cmd.version({}); ", string_literal(ver)));
    }
    build.push_str(&format!("<Self as {cp}::Args>::augment_args(__cmd)"));
    let p_hdr = build_impl_header(generics, &[], &format!("{cp}::Parser"), &target, &[]);
    out.push_str(&format!("{p_hdr} {{}}\n"));
    let cf_hdr = build_impl_header(generics, &[], &format!("{cp}::CommandFactory"), &target, &[]);
    out.push_str(&format!(
        "{cf_hdr} {{ fn command() -> {cp}::Command {{ {build} }} fn command_for_update() -> {cp}::Command {{ <Self as {cp}::CommandFactory>::command() }} }}\n"
    ));
}

fn emit_clap_parser_enum(out: &mut String, name: &str, generics: &GenericSpec, container_attrs: &[String]) {
    let cc = parse_clap_container(container_attrs);
    let cp = &cc.crate_path;
    let target = self_ty_str(name, generics);
    let cmd_name = cc.name.unwrap_or_else(|| RenameRule::KebabCase.apply_to_variant(name));
    let mut build = format!("let mut __cmd = {cp}::Command::new({}); ", string_literal(&cmd_name));
    if let Some(about) = &cc.about {
        build.push_str(&format!("__cmd = __cmd.about({}); ", string_literal(about)));
    }
    if let Some(ver) = &cc.version {
        build.push_str(&format!("__cmd = __cmd.version({}); ", string_literal(ver)));
    }
    build.push_str(&format!(
        "<Self as {cp}::Subcommand>::augment_subcommands(__cmd).subcommand_required(true)"
    ));
    let p_hdr = build_impl_header(generics, &[], &format!("{cp}::Parser"), &target, &[]);
    out.push_str(&format!("{p_hdr} {{}}\n"));
    let cf_hdr = build_impl_header(generics, &[], &format!("{cp}::CommandFactory"), &target, &[]);
    out.push_str(&format!(
        "{cf_hdr} {{ fn command() -> {cp}::Command {{ {build} }} fn command_for_update() -> {cp}::Command {{ <Self as {cp}::CommandFactory>::command() }} }}\n"
    ));
}

fn build_inherent_impl_header(generics: &GenericSpec, target_ty: &str, extra_preds: &[String]) -> String {
    let (_, _, mut preds) = generic_parts(generics);
    preds.extend(extra_preds.iter().cloned());
    let gen_str = if generics.raw_params.is_empty() {
        String::new()
    } else {
        format!("<{}>", generics.raw_params.join(", "))
    };
    if preds.is_empty() {
        format!("impl{gen_str} {target_ty}")
    } else {
        format!("impl{gen_str} {target_ty} where {}", preds.join(", "))
    }
}

fn emit_derive_more_constructor_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let target = self_ty_str(name, generics);
    let hdr = build_inherent_impl_header(generics, &target, &[]);
    match detail {
        FieldsDetail::Unit => {
            out.push_str(&format!("{hdr} {{ pub const fn new() -> Self {{ Self }} }}\n"));
        }
        FieldsDetail::Tuple(fs) => {
            let params: Vec<String> = fs.iter().enumerate().map(|(i, f)| format!("__f{i}: {}", f.ty)).collect();
            let args: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
            out.push_str(&format!(
                "{hdr} {{ pub fn new({}) -> Self {{ Self({}) }} }}\n",
                params.join(", "),
                args.join(", ")
            ));
        }
        FieldsDetail::Named(fs) => {
            let params: Vec<String> = fs
                .iter()
                .map(|f| format!("{}: {}", f.name.as_deref().unwrap_or("_"), f.ty))
                .collect();
            let args: Vec<String> = fs.iter().map(|f| f.name.as_deref().unwrap_or("_").to_string()).collect();
            out.push_str(&format!(
                "{hdr} {{ pub fn new({}) -> Self {{ Self {{ {} }} }} }}\n",
                params.join(", "),
                args.join(", ")
            ));
        }
    }
}

fn emit_derive_more_try_into_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let Some((idx, field)) = select_single_field(detail, &["try_into"]) else {
        return;
    };
    let target = self_ty_str(name, generics);
    let acc = field_access_expr(detail, idx);
    let hdr = build_impl_header(generics, &[], &format!("core::convert::TryInto<{}>", field.ty), &target, &[]);
    out.push_str(&format!(
        "{hdr} {{ type Error = core::convert::Infallible; fn try_into(self) -> core::result::Result<{}, Self::Error> {{ core::result::Result::Ok(self.{acc}) }} }}\n",
        field.ty
    ));
}

fn emit_derive_more_from_str_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let target = self_ty_str(name, generics);
    match detail {
        FieldsDetail::Tuple(fs) if fs.len() == 1 => {
            let ty = &fs[0].ty;
            let preds = vec![format!("{ty}: core::str::FromStr")];
            let hdr = build_impl_header(generics, &[], "core::str::FromStr", &target, &preds);
            out.push_str(&format!(
                "{hdr} {{ type Err = <{ty} as core::str::FromStr>::Err; fn from_str(__s: &str) -> core::result::Result<Self, Self::Err> {{ core::result::Result::Ok(Self(<{ty} as core::str::FromStr>::from_str(__s)?)) }} }}\n"
            ));
        }
        FieldsDetail::Named(fs) if fs.len() == 1 => {
            let fnm = fs[0].name.as_deref().unwrap_or("_");
            let ty = &fs[0].ty;
            let preds = vec![format!("{ty}: core::str::FromStr")];
            let hdr = build_impl_header(generics, &[], "core::str::FromStr", &target, &preds);
            out.push_str(&format!(
                "{hdr} {{ type Err = <{ty} as core::str::FromStr>::Err; fn from_str(__s: &str) -> core::result::Result<Self, Self::Err> {{ core::result::Result::Ok(Self {{ {fnm}: <{ty} as core::str::FromStr>::from_str(__s)? }}) }} }}\n"
            ));
        }
        _ => {}
    }
}

fn emit_derive_more_into_iter_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let Some((idx, field)) = select_single_field(detail, &["into_iterator"]) else {
        return;
    };
    let target = self_ty_str(name, generics);
    let acc = field_access_expr(detail, idx);
    let modes = [("owned", "", ""), ("ref", "&'__iter ", "&"), ("ref_mut", "&'__iter mut ", "&mut ")];
    let selected = |mode| has_attr_flag(&field.attrs, "into_iterator", mode);
    let explicit = modes.iter().any(|&(mode, _, _)| selected(mode));
    for (mode, reference, borrow) in modes {
        if !selected(mode) && (explicit || mode != "owned") {
            continue;
        }
        let mut params = generics.clone();
        if !reference.is_empty() {
            params.raw_params.insert(0, "'__iter".to_string());
        }
        let ty = format!("{reference}{}", field.ty);
        let preds = [format!("{ty}: core::iter::IntoIterator")];
        let hdr = build_impl_header(&params, &[], "core::iter::IntoIterator", &format!("{reference}{target}"), &preds);
        out.push_str(&format!(
            "{hdr} {{ type Item = <{ty} as core::iter::IntoIterator>::Item; type IntoIter = <{ty} as core::iter::IntoIterator>::IntoIter; fn into_iter(self) -> Self::IntoIter {{ core::iter::IntoIterator::into_iter({borrow}self.{acc}) }} }}\n"
        ));
    }
}

fn emit_derive_more_fmt_struct(out: &mut String, trait_name: &str, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let Some((idx, _field)) = select_single_field(detail, &[]) else {
        return;
    };
    let spec = match trait_name {
        "LowerHex" => "{:x}",
        "UpperHex" => "{:X}",
        "Binary" => "{:b}",
        "Octal" => "{:o}",
        "LowerExp" => "{:e}",
        "UpperExp" => "{:E}",
        "Pointer" => "{:p}",
        _ => "{}",
    };
    let target = self_ty_str(name, generics);
    let acc = field_access_expr(detail, idx);
    let preds: Vec<String> = generics
        .type_params
        .iter()
        .map(|tp| format!("{tp}: core::fmt::{trait_name}"))
        .collect();
    let hdr = build_impl_header(generics, &[], &format!("core::fmt::{trait_name}"), &target, &preds);
    out.push_str(&format!(
        "{hdr} {{ fn fmt(&self, __fmt: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ __nr_write(__fmt, \"{spec}\", &self.{acc}) }} }}\n"
    ));
}

fn binop_method_name(trait_name: &str) -> &'static str {
    match trait_name {
        "Add" => "add",
        "Sub" => "sub",
        "Mul" => "mul",
        "Div" => "div",
        "Rem" => "rem",
        "BitAnd" => "bitand",
        "BitOr" => "bitor",
        "BitXor" => "bitxor",
        "Shl" => "shl",
        "Shr" => "shr",
        "AddAssign" => "add_assign",
        "SubAssign" => "sub_assign",
        "MulAssign" => "mul_assign",
        "DivAssign" => "div_assign",
        "RemAssign" => "rem_assign",
        "BitAndAssign" => "bitand_assign",
        "BitOrAssign" => "bitor_assign",
        "BitXorAssign" => "bitxor_assign",
        "ShlAssign" => "shl_assign",
        "ShrAssign" => "shr_assign",
        "Neg" => "neg",
        "Not" => "not",
        _ => "",
    }
}

fn emit_derive_more_binop_struct(out: &mut String, trait_name: &str, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let method = binop_method_name(trait_name);
    let target = self_ty_str(name, generics);
    let preds: Vec<String> = generics
        .type_params
        .iter()
        .map(|tp| format!("{tp}: core::ops::{trait_name}<Output = {tp}>"))
        .collect();
    let hdr = build_impl_header(generics, &[], &format!("core::ops::{trait_name}"), &target, &preds);
    let body = match detail {
        FieldsDetail::Unit => "Self".to_string(),
        FieldsDetail::Tuple(fs) => {
            let parts: Vec<String> = (0..fs.len())
                .map(|i| format!("core::ops::{trait_name}::{method}(self.{i}, __rhs.{i})"))
                .collect();
            format!("Self({})", parts.join(", "))
        }
        FieldsDetail::Named(fs) => {
            let parts: Vec<String> = fs
                .iter()
                .map(|f| {
                    let fnm = f.name.as_deref().unwrap_or("_");
                    format!("{fnm}: core::ops::{trait_name}::{method}(self.{fnm}, __rhs.{fnm})")
                })
                .collect();
            format!("Self {{ {} }}", parts.join(", "))
        }
    };
    out.push_str(&format!(
        "{hdr} {{ type Output = Self; fn {method}(self, __rhs: Self) -> Self {{ {body} }} }}\n"
    ));
}

fn emit_derive_more_assignop_struct(out: &mut String, trait_name: &str, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let method = binop_method_name(trait_name);
    let target = self_ty_str(name, generics);
    let preds: Vec<String> = generics
        .type_params
        .iter()
        .map(|tp| format!("{tp}: core::ops::{trait_name}"))
        .collect();
    let hdr = build_impl_header(generics, &[], &format!("core::ops::{trait_name}"), &target, &preds);
    let mut stmts = String::new();
    for (i, _) in detail_fields(detail).iter().enumerate() {
        let acc = field_access_expr(detail, i);
        stmts.push_str(&format!("core::ops::{trait_name}::{method}(&mut self.{acc}, __rhs.{acc}); "));
    }
    out.push_str(&format!("{hdr} {{ fn {method}(&mut self, __rhs: Self) {{ {stmts}}} }}\n"));
}

fn emit_derive_more_mulop_struct(
    out: &mut String,
    trait_name: &str,
    name: &str,
    generics: &GenericSpec,
    detail: &FieldsDetail,
    container_attrs: &[String],
) {
    let attr_key = trait_name.to_ascii_lowercase();
    if has_attr_flag(container_attrs, &attr_key, "forward") {
        emit_derive_more_binop_struct(out, trait_name, name, generics, detail);
        return;
    }
    let method = binop_method_name(trait_name);
    let target = self_ty_str(name, generics);
    let fs = detail_fields(detail);
    if fs.is_empty() {
        return;
    }
    let mut preds: Vec<String> = Vec::new();
    if fs.len() > 1 {
        preds.push("__Rhs: core::marker::Copy".to_string());
    }
    for f in fs {
        preds.push(format!("{}: core::ops::{trait_name}<__Rhs, Output = {}>", f.ty, f.ty));
    }
    let hdr = build_impl_header(generics, &["__Rhs"], &format!("core::ops::{trait_name}<__Rhs>"), &target, &preds);
    let body = match detail {
        FieldsDetail::Unit => "Self".to_string(),
        FieldsDetail::Tuple(tfs) => {
            let parts: Vec<String> = (0..tfs.len())
                .map(|i| format!("core::ops::{trait_name}::{method}(self.{i}, __rhs)"))
                .collect();
            format!("Self({})", parts.join(", "))
        }
        FieldsDetail::Named(nfs) => {
            let parts: Vec<String> = nfs
                .iter()
                .map(|f| {
                    let fnm = f.name.as_deref().unwrap_or("_");
                    format!("{fnm}: core::ops::{trait_name}::{method}(self.{fnm}, __rhs)")
                })
                .collect();
            format!("Self {{ {} }}", parts.join(", "))
        }
    };
    out.push_str(&format!(
        "{hdr} {{ type Output = Self; fn {method}(self, __rhs: __Rhs) -> Self {{ {body} }} }}\n"
    ));
}

fn emit_derive_more_mulassign_struct(
    out: &mut String,
    trait_name: &str,
    name: &str,
    generics: &GenericSpec,
    detail: &FieldsDetail,
    container_attrs: &[String],
) {
    let attr_key = RenameRule::SnakeCase.apply_to_variant(trait_name);
    if has_attr_flag(container_attrs, &attr_key, "forward") {
        emit_derive_more_assignop_struct(out, trait_name, name, generics, detail);
        return;
    }
    let method = binop_method_name(trait_name);
    let target = self_ty_str(name, generics);
    let fs = detail_fields(detail);
    if fs.is_empty() {
        return;
    }
    let mut preds: Vec<String> = Vec::new();
    if fs.len() > 1 {
        preds.push("__Rhs: core::marker::Copy".to_string());
    }
    for f in fs {
        preds.push(format!("{}: core::ops::{trait_name}<__Rhs>", f.ty));
    }
    let hdr = build_impl_header(generics, &["__Rhs"], &format!("core::ops::{trait_name}<__Rhs>"), &target, &preds);
    let mut stmts = String::new();
    for (i, _) in fs.iter().enumerate() {
        let acc = field_access_expr(detail, i);
        stmts.push_str(&format!("core::ops::{trait_name}::{method}(&mut self.{acc}, __rhs); "));
    }
    out.push_str(&format!("{hdr} {{ fn {method}(&mut self, __rhs: __Rhs) {{ {stmts}}} }}\n"));
}

fn emit_derive_more_unary_struct(out: &mut String, trait_name: &str, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let method = binop_method_name(trait_name);
    let target = self_ty_str(name, generics);
    let preds: Vec<String> = generics
        .type_params
        .iter()
        .map(|tp| format!("{tp}: core::ops::{trait_name}<Output = {tp}>"))
        .collect();
    let hdr = build_impl_header(generics, &[], &format!("core::ops::{trait_name}"), &target, &preds);
    let body = match detail {
        FieldsDetail::Unit => "Self".to_string(),
        FieldsDetail::Tuple(fs) => {
            let parts: Vec<String> = (0..fs.len())
                .map(|i| format!("core::ops::{trait_name}::{method}(self.{i})"))
                .collect();
            format!("Self({})", parts.join(", "))
        }
        FieldsDetail::Named(fs) => {
            let parts: Vec<String> = fs
                .iter()
                .map(|f| {
                    let fnm = f.name.as_deref().unwrap_or("_");
                    format!("{fnm}: core::ops::{trait_name}::{method}(self.{fnm})")
                })
                .collect();
            format!("Self {{ {} }}", parts.join(", "))
        }
    };
    out.push_str(&format!("{hdr} {{ type Output = Self; fn {method}(self) -> Self {{ {body} }} }}\n"));
}

fn emit_derive_more_unary_enum(out: &mut String, trait_name: &str, name: &str, generics: &GenericSpec, variants: &[VariantSpec]) {
    let method = binop_method_name(trait_name);
    let target = self_ty_str(name, generics);
    let preds: Vec<String> = generics
        .type_params
        .iter()
        .map(|tp| format!("{tp}: core::ops::{trait_name}<Output = {tp}>"))
        .collect();
    let hdr = build_impl_header(generics, &[], &format!("core::ops::{trait_name}"), &target, &preds);
    let mut arms = Vec::new();
    for v in variants {
        match &v.detail {
            FieldsDetail::Unit => arms.push(format!("Self::{} => Self::{}", v.name, v.name)),
            FieldsDetail::Tuple(fs) => {
                let ps: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                let rs: Vec<String> = (0..fs.len())
                    .map(|i| format!("core::ops::{trait_name}::{method}(__f{i})"))
                    .collect();
                arms.push(format!(
                    "Self::{}({}) => Self::{}({})",
                    v.name,
                    ps.join(", "),
                    v.name,
                    rs.join(", ")
                ));
            }
            FieldsDetail::Named(fs) => {
                let ps: Vec<String> = fs
                    .iter()
                    .map(|f| {
                        let fnm = f.name.as_deref().unwrap_or("_");
                        format!("{fnm}: __f_{}", clean_ident(fnm))
                    })
                    .collect();
                let rs: Vec<String> = fs
                    .iter()
                    .map(|f| {
                        let fnm = f.name.as_deref().unwrap_or("_");
                        format!("{fnm}: core::ops::{trait_name}::{method}(__f_{})", clean_ident(fnm))
                    })
                    .collect();
                arms.push(format!(
                    "Self::{} {{ {} }} => Self::{} {{ {} }}",
                    v.name,
                    ps.join(", "),
                    v.name,
                    rs.join(", ")
                ));
            }
        }
    }
    out.push_str(&format!(
        "{hdr} {{ type Output = Self; fn {method}(self) -> Self {{ match self {{ {} }} }} }}\n",
        arms.join(", ")
    ));
}

fn emit_derive_more_is_variant_enum(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec]) {
    let target = self_ty_str(name, generics);
    let hdr = build_inherent_impl_header(generics, &target, &[]);
    let mut methods = String::new();
    for v in variants {
        if has_attr_flag(&v.attrs, "is_variant", "ignore") || has_attr_flag(&v.attrs, "is_variant", "skip") {
            continue;
        }
        let snake = RenameRule::SnakeCase.apply_to_variant(&v.name);
        let pat = variant_ignore_pat(v);
        methods.push_str(&format!(
            "pub fn is_{snake}(&self) -> bool {{ match self {{ {pat} => true, _ => false }} }} "
        ));
    }
    if !methods.is_empty() {
        out.push_str(&format!("{hdr} {{ {methods}}}\n"));
    }
}

fn emit_derive_more_unwrap_enum(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec]) {
    let target = self_ty_str(name, generics);
    let hdr = build_inherent_impl_header(generics, &target, &[]);
    let mut methods = String::new();
    for v in variants {
        if has_attr_flag(&v.attrs, "unwrap", "ignore") || has_attr_flag(&v.attrs, "unwrap", "skip") {
            continue;
        }
        let snake = RenameRule::SnakeCase.apply_to_variant(&v.name);
        let (ret_ty, pat, val) = match &v.detail {
            FieldsDetail::Unit => ("()".to_string(), format!("Self::{}", v.name), "()".to_string()),
            FieldsDetail::Tuple(fs) if fs.len() == 1 => (fs[0].ty.clone(), format!("Self::{}(__f0)", v.name), "__f0".to_string()),
            FieldsDetail::Tuple(fs) => {
                let tys: Vec<&str> = fs.iter().map(|f| f.ty.as_str()).collect();
                let ps: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                (
                    format!("({})", tys.join(", ")),
                    format!("Self::{}({})", v.name, ps.join(", ")),
                    format!("({})", ps.join(", ")),
                )
            }
            FieldsDetail::Named(fs) if fs.len() == 1 => {
                let fnm = fs[0].name.as_deref().unwrap_or("_");
                (fs[0].ty.clone(), format!("Self::{} {{ {fnm}: __f0 }}", v.name), "__f0".to_string())
            }
            FieldsDetail::Named(fs) => {
                let tys: Vec<&str> = fs.iter().map(|f| f.ty.as_str()).collect();
                let ps: Vec<String> = fs
                    .iter()
                    .enumerate()
                    .map(|(i, f)| format!("{}: __f{i}", f.name.as_deref().unwrap_or("_")))
                    .collect();
                let vs: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                (
                    format!("({})", tys.join(", ")),
                    format!("Self::{} {{ {} }}", v.name, ps.join(", ")),
                    format!("({})", vs.join(", ")),
                )
            }
        };
        let fallback = if variants.len() > 1 {
            format!(", _ => __nr_panic(\"called unwrap_{snake} on non-{} variant\")", v.name)
        } else {
            String::new()
        };
        methods.push_str(&format!(
            "pub fn unwrap_{snake}(self) -> {ret_ty} {{ match self {{ {pat} => {val}{fallback} }} }} "
        ));
    }
    if !methods.is_empty() {
        out.push_str(&format!("{hdr} {{ {methods}}}\n"));
    }
}

fn emit_derive_more_try_unwrap_enum(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec]) {
    let target = self_ty_str(name, generics);
    let hdr = build_inherent_impl_header(generics, &target, &[]);
    let mut methods = String::new();
    for v in variants {
        if has_attr_flag(&v.attrs, "try_unwrap", "ignore") || has_attr_flag(&v.attrs, "try_unwrap", "skip") {
            continue;
        }
        let snake = RenameRule::SnakeCase.apply_to_variant(&v.name);
        let (ret_ty, pat, val) = match &v.detail {
            FieldsDetail::Unit => ("()".to_string(), format!("Self::{}", v.name), "()".to_string()),
            FieldsDetail::Tuple(fs) if fs.len() == 1 => (fs[0].ty.clone(), format!("Self::{}(__f0)", v.name), "__f0".to_string()),
            FieldsDetail::Tuple(fs) => {
                let tys: Vec<&str> = fs.iter().map(|f| f.ty.as_str()).collect();
                let ps: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                (
                    format!("({})", tys.join(", ")),
                    format!("Self::{}({})", v.name, ps.join(", ")),
                    format!("({})", ps.join(", ")),
                )
            }
            FieldsDetail::Named(fs) if fs.len() == 1 => {
                let fnm = fs[0].name.as_deref().unwrap_or("_");
                (fs[0].ty.clone(), format!("Self::{} {{ {fnm}: __f0 }}", v.name), "__f0".to_string())
            }
            FieldsDetail::Named(fs) => {
                let tys: Vec<&str> = fs.iter().map(|f| f.ty.as_str()).collect();
                let ps: Vec<String> = fs
                    .iter()
                    .enumerate()
                    .map(|(i, f)| format!("{}: __f{i}", f.name.as_deref().unwrap_or("_")))
                    .collect();
                let vs: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                (
                    format!("({})", tys.join(", ")),
                    format!("Self::{} {{ {} }}", v.name, ps.join(", ")),
                    format!("({})", vs.join(", ")),
                )
            }
        };
        let fallback = if variants.len() > 1 {
            ", __other => core::result::Result::Err(__other)"
        } else {
            ""
        };
        methods.push_str(&format!(
            "pub fn try_unwrap_{snake}(self) -> core::result::Result<{ret_ty}, Self> {{ match self {{ {pat} => core::result::Result::Ok({val}){fallback} }} }} "
        ));
    }
    if !methods.is_empty() {
        out.push_str(&format!("{hdr} {{ {methods}}}\n"));
    }
}

fn emit_strum_enum_count(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let sc = parse_strum_container(container_attrs);
    let sp = &sc.crate_path;
    let hdr = build_impl_header(generics, &[], &format!("{sp}::EnumCount"), &self_ty_str(name, generics), &[]);
    out.push_str(&format!("{hdr} {{ const COUNT: usize = {}usize; }}\n", variants.len()));
}

fn emit_strum_variant_names(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let sc = parse_strum_container(container_attrs);
    let sp = &sc.crate_path;
    let hdr = build_impl_header(generics, &[], &format!("{sp}::VariantNames"), &self_ty_str(name, generics), &[]);
    let mut names = Vec::new();
    for v in variants {
        let sv = parse_strum_variant(v, &sc);
        if !sv.disabled {
            names.push(string_literal(&sv.display_str));
        }
    }
    out.push_str(&format!(
        "{hdr} {{ const VARIANTS: &'static [&'static str] = &[{}]; }}\n",
        names.join(", ")
    ));
}

fn emit_strum_variant_array(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let sc = parse_strum_container(container_attrs);
    let sp = &sc.crate_path;
    let hdr = build_impl_header(generics, &[], &format!("{sp}::VariantArray"), &self_ty_str(name, generics), &[]);
    let mut items = Vec::new();
    for v in variants {
        let sv = parse_strum_variant(v, &sc);
        if !sv.disabled && matches!(v.fields, FieldsShape::Unit) {
            items.push(format!("Self::{}", v.name));
        }
    }
    out.push_str(&format!("{hdr} {{ const VARIANTS: &'static [Self] = &[{}]; }}\n", items.join(", ")));
}

fn find_enum_repr_ty(container_attrs: &[String]) -> &'static str {
    for attr in container_attrs {
        let Some(inner) = attr_paren_inner(attr, "repr") else {
            continue;
        };
        for item in split_attr_items(inner) {
            match item.trim() {
                "u8" => return "u8",
                "u16" => return "u16",
                "u32" => return "u32",
                "u64" => return "u64",
                "u128" => return "u128",
                "usize" => return "usize",
                "i8" => return "i8",
                "i16" => return "i16",
                "i32" => return "i32",
                "i64" => return "i64",
                "i128" => return "i128",
                "isize" => return "isize",
                _ => {}
            }
        }
    }
    "usize"
}

fn emit_strum_from_repr(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let repr_ty = find_enum_repr_ty(container_attrs);
    let target = self_ty_str(name, generics);
    let hdr = build_inherent_impl_header(generics, &target, &[]);
    let all_unit = variants.iter().all(|v| matches!(v.fields, FieldsShape::Unit));
    let fn_kw = if all_unit { "pub const fn" } else { "pub fn" };
    let mut arms = Vec::new();
    let mut next_disc: i128 = 0;
    for v in variants {
        let disc = v.discriminant.unwrap_or(next_disc);
        next_disc = disc.wrapping_add(1);
        let ctor = variant_default_ctor(v);
        arms.push(format!("{disc} => core::option::Option::Some({ctor})"));
    }
    arms.push("_ => core::option::Option::None".to_string());
    out.push_str(&format!(
        "{hdr} {{ {fn_kw} from_repr(__disc: {repr_ty}) -> core::option::Option<Self> {{ match __disc {{ {} }} }} }}\n",
        arms.join(", ")
    ));
}

fn parse_strum_props(attrs: &[String]) -> Vec<(String, String)> {
    let mut props = Vec::new();
    for attr in attrs {
        let Some(inner) = attr_paren_inner(attr, "strum") else {
            continue;
        };
        for item in split_attr_items(inner) {
            if let Some(pinner) = attr_paren_inner(item, "props") {
                for kv in split_attr_items(pinner) {
                    if let Some((k, v)) = parse_kv_str(kv) {
                        props.push((k.to_string(), v));
                    }
                }
            }
        }
    }
    props
}

fn emit_strum_enum_property(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    let sc = parse_strum_container(container_attrs);
    let sp = &sc.crate_path;
    let hdr = build_impl_header(generics, &[], &format!("{sp}::EnumProperty"), &self_ty_str(name, generics), &[]);
    let mut str_arms = Vec::new();
    let mut int_arms = Vec::new();
    let mut bool_arms = Vec::new();
    for v in variants {
        let pat = variant_ignore_pat(v);
        let props = parse_strum_props(&v.attrs);
        let mut s_inner = Vec::new();
        let mut i_inner = Vec::new();
        let mut b_inner = Vec::new();
        for (k, val) in &props {
            s_inner.push(format!(
                "{} => core::option::Option::Some({})",
                string_literal(k),
                string_literal(val)
            ));
            if let Ok(n) = val.parse::<i64>() {
                i_inner.push(format!("{} => core::option::Option::Some({n}i64)", string_literal(k)));
            }
            if val == "true" || val == "false" {
                b_inner.push(format!("{} => core::option::Option::Some({val})", string_literal(k)));
            }
        }
        if s_inner.is_empty() {
            str_arms.push(format!("{pat} => core::option::Option::None"));
        } else {
            s_inner.push("_ => core::option::Option::None".to_string());
            str_arms.push(format!("{pat} => match __prop {{ {} }}", s_inner.join(", ")));
        }
        if i_inner.is_empty() {
            int_arms.push(format!("{pat} => core::option::Option::None"));
        } else {
            i_inner.push("_ => core::option::Option::None".to_string());
            int_arms.push(format!("{pat} => match __prop {{ {} }}", i_inner.join(", ")));
        }
        if b_inner.is_empty() {
            bool_arms.push(format!("{pat} => core::option::Option::None"));
        } else {
            b_inner.push("_ => core::option::Option::None".to_string());
            bool_arms.push(format!("{pat} => match __prop {{ {} }}", b_inner.join(", ")));
        }
    }
    let s_body = if str_arms.is_empty() {
        "match *self {}".to_string()
    } else {
        format!("match self {{ {} }}", str_arms.join(", "))
    };
    let i_body = if int_arms.is_empty() {
        "match *self {}".to_string()
    } else {
        format!("match self {{ {} }}", int_arms.join(", "))
    };
    let b_body = if bool_arms.is_empty() {
        "match *self {}".to_string()
    } else {
        format!("match self {{ {} }}", bool_arms.join(", "))
    };
    out.push_str(&format!(
        "{hdr} {{ fn get_str(&self, __prop: &str) -> core::option::Option<&'static str> {{ {s_body} }} fn get_int(&self, __prop: &str) -> core::option::Option<i64> {{ {i_body} }} fn get_bool(&self, __prop: &str) -> core::option::Option<bool> {{ {b_body} }} }}\n"
    ));
}

fn emit_strum_enum_is(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec]) {
    let target = self_ty_str(name, generics);
    let hdr = build_inherent_impl_header(generics, &target, &[]);
    let mut methods = String::new();
    for v in variants {
        let snake = RenameRule::SnakeCase.apply_to_variant(&v.name);
        let pat = variant_ignore_pat(v);
        methods.push_str(&format!(
            "pub const fn is_{snake}(&self) -> bool {{ match self {{ {pat} => true, _ => false }} }} "
        ));
    }
    if !methods.is_empty() {
        out.push_str(&format!("{hdr} {{ {methods}}}\n"));
    }
}

fn parse_crate_attr(attrs: &[String], attr_name: &str, default_crate: &str) -> String {
    find_attr_kv(attrs, attr_name, "crate").unwrap_or_else(|| default_crate.to_string())
}

fn emit_bytemuck_marker(out: &mut String, trait_name: &str, name: &str, generics: &GenericSpec, container_attrs: &[String]) {
    let bc = parse_crate_attr(container_attrs, "bytemuck", "bytemuck");
    let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {bc}::{trait_name}")).collect();
    let hdr = build_impl_header(generics, &[], &format!("{bc}::{trait_name}"), &self_ty_str(name, generics), &preds);
    out.push_str(&format!("unsafe {hdr} {{}}\n"));
}

fn emit_bytemuck_transparent_wrapper(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    detail: &FieldsDetail,
    container_attrs: &[String],
) {
    let bc = parse_crate_attr(container_attrs, "bytemuck", "bytemuck");
    let explicit = container_attrs
        .iter()
        .find_map(|a| attr_paren_inner(a, "transparent").map(|s| s.trim().to_string()));
    let inner_ty = explicit.or_else(|| {
        let fs = detail_fields(detail);
        if fs.len() == 1 {
            Some(fs[0].ty.clone())
        } else {
            fs.iter()
                .find(|f| !f.ty.contains("PhantomData") && f.ty.trim() != "()")
                .map(|f| f.ty.clone())
        }
    });
    let Some(inner) = inner_ty else {
        return;
    };
    let hdr = build_impl_header(
        generics,
        &[],
        &format!("{bc}::TransparentWrapper<{inner}>"),
        &self_ty_str(name, generics),
        &[],
    );
    out.push_str(&format!("unsafe {hdr} {{}}\n"));
}

fn emit_zerocopy_trait(
    out: &mut String,
    trait_name: &str,
    name: &str,
    generics: &GenericSpec,
    container_attrs: &[String],
    zc_try_emitted: &mut bool,
    zc_zeros_emitted: &mut bool,
) {
    let zc = parse_crate_attr(container_attrs, "zerocopy", "zerocopy");
    let target = self_ty_str(name, generics);
    let emit_try = |out: &mut String| {
        let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {zc}::TryFromBytes")).collect();
        let hdr = build_impl_header(generics, &[], &format!("{zc}::TryFromBytes"), &target, &preds);
        out.push_str(&format!(
            "unsafe {hdr} {{ fn only_derive_is_allowed_to_implement_this_trait() where Self: core::marker::Sized {{}} fn is_safe<__A: {zc}::invariant::Alignment>(_candidate: {zc}::Maybe<'_, Self, __A>) -> bool {{ true }} }}\n"
        ));
    };
    let emit_zeros = |out: &mut String| {
        let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {zc}::FromZeros")).collect();
        let hdr = build_impl_header(generics, &[], &format!("{zc}::FromZeros"), &target, &preds);
        out.push_str(&format!(
            "unsafe {hdr} {{ fn only_derive_is_allowed_to_implement_this_trait() where Self: core::marker::Sized {{}} }}\n"
        ));
    };
    match trait_name {
        "TryFromBytes" => {
            if !*zc_try_emitted {
                *zc_try_emitted = true;
                emit_try(out);
            }
        }
        "FromZeros" => {
            if !*zc_try_emitted {
                *zc_try_emitted = true;
                emit_try(out);
            }
            if !*zc_zeros_emitted {
                *zc_zeros_emitted = true;
                emit_zeros(out);
            }
        }
        "FromBytes" => {
            if !*zc_try_emitted {
                *zc_try_emitted = true;
                emit_try(out);
            }
            if !*zc_zeros_emitted {
                *zc_zeros_emitted = true;
                emit_zeros(out);
            }
            let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {zc}::FromBytes")).collect();
            let hdr = build_impl_header(generics, &[], &format!("{zc}::FromBytes"), &target, &preds);
            out.push_str(&format!(
                "unsafe {hdr} {{ fn only_derive_is_allowed_to_implement_this_trait() where Self: core::marker::Sized {{}} }}\n"
            ));
        }
        "IntoBytes" | "AsBytes" | "Immutable" | "Unaligned" => {
            let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {zc}::{trait_name}")).collect();
            let hdr = build_impl_header(generics, &[], &format!("{zc}::{trait_name}"), &target, &preds);
            out.push_str(&format!(
                "unsafe {hdr} {{ fn only_derive_is_allowed_to_implement_this_trait() where Self: core::marker::Sized {{}} }}\n"
            ));
        }
        "KnownLayout" => {
            let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {zc}::KnownLayout")).collect();
            let hdr = build_impl_header(generics, &[], &format!("{zc}::KnownLayout"), &target, &preds);
            out.push_str(&format!(
                "unsafe {hdr} {{ fn only_derive_is_allowed_to_implement_this_trait() where Self: core::marker::Sized {{}} type PointerMetadata = (); type MaybeUninit = core::mem::MaybeUninit<Self>; const LAYOUT: {zc}::DstLayout = {zc}::DstLayout::for_type::<Self>(); fn raw_from_ptr_len(__bytes: core::ptr::NonNull<u8>, _meta: ()) -> core::ptr::NonNull<Self> {{ __bytes.cast::<Self>() }} fn pointer_to_metadata(_ptr: *mut Self) -> () {{}} }}\n"
            ));
        }
        _ => {}
    }
}

fn zeroize_bounds(generics: &GenericSpec, container_attrs: &[String], zc: &str) -> Vec<String> {
    if let Some(custom) = find_attr_kv(container_attrs, "zeroize", "bound") {
        let trimmed = custom.trim();
        if trimmed.is_empty() {
            return Vec::new();
        }
        return vec![trimmed.to_string()];
    }
    generics.type_params.iter().map(|tp| format!("{tp}: {zc}::Zeroize")).collect()
}

fn emit_zeroize_struct(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    detail: &FieldsDetail,
    container_attrs: &[String],
    has_zeroize_on_drop: bool,
) {
    let zc = parse_crate_attr(container_attrs, "zeroize", "zeroize");
    let target = self_ty_str(name, generics);
    let preds = zeroize_bounds(generics, container_attrs, &zc);
    let hdr = build_impl_header(generics, &[], &format!("{zc}::Zeroize"), &target, &preds);
    let mut body = String::new();
    for (i, f) in detail_fields(detail).iter().enumerate() {
        if has_attr_flag(&f.attrs, "zeroize", "skip") {
            continue;
        }
        let acc = field_access_expr(detail, i);
        body.push_str(&format!("{zc}::Zeroize::zeroize(&mut self.{acc}); "));
    }
    out.push_str(&format!("{hdr} {{ fn zeroize(&mut self) {{ {body}}} }}\n"));
    if has_attr_flag(container_attrs, "zeroize", "drop") && !has_zeroize_on_drop {
        let dhdr = build_impl_header(generics, &[], "core::ops::Drop", &target, &preds);
        out.push_str(&format!("{dhdr} {{ fn drop(&mut self) {{ {zc}::Zeroize::zeroize(self); }} }}\n"));
    }
}

fn emit_zeroize_on_drop_struct(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    detail: &FieldsDetail,
    container_attrs: &[String],
    has_zeroize: bool,
) {
    let zc = parse_crate_attr(container_attrs, "zeroize", "zeroize");
    let target = self_ty_str(name, generics);
    let preds = zeroize_bounds(generics, container_attrs, &zc);
    let mhdr = build_impl_header(generics, &[], &format!("{zc}::ZeroizeOnDrop"), &target, &preds);
    out.push_str(&format!("{mhdr} {{}}\n"));
    let dhdr = build_impl_header(generics, &[], "core::ops::Drop", &target, &preds);
    if has_zeroize {
        out.push_str(&format!("{dhdr} {{ fn drop(&mut self) {{ {zc}::Zeroize::zeroize(self); }} }}\n"));
    } else {
        let mut body = String::new();
        for (i, f) in detail_fields(detail).iter().enumerate() {
            if has_attr_flag(&f.attrs, "zeroize", "skip") {
                continue;
            }
            let acc = field_access_expr(detail, i);
            body.push_str(&format!("{zc}::Zeroize::zeroize(&mut self.{acc}); "));
        }
        out.push_str(&format!("{dhdr} {{ fn drop(&mut self) {{ {body}}} }}\n"));
    }
}

fn emit_zeroize_enum_match_body(variants: &[VariantSpec], zc: &str) -> String {
    if variants.is_empty() {
        return "match *self {}".to_string();
    }
    let mut arms = Vec::new();
    for v in variants {
        if has_attr_flag(&v.attrs, "zeroize", "skip") {
            arms.push(format!("{} => {{}}", variant_ignore_pat(v)));
            continue;
        }
        match &v.detail {
            FieldsDetail::Unit => arms.push(format!("Self::{} => {{}}", v.name)),
            FieldsDetail::Tuple(fs) => {
                let mut pats = Vec::new();
                let mut stmts = String::new();
                for (i, f) in fs.iter().enumerate() {
                    if has_attr_flag(&f.attrs, "zeroize", "skip") {
                        pats.push("_".to_string());
                    } else {
                        pats.push(format!("__f{i}"));
                        stmts.push_str(&format!("{zc}::Zeroize::zeroize(__f{i}); "));
                    }
                }
                arms.push(format!("Self::{}({}) => {{ {stmts}}}", v.name, pats.join(", ")));
            }
            FieldsDetail::Named(fs) => {
                let mut pats = Vec::new();
                let mut stmts = String::new();
                for f in fs {
                    let fnm = f.name.as_deref().unwrap_or("_");
                    if has_attr_flag(&f.attrs, "zeroize", "skip") {
                        pats.push(format!("{fnm}: _"));
                    } else {
                        let cf = clean_ident(fnm);
                        pats.push(format!("{fnm}: __f_{cf}"));
                        stmts.push_str(&format!("{zc}::Zeroize::zeroize(__f_{cf}); "));
                    }
                }
                arms.push(format!("Self::{} {{ {} }} => {{ {stmts}}}", v.name, pats.join(", ")));
            }
        }
    }
    format!("match self {{ {} }}", arms.join(", "))
}

fn emit_zeroize_enum(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    variants: &[VariantSpec],
    container_attrs: &[String],
    has_zeroize_on_drop: bool,
) {
    let zc = parse_crate_attr(container_attrs, "zeroize", "zeroize");
    let target = self_ty_str(name, generics);
    let preds = zeroize_bounds(generics, container_attrs, &zc);
    let hdr = build_impl_header(generics, &[], &format!("{zc}::Zeroize"), &target, &preds);
    let body = emit_zeroize_enum_match_body(variants, &zc);
    out.push_str(&format!("{hdr} {{ fn zeroize(&mut self) {{ {body} }} }}\n"));
    if has_attr_flag(container_attrs, "zeroize", "drop") && !has_zeroize_on_drop {
        let dhdr = build_impl_header(generics, &[], "core::ops::Drop", &target, &preds);
        out.push_str(&format!("{dhdr} {{ fn drop(&mut self) {{ {zc}::Zeroize::zeroize(self); }} }}\n"));
    }
}

fn emit_zeroize_on_drop_enum(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    variants: &[VariantSpec],
    container_attrs: &[String],
    has_zeroize: bool,
) {
    let zc = parse_crate_attr(container_attrs, "zeroize", "zeroize");
    let target = self_ty_str(name, generics);
    let preds = zeroize_bounds(generics, container_attrs, &zc);
    let mhdr = build_impl_header(generics, &[], &format!("{zc}::ZeroizeOnDrop"), &target, &preds);
    out.push_str(&format!("{mhdr} {{}}\n"));
    let dhdr = build_impl_header(generics, &[], "core::ops::Drop", &target, &preds);
    if has_zeroize {
        out.push_str(&format!("{dhdr} {{ fn drop(&mut self) {{ {zc}::Zeroize::zeroize(self); }} }}\n"));
    } else {
        let body = emit_zeroize_enum_match_body(variants, &zc);
        out.push_str(&format!("{dhdr} {{ fn drop(&mut self) {{ {body} }} }}\n"));
    }
}

fn emit_rlp_max_encoded_len_struct(
    out: &mut String,
    name: &str,
    generics: &GenericSpec,
    detail: &FieldsDetail,
    container_attrs: &[String],
    is_wrapper: bool,
) {
    let opts = parse_rlp_opts(container_attrs);
    let rc = &opts.crate_path;
    let fs = detail_fields(detail);
    let mut sum_expr = String::from("0usize");
    for f in fs {
        if rlp_field_skip(f) {
            continue;
        }
        sum_expr.push_str(&format!(" + <{} as {rc}::MaxEncodedLenAssoc>::LEN", f.ty));
    }
    let len_expr = if is_wrapper {
        format!("{{ {sum_expr} }}")
    } else {
        format!("{{ let __sz = {sum_expr}; __sz + {rc}::length_of_length(__sz) }}")
    };
    let preds: Vec<String> = generics
        .type_params
        .iter()
        .map(|tp| format!("{tp}: {rc}::MaxEncodedLenAssoc"))
        .collect();
    let target = self_ty_str(name, generics);
    let assoc_hdr = build_impl_header(generics, &[], &format!("{rc}::MaxEncodedLenAssoc"), &target, &preds);
    out.push_str(&format!("unsafe {assoc_hdr} {{ const LEN: usize = {len_expr}; }}\n"));
    if generics.type_params.is_empty() && generics.raw_params.iter().all(|p| p.trim_start().starts_with('\'')) {
        let const_hdr = build_impl_header(generics, &[], &format!("{rc}::MaxEncodedLen<{len_expr}>"), &target, &preds);
        out.push_str(&format!("unsafe {const_hdr} {{}}\n"));
    }
}

fn emit_arbitrary_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let target = self_ty_str(name, generics);
    let preds: Vec<String> = generics
        .type_params
        .iter()
        .map(|tp| format!("{tp}: arbitrary::Arbitrary<'__arb>"))
        .collect();
    let hdr = build_impl_header(generics, &["'__arb"], "arbitrary::Arbitrary<'__arb>", &target, &preds);
    let body = match detail {
        FieldsDetail::Unit => "core::result::Result::Ok(Self)".to_string(),
        FieldsDetail::Tuple(fs) => {
            let parts: Vec<&str> = (0..fs.len()).map(|_| "arbitrary::Arbitrary::arbitrary(__u)?").collect();
            format!("core::result::Result::Ok(Self({}))", parts.join(", "))
        }
        FieldsDetail::Named(fs) => {
            let parts: Vec<String> = fs
                .iter()
                .map(|f| format!("{}: arbitrary::Arbitrary::arbitrary(__u)?", f.name.as_deref().unwrap_or("_")))
                .collect();
            format!("core::result::Result::Ok(Self {{ {} }})", parts.join(", "))
        }
    };
    out.push_str(&format!(
        "{hdr} {{ fn arbitrary(__u: &mut arbitrary::Unstructured<'__arb>) -> arbitrary::Result<Self> {{ {body} }} }}\n"
    ));
}

fn emit_arbitrary_enum(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec]) {
    if variants.is_empty() {
        return;
    }
    let target = self_ty_str(name, generics);
    let preds: Vec<String> = generics
        .type_params
        .iter()
        .map(|tp| format!("{tp}: arbitrary::Arbitrary<'__arb>"))
        .collect();
    let hdr = build_impl_header(generics, &["'__arb"], "arbitrary::Arbitrary<'__arb>", &target, &preds);
    let mut arms = Vec::new();
    let last_idx = variants.len() - 1;
    for (idx, v) in variants.iter().enumerate() {
        let ctor = match &v.detail {
            FieldsDetail::Unit => format!("Self::{}", v.name),
            FieldsDetail::Tuple(fs) => {
                let parts: Vec<&str> = (0..fs.len()).map(|_| "arbitrary::Arbitrary::arbitrary(__u)?").collect();
                format!("Self::{}({})", v.name, parts.join(", "))
            }
            FieldsDetail::Named(fs) => {
                let parts: Vec<String> = fs
                    .iter()
                    .map(|f| format!("{}: arbitrary::Arbitrary::arbitrary(__u)?", f.name.as_deref().unwrap_or("_")))
                    .collect();
                format!("Self::{} {{ {} }}", v.name, parts.join(", "))
            }
        };
        let pat = if idx == last_idx { "_".to_string() } else { format!("{idx}usize") };
        arms.push(format!("{pat} => core::result::Result::Ok({ctor})"));
    }
    out.push_str(&format!(
        "{hdr} {{ fn arbitrary(__u: &mut arbitrary::Unstructured<'__arb>) -> arbitrary::Result<Self> {{ let __idx: usize = __u.int_in_range(0usize..={last_idx}usize)?; match __idx {{ {} }} }} }}\n",
        arms.join(", ")
    ));
}

fn emit_reth_compact_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail, container_attrs: &[String]) {
    let cc = parse_crate_attr(container_attrs, "reth_codecs", "reth_codecs");
    let target = self_ty_str(name, generics);
    let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {cc}::Compact")).collect();
    let hdr = build_impl_header(generics, &[], &format!("{cc}::Compact"), &target, &preds);
    let mut to_body = String::from("let mut __len = 0usize; ");
    let mut from_stmts = String::from("let mut __cur = __buf; ");
    let mut inits = Vec::new();
    for (i, f) in detail_fields(detail).iter().enumerate() {
        let acc = field_access_expr(detail, i);
        to_body.push_str(&format!("__len += {cc}::Compact::to_compact(&self.{acc}, __buf); "));
        from_stmts.push_str(&format!(
            "let (__f{i}, __rest) = <{} as {cc}::Compact>::from_compact(__cur, __cur.len()); __cur = __rest; ",
            f.ty
        ));
        match detail {
            FieldsDetail::Named(_) => inits.push(format!("{}: __f{i}", f.name.as_deref().unwrap_or("_"))),
            FieldsDetail::Tuple(_) => inits.push(format!("__f{i}")),
            FieldsDetail::Unit => {}
        }
    }
    let ctor = match detail {
        FieldsDetail::Unit => "Self".to_string(),
        FieldsDetail::Tuple(_) => format!("Self({})", inits.join(", ")),
        FieldsDetail::Named(_) => format!("Self {{ {} }}", inits.join(", ")),
    };
    out.push_str(&format!(
        "{hdr} {{ fn to_compact<__B>(&self, __buf: &mut __B) -> usize where __B: bytes::BufMut + core::convert::AsMut<[u8]> {{ {to_body}__len }} fn from_compact(__buf: &[u8], _len: usize) -> (Self, &[u8]) {{ {from_stmts}({ctor}, __cur) }} }}\n"
    ));
}

fn emit_reth_compact_enum(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec], container_attrs: &[String]) {
    if variants.is_empty() {
        return;
    }
    let cc = parse_crate_attr(container_attrs, "reth_codecs", "reth_codecs");
    let target = self_ty_str(name, generics);
    let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: {cc}::Compact")).collect();
    let hdr = build_impl_header(generics, &[], &format!("{cc}::Compact"), &target, &preds);
    let mut to_arms = Vec::new();
    let mut from_arms = Vec::new();
    for (idx, v) in variants.iter().enumerate() {
        match &v.detail {
            FieldsDetail::Unit => {
                to_arms.push(format!("Self::{} => {{ bytes::BufMut::put_u8(__buf, {idx}u8); 1usize }}", v.name));
                from_arms.push(format!("{idx}u8 => (Self::{}, __cur)", v.name));
            }
            FieldsDetail::Tuple(fs) => {
                let ps: Vec<String> = (0..fs.len()).map(|i| format!("__f{i}")).collect();
                let mut enc = format!("bytes::BufMut::put_u8(__buf, {idx}u8); let mut __n = 1usize; ");
                let mut dec = String::new();
                for (i, f) in fs.iter().enumerate() {
                    enc.push_str(&format!("__n += {cc}::Compact::to_compact(__f{i}, __buf); "));
                    dec.push_str(&format!(
                        "let (__f{i}, __rest) = <{} as {cc}::Compact>::from_compact(__cur, __cur.len()); __cur = __rest; ",
                        f.ty
                    ));
                }
                to_arms.push(format!("Self::{}({}) => {{ {enc}__n }}", v.name, ps.join(", ")));
                from_arms.push(format!("{idx}u8 => {{ {dec}(Self::{}({}), __cur) }}", v.name, ps.join(", ")));
            }
            FieldsDetail::Named(fs) => {
                let ps: Vec<String> = fs
                    .iter()
                    .enumerate()
                    .map(|(i, f)| format!("{}: __f{i}", f.name.as_deref().unwrap_or("_")))
                    .collect();
                let mut enc = format!("bytes::BufMut::put_u8(__buf, {idx}u8); let mut __n = 1usize; ");
                let mut dec = String::new();
                for (i, f) in fs.iter().enumerate() {
                    enc.push_str(&format!("__n += {cc}::Compact::to_compact(__f{i}, __buf); "));
                    dec.push_str(&format!(
                        "let (__f{i}, __rest) = <{} as {cc}::Compact>::from_compact(__cur, __cur.len()); __cur = __rest; ",
                        f.ty
                    ));
                }
                to_arms.push(format!("Self::{} {{ {} }} => {{ {enc}__n }}", v.name, ps.join(", ")));
                from_arms.push(format!("{idx}u8 => {{ {dec}(Self::{} {{ {} }}, __cur) }}", v.name, ps.join(", ")));
            }
        }
    }
    from_arms.push("_ => __nr_panic(\"invalid compact enum discriminant\")".to_string());
    out.push_str(&format!(
        "{hdr} {{ fn to_compact<__B>(&self, __buf: &mut __B) -> usize where __B: bytes::BufMut + core::convert::AsMut<[u8]> {{ match self {{ {} }} }} fn from_compact(__buf: &[u8], _len: usize) -> (Self, &[u8]) {{ let __tag = __buf[0]; let mut __cur = &__buf[1..]; match __tag {{ {} }} }} }}\n",
        to_arms.join(", "),
        from_arms.join(", ")
    ));
}

fn emit_prost_enumeration(out: &mut String, name: &str, generics: &GenericSpec, variants: &[VariantSpec]) {
    let target = self_ty_str(name, generics);
    let ihdr = build_inherent_impl_header(generics, &target, &[]);
    let mut valid_arms = Vec::new();
    let mut str_arms = Vec::new();
    let mut from_str_arms = Vec::new();
    let mut to_i32_arms = Vec::new();
    let mut from_i32_arms = Vec::new();
    let mut next_disc: i128 = 0;
    for v in variants {
        let disc = v.discriminant.unwrap_or(next_disc);
        next_disc = disc.wrapping_add(1);
        let d32 = disc as i32;
        let scream = RenameRule::ScreamingSnakeCase.apply_to_variant(&v.name);
        valid_arms.push(format!("{d32}i32 => true"));
        str_arms.push(format!("Self::{} => {}", v.name, string_literal(&scream)));
        from_str_arms.push(format!(
            "{} => core::option::Option::Some(Self::{})",
            string_literal(&scream),
            v.name
        ));
        to_i32_arms.push(format!("{name}::{} => {d32}i32", v.name));
        from_i32_arms.push(format!("{d32}i32 => core::result::Result::Ok(Self::{})", v.name));
    }
    valid_arms.push("_ => false".to_string());
    from_str_arms.push("_ => core::option::Option::None".to_string());
    from_i32_arms.push("__v => core::result::Result::Err(prost::UnknownEnumValue(__v))".to_string());
    out.push_str(&format!(
        "{ihdr} {{ pub const fn is_valid(__value: i32) -> bool {{ match __value {{ {} }} }} pub const fn as_str_name(&self) -> &'static str {{ match self {{ {} }} }} pub fn from_str_name(__value: &str) -> core::option::Option<Self> {{ match __value {{ {} }} }} }}\n",
        valid_arms.join(", "),
        str_arms.join(", "),
        from_str_arms.join(", ")
    ));
    let fhdr = build_impl_header(generics, &[], &format!("core::convert::From<{target}>"), "i32", &[]);
    out.push_str(&format!(
        "{fhdr} {{ fn from(__v: {target}) -> i32 {{ match __v {{ {} }} }} }}\n",
        to_i32_arms.join(", ")
    ));
    let thdr = build_impl_header(generics, &[], "core::convert::TryFrom<i32>", &target, &[]);
    out.push_str(&format!(
        "{thdr} {{ type Error = prost::UnknownEnumValue; fn try_from(__v: i32) -> core::result::Result<Self, Self::Error> {{ match __v {{ {} }} }} }}\n",
        from_i32_arms.join(", ")
    ));
}

fn emit_prost_message_struct(out: &mut String, name: &str, generics: &GenericSpec, detail: &FieldsDetail) {
    let target = self_ty_str(name, generics);
    let hdr = build_impl_header(generics, &[], "prost::Message", &target, &[]);
    let mut clear_body = String::new();
    for (i, _) in detail_fields(detail).iter().enumerate() {
        let acc = field_access_expr(detail, i);
        clear_body.push_str(&format!("self.{acc} = core::default::Default::default(); "));
    }
    out.push_str(&format!(
        "{hdr} {{ fn encode_raw(&self, _buf: &mut impl prost::bytes::BufMut) where Self: core::marker::Sized {{}} fn merge_field(&mut self, _tag: u32, _wire_type: prost::encoding::WireType, _buf: &mut impl prost::bytes::Buf, _ctx: prost::encoding::DecodeContext) -> core::result::Result<(), prost::DecodeError> where Self: core::marker::Sized {{ core::result::Result::Ok(()) }} fn encoded_len(&self) -> usize {{ 0usize }} fn clear(&mut self) {{ {clear_body}}} }}\n"
    ));
}

fn emit_serde_with_serialize_display(out: &mut String, name: &str, generics: &GenericSpec) {
    let target = self_ty_str(name, generics);
    let preds: Vec<String> = generics.type_params.iter().map(|tp| format!("{tp}: core::fmt::Display")).collect();
    let hdr = build_impl_header(generics, &[], "serde::Serialize", &target, &preds);
    out.push_str(&format!(
        "{hdr} {{ fn serialize<__S: serde::Serializer>(&self, __s: __S) -> core::result::Result<__S::Ok, __S::Error> {{ __s.collect_str(self) }} }}\n"
    ));
}

fn emit_serde_with_deserialize_from_str(out: &mut String, name: &str, generics: &GenericSpec) {
    let target = self_ty_str(name, generics);
    let hdr = build_impl_header(generics, &["'de"], "serde::Deserialize<'de>", &target, &[]);
    out.push_str(&format!(
        "{hdr} {{ fn deserialize<__D: serde::Deserializer<'de>>(__d: __D) -> core::result::Result<Self, __D::Error> {{ let __s: alloc::string::String = serde::Deserialize::deserialize(__d)?; <Self as core::str::FromStr>::from_str(&__s).map_err(serde::de::Error::custom) }} }}\n"
    ));
}
