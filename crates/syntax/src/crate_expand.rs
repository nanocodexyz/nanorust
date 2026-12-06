use crate::crate_table::{CrateSource, Segment, Splice};
use crate::expand::{Context, ExpandError, Expansion, MacroSpan, Options, expand_with, macro_definitions};
use crate::lex::{Tokens, lex};
use crate::token::T;
use nanorust_sim_core::{Canary, armed};
use std::sync::atomic::{AtomicUsize, Ordering};

pub struct CrateExpansion {
    pub expansion: Expansion,
    pub split: bool,
}

struct Piece {
    text: String,
    starts: Vec<u32>,
    ends: Vec<u32>,
    origins: Vec<u32>,
    contexts: Vec<u32>,
    context_info: Vec<Context>,
    splices: Vec<(usize, usize, Splice)>,
    expanded: usize,
    passes: usize,
    unsupported: Vec<String>,
    exact: bool,
}

#[derive(Clone, Copy)]
enum MapSource {
    Own(u32),
    Combined(u32),
    Synthetic,
}

#[derive(Clone, Copy)]
struct MapEntry {
    text_lo: u32,
    len: u32,
    source: MapSource,
}

#[derive(Clone, Copy)]
enum SpliceSite {
    Semi { text_at: u32, splice: Splice },
    Block { open_at: u32, close_at: u32, splice: Splice },
}

fn combined_offset(segments: &[Segment], file: u32, offset: u32) -> Option<u32> {
    let at = segments.partition_point(|segment| segment.file < file || (segment.file == file && segment.offset + segment.len <= offset));
    let segment = segments.get(at)?;
    (segment.file == file && segment.offset <= offset).then_some(segment.at + offset - segment.offset)
}

fn map_origin(entries: &[MapEntry], segments: &[Segment], file: u32, origin: u32) -> Option<u32> {
    let at = entries.partition_point(|entry| entry.text_lo <= origin).checked_sub(1)?;
    let entry = entries[at];
    if origin >= entry.text_lo + entry.len {
        return None;
    }
    let delta = origin - entry.text_lo;
    match entry.source {
        MapSource::Own(base) => combined_offset(segments, file, base + delta),
        MapSource::Combined(base) => Some(base + delta),
        MapSource::Synthetic => None,
    }
}

fn push_mapped(text: &mut String, entries: &mut Vec<MapEntry>, slice: &str, source: MapSource) {
    if slice.is_empty() {
        return;
    }
    let text_lo = text.len() as u32;
    text.push_str(slice);
    entries.push(MapEntry {
        text_lo,
        len: slice.len() as u32,
        source,
    });
}

fn expand_file(
    source: &CrateSource,
    segments: &[Segment],
    definitions: &[MacroSpan],
    file: u32,
    options: &Options,
) -> Result<Option<Piece>, ExpandError> {
    let (start, end) = source.ranges[file as usize];
    let own = &source.texts[file as usize];
    let mod_path = &source.module_paths[file as usize];
    let has_path_macro = own.contains("crate::") || own.contains("super::") || own.contains("self::");
    let mut text = String::with_capacity(own.len() + 64);
    let mut entries: Vec<MapEntry> = Vec::new();
    let mut before_path: Vec<&MacroSpan> = Vec::new();
    let mut after_path: Vec<&MacroSpan> = Vec::new();
    for definition in definitions {
        if definition.hi <= start && definition.scope_end > start && !armed(Canary::SyntaxCrateExpandDropsInherited) {
            push_mapped(
                &mut text,
                &mut entries,
                &source.text[definition.lo as usize..definition.hi as usize],
                MapSource::Combined(definition.lo),
            );
            push_mapped(&mut text, &mut entries, "\n", MapSource::Synthetic);
        } else if has_path_macro && !definition.name.is_empty() && own.contains(&definition.name) {
            if definition.hi <= start {
                before_path.push(definition);
            } else if definition.lo >= end {
                after_path.push(definition);
            }
        }
    }
    if !before_path.is_empty() {
        push_mapped(&mut text, &mut entries, "mod __nanorust_before {\n", MapSource::Synthetic);
        for definition in before_path {
            push_mapped(
                &mut text,
                &mut entries,
                &source.text[definition.lo as usize..definition.hi as usize],
                MapSource::Combined(definition.lo),
            );
            push_mapped(&mut text, &mut entries, "\n", MapSource::Synthetic);
        }
        push_mapped(&mut text, &mut entries, "}\n", MapSource::Synthetic);
    }
    for segment in mod_path {
        push_mapped(&mut text, &mut entries, "mod ", MapSource::Synthetic);
        push_mapped(&mut text, &mut entries, segment, MapSource::Synthetic);
        push_mapped(&mut text, &mut entries, " { ", MapSource::Synthetic);
    }
    if !mod_path.is_empty() {
        push_mapped(&mut text, &mut entries, "\n", MapSource::Synthetic);
    }
    let header_len = text.len();
    let mut file_splices: Vec<Splice> = source.splices.iter().copied().filter(|splice| splice.file == file).collect();
    file_splices.sort_by_key(|splice| splice.semi);
    let mut sites = Vec::with_capacity(file_splices.len());
    let mut cursor = 0usize;
    for splice in file_splices {
        let (child_lo, child_hi) = source.ranges[splice.child as usize];
        let escaped: Vec<&MacroSpan> = definitions
            .iter()
            .filter(|def| {
                def.lo >= child_lo
                    && def.hi <= child_hi
                    && (def.scope_end > child_hi || (has_path_macro && !def.name.is_empty() && own.contains(&def.name)))
            })
            .collect();
        if escaped.is_empty() {
            let text_at = text.len() as u32 + (splice.semi - cursor as u32);
            sites.push(SpliceSite::Semi { text_at, splice });
        } else {
            let semi = splice.semi as usize;
            push_mapped(&mut text, &mut entries, &own[cursor..semi], MapSource::Own(cursor as u32));
            let open_at = text.len() as u32;
            push_mapped(&mut text, &mut entries, "{\n", MapSource::Synthetic);
            for definition in escaped {
                let in_child_only = definition.scope_end <= child_hi;
                if in_child_only {
                    push_mapped(&mut text, &mut entries, "mod __nanorust_child {\n", MapSource::Synthetic);
                }
                push_mapped(
                    &mut text,
                    &mut entries,
                    &source.text[definition.lo as usize..definition.hi as usize],
                    MapSource::Combined(definition.lo),
                );
                push_mapped(&mut text, &mut entries, "\n", MapSource::Synthetic);
                if in_child_only {
                    push_mapped(&mut text, &mut entries, "}\n", MapSource::Synthetic);
                }
            }
            let close_at = text.len() as u32;
            push_mapped(&mut text, &mut entries, "}", MapSource::Synthetic);
            sites.push(SpliceSite::Block { open_at, close_at, splice });
            cursor = semi + 1;
        }
    }
    push_mapped(&mut text, &mut entries, &own[cursor..], MapSource::Own(cursor as u32));
    let footer_start = text.len();
    if !mod_path.is_empty() {
        push_mapped(&mut text, &mut entries, "\n", MapSource::Synthetic);
        for _ in mod_path {
            push_mapped(&mut text, &mut entries, "}", MapSource::Synthetic);
        }
    }
    if !after_path.is_empty() {
        push_mapped(&mut text, &mut entries, "\nmod __nanorust_after {\n", MapSource::Synthetic);
        for definition in after_path {
            push_mapped(
                &mut text,
                &mut entries,
                &source.text[definition.lo as usize..definition.hi as usize],
                MapSource::Combined(definition.lo),
            );
            push_mapped(&mut text, &mut entries, "\n", MapSource::Synthetic);
        }
        push_mapped(&mut text, &mut entries, "}", MapSource::Synthetic);
    }
    let footer_len = text.len() - footer_start;
    let expansion = expand_with(&text, options)?;
    if !expansion.source.starts_with(&text[..header_len]) || !expansion.source.ends_with(&text[footer_start..]) {
        return Ok(None);
    }
    let plen = header_len as u32;
    let mut tokens = Tokens::default();
    lex(&expansion.source, options.edition, &mut tokens);
    let count = tokens.kind.len() - 1;
    if expansion.origins.len() != count || expansion.contexts.len() != count {
        return Ok(None);
    }
    let skip = tokens.start[..count].partition_point(|&at| at < plen);
    let body_end_byte = (expansion.source.len() - footer_len) as u32;
    let keep_end = tokens.start[..count].partition_point(|&at| at < body_end_byte);
    if keep_end < skip {
        return Ok(None);
    }
    let mut splices = Vec::with_capacity(sites.len());
    for site in sites {
        match site {
            SpliceSite::Semi { text_at, splice } => {
                if let Some(index) = (skip..keep_end)
                    .find(|&index| expansion.origins[index] == text_at && expansion.contexts[index] == 0 && tokens.kind[index] == T::Semi)
                {
                    splices.push((index - skip, index - skip + 1, splice));
                }
            }
            SpliceSite::Block { open_at, close_at, splice } => {
                if let Some(open_index) = (skip..keep_end).find(|&index| {
                    expansion.origins[index] == open_at && expansion.contexts[index] == 0 && tokens.kind[index] == T::OpenBrace
                }) {
                    let Some(close_index) = (open_index + 1..keep_end).find(|&index| {
                        expansion.origins[index] == close_at && expansion.contexts[index] == 0 && tokens.kind[index] == T::CloseBrace
                    }) else {
                        return Ok(None);
                    };
                    splices.push((open_index - skip, close_index - skip + 1, splice));
                }
            }
        }
    }
    splices.sort_by_key(|entry| entry.0);
    let local_count = keep_end - skip;
    let mut origins = Vec::with_capacity(local_count);
    let mut sp = 0usize;
    for local_index in 0..local_count {
        while sp < splices.len() && local_index >= splices[sp].1 {
            sp += 1;
        }
        if sp < splices.len() && local_index >= splices[sp].0 && local_index < splices[sp].1 {
            origins.push(0);
            continue;
        }
        let index = skip + local_index;
        match map_origin(&entries, segments, file, expansion.origins[index]) {
            Some(mapped) => origins.push(mapped),
            None if tokens.kind[index] == T::Semi => origins.push(u32::MAX),
            None => return Ok(None),
        }
    }
    let mut context_info = expansion.context_info;
    for context in context_info.iter_mut().skip(1) {
        context.call_site = map_origin(&entries, segments, file, context.call_site).unwrap_or(0);
    }
    Ok(Some(Piece {
        text: expansion.source[header_len..expansion.source.len() - footer_len].to_string(),
        starts: tokens.start[skip..keep_end].iter().map(|at| at - plen).collect(),
        ends: tokens.end[skip..keep_end].iter().map(|at| at - plen).collect(),
        origins,
        contexts: expansion.contexts[skip..keep_end].to_vec(),
        context_info,
        splices,
        expanded: expansion.expanded,
        passes: expansion.passes,
        unsupported: expansion.unsupported,
        exact: expansion.origins_exact,
    }))
}

struct Assembly {
    text: String,
    origins: Vec<u32>,
    contexts: Vec<u32>,
    context_info: Vec<Context>,
}

fn assemble(pieces: &[Piece], file: usize, out: &mut Assembly) -> bool {
    let piece = &pieces[file];
    let base = out.context_info.len() as u32 - 1;
    let remap = |context: u32| if context == 0 { 0 } else { context + base };
    for context in piece.context_info.iter().skip(1) {
        let mut context = context.clone();
        context.parent = remap(context.parent);
        out.context_info.push(context);
    }
    let mut byte = 0usize;
    let mut token = 0usize;
    let push = |out: &mut Assembly, byte: usize, token: usize, until_token: usize, until_byte: usize| {
        out.text.push_str(&piece.text[byte..until_byte]);
        for index in token..until_token {
            out.origins.push(piece.origins[index]);
            out.contexts.push(remap(piece.contexts[index]));
        }
    };
    for &(tok_lo, tok_hi, splice) in &piece.splices {
        push(out, byte, token, tok_lo, piece.starts[tok_lo] as usize);
        out.text.push_str("{\n");
        out.origins.push(splice.open);
        out.contexts.push(0);
        if !assemble(pieces, splice.child as usize, out) {
            return false;
        }
        out.text.push_str("\n}");
        out.origins.push(splice.close);
        out.contexts.push(0);
        byte = piece.ends[tok_hi - 1] as usize;
        token = tok_hi;
    }
    let count = piece.origins.len();
    push(out, byte, token, count, piece.text.len());
    true
}

pub fn expand_crate(source: &CrateSource, options: &Options, jobs: usize) -> Result<CrateExpansion, ExpandError> {
    let whole = || -> Result<CrateExpansion, ExpandError> {
        Ok(CrateExpansion {
            expansion: expand_with(&source.text, options)?,
            split: false,
        })
    };
    if source.files.len() <= 1 {
        return Ok(CrateExpansion {
            expansion: expand_with(&source.text, options)?,
            split: true,
        });
    }
    let definitions = if source.text.contains("macro_rules") {
        let Some(definitions) = macro_definitions(&source.text, options) else {
            return whole();
        };
        definitions
    } else {
        Vec::new()
    };
    let mut segments = source.segments.clone();
    segments.sort_by_key(|segment| (segment.file, segment.offset));
    let files = source.files.len();
    let next = AtomicUsize::new(0);
    type PieceSlot = Option<Result<Option<Piece>, ExpandError>>;
    let mut results: Vec<PieceSlot> = (0..files).map(|_| None).collect();
    let slots: Vec<std::sync::Mutex<&mut PieceSlot>> = results.iter_mut().map(std::sync::Mutex::new).collect();
    std::thread::scope(|scope| {
        for _ in 0..jobs.clamp(1, files.max(1)) {
            scope.spawn(|| {
                loop {
                    let file = next.fetch_add(1, Ordering::Relaxed);
                    if file >= files {
                        return;
                    }
                    let result = expand_file(source, &segments, &definitions, file as u32, options);
                    **slots[file].lock().expect("slot") = Some(result);
                }
            });
        }
    });
    drop(slots);
    let mut pieces = Vec::with_capacity(files);
    for result in results {
        match result.expect("expanded") {
            Ok(Some(piece)) => pieces.push(piece),
            Ok(None) => return whole(),
            Err(error) => return Err(error),
        }
    }
    let mut assembly = Assembly {
        text: String::with_capacity(source.text.len()),
        origins: Vec::new(),
        contexts: Vec::new(),
        context_info: vec![pieces[0].context_info[0].clone()],
    };
    if !assemble(&pieces, 0, &mut assembly) {
        return whole();
    }
    let mut tokens = Tokens::default();
    lex(&assembly.text, options.edition, &mut tokens);
    if tokens.kind.len() - 1 != assembly.origins.len() || assembly.origins.contains(&u32::MAX) {
        return whole();
    }
    Ok(CrateExpansion {
        expansion: Expansion {
            source: assembly.text,
            expanded: pieces.iter().map(|piece| piece.expanded).sum(),
            passes: pieces.iter().map(|piece| piece.passes).max().unwrap_or(0),
            unsupported: pieces.iter().flat_map(|piece| piece.unsupported.iter().cloned()).collect(),
            origins: assembly.origins,
            contexts: assembly.contexts,
            context_info: assembly.context_info,
            origins_exact: pieces.iter().all(|piece| piece.exact),
        },
        split: true,
    })
}
