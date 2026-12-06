use crate::programs::Settings;
use crate::{Stats, Violation};
use nanorust_sim_core::{Check, Prng};
use nanorust_syntax::identity::{self, Change, Item};
use nanorust_syntax::spans::{Positions, Span, item_span, our_spans, rustc_dump_items, rustc_dump_spans};
use nanorust_syntax::{Edition, File, T};
use std::path::Path;
use std::process::Command;

pub const MUTATIONS_PER_SEED: usize = 3;
pub const FILE_NAME: &str = "program.rs";

fn violation(kind: &str, seed: u64, detail: String, source: &str) -> Violation {
    Violation {
        check: Check::Syntax,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(source.to_string()),
    }
}

struct Parsed {
    file: File,
    items: Vec<Item>,
}

fn parse(source: &str) -> Result<Parsed, String> {
    let mut file = File::default();
    if let Some(error) = file.parse(source, Edition::E2024) {
        let offset = file.tokens.start.get(error.token as usize).copied().unwrap_or(source.len() as u32);
        let (line, col) = Positions::new(source).line_col(source, offset);
        return Err(format!("{line}:{col}: {}", error.what));
    }
    let mut items = Vec::new();
    identity::items(source, &file.tokens, &file.ast, &mut items);
    Ok(Parsed { file, items })
}

fn rustc_dump(rustc: &Path, dir: &Path, source: &str) -> Result<String, String> {
    std::fs::create_dir_all(dir).map_err(|error| error.to_string())?;
    std::fs::write(dir.join(FILE_NAME), source).map_err(|error| error.to_string())?;
    let output = Command::new(rustc)
        .current_dir(dir)
        .args(["-Zunpretty=ast-tree", "-Zparse-crate-root-only", "--edition", "2024", FILE_NAME])
        .output()
        .map_err(|error| error.to_string())?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr)
            .lines()
            .take(3)
            .collect::<Vec<_>>()
            .join(" | "));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

fn show(span: &Span) -> String {
    format!(
        "{} {}:{}-{}:{}",
        nanorust_syntax::spans::category_name(span.category),
        span.lo_line,
        span.lo_col,
        span.hi_line,
        span.hi_col
    )
}

fn compare_spans(source: &str, parsed: &Parsed, dump: &str) -> Result<usize, String> {
    let mut ours = Vec::new();
    our_spans(source, &parsed.file.tokens, &parsed.file.ast, &mut ours);
    ours.retain(|span| span.category != nanorust_syntax::spans::CATEGORY_STMT);
    let mut theirs = Vec::new();
    rustc_dump_spans(dump, &mut theirs);
    theirs.retain(|span| span.category != nanorust_syntax::spans::CATEGORY_STMT);
    if ours == theirs {
        return Ok(ours.len());
    }
    let only_theirs: Vec<String> = theirs.iter().filter(|span| !ours.contains(span)).take(4).map(show).collect();
    let only_ours: Vec<String> = ours.iter().filter(|span| !theirs.contains(span)).take(4).map(show).collect();
    Err(format!(
        "spans differ from rustc: only rustc [{}], only ours [{}]",
        only_theirs.join(", "),
        only_ours.join(", ")
    ))
}

fn mutate(source: &str, tokens: &nanorust_syntax::Tokens, rng: &mut Prng) -> String {
    let count = tokens.kind.len() - 1;
    let kind = rng.below(7);
    if kind == 6 {
        let literals: Vec<usize> = (0..count).filter(|&at| tokens.kind[at] == T::Int).collect();
        if let Some(&at) = (!literals.is_empty()).then(|| rng.pick(&literals)) {
            let (start, end) = (tokens.start[at] as usize, tokens.end[at] as usize);
            let text = &source[start..end];
            let digits = text.bytes().take_while(|b| b.is_ascii_digit()).count();
            if digits > 0 && !text.starts_with("0x") {
                let value: u64 = text[..digits].parse().unwrap_or(0);
                let replacement = if value == 0 { 1 } else { value - 1 };
                return format!("{}{}{}", &source[..start], replacement, &source[start + digits..]);
            }
        }
    }
    if kind == 5 || kind == 4 {
        let lines: Vec<usize> = source.match_indices('\n').map(|(at, _)| at).collect();
        if !lines.is_empty() {
            let at = *rng.pick(&lines);
            let insert = if kind == 5 { "   " } else { " // note" };
            let in_string = tokens
                .start
                .iter()
                .zip(tokens.end.iter())
                .any(|(&start, &end)| (start as usize) <= at && at < end as usize);
            if !in_string {
                return format!("{}{}{}", &source[..at], insert, &source[at..]);
            }
        }
    }
    let candidates: Vec<usize> = (1..count)
        .filter(|&at| !(tokens.end[at - 1] == tokens.start[at] && tokens.kind[at - 1].is_punct() && tokens.kind[at].is_punct()))
        .collect();
    if candidates.is_empty() {
        return source.to_string();
    }
    let at = *rng.pick(&candidates);
    let offset = tokens.start[at] as usize;
    let insert = match kind {
        0 => " ",
        1 => "\n",
        2 => "/* c */",
        _ => "\n\n    ",
    };
    format!("{}{}{}", &source[..offset], insert, &source[offset..])
}

fn item_blocks(source: &str, parsed: &Parsed, dump: &str) -> Vec<(String, Option<String>)> {
    let mut blocks = Vec::new();
    rustc_dump_items(dump, &mut blocks);
    let positions = Positions::new(source);
    parsed
        .items
        .iter()
        .skip(1)
        .map(|item| {
            let span = item_span(source, &positions, &parsed.file.tokens, &parsed.file.ast, item.node);
            let block = blocks
                .iter()
                .find(|(candidate, _)| *candidate == span)
                .map(|(_, text)| text.clone());
            (item.key.clone(), block)
        })
        .collect()
}

pub fn check(seed: u64, settings: &Settings, stats: &mut Stats) -> Result<(), Violation> {
    let program = crate::rust::stmt::generate(seed);
    let source = program.source();
    let rustc = settings.toolchain.rustc.clone();
    let dir = settings.work.join(format!("syntax-{seed}"));
    let result = check_source(seed, &rustc, &dir, &source, stats);
    let _ = std::fs::remove_dir_all(&dir);
    result
}

fn check_source(seed: u64, rustc: &Path, dir: &Path, source: &str, stats: &mut Stats) -> Result<(), Violation> {
    let parsed = parse(source).map_err(|error| {
        violation(
            "SyntaxRejects",
            seed,
            format!("rustc accepts the program, we reject it: {error}"),
            source,
        )
    })?;
    let dump = rustc_dump(rustc, dir, source)
        .map_err(|error| violation("SyntaxRustc", seed, format!("rustc rejects the generated program: {error}"), source))?;
    compare_spans(source, &parsed, &dump).map_err(|error| violation("SyntaxSpans", seed, error, source))?;
    stats.programs += 1;
    let before = item_blocks(source, &parsed, &dump);
    let mut rng = Prng::new(seed ^ 0x5eed_5717_a8c3_0001);
    let mut changes = Vec::new();
    for _ in 0..MUTATIONS_PER_SEED {
        let mutated = mutate(source, &parsed.file.tokens, &mut rng);
        let mutated_dump = match rustc_dump(rustc, dir, &mutated) {
            Ok(dump) => dump,
            Err(_) => {
                if parse(&mutated).is_ok() {
                    stats
                        .notes
                        .push(format!("syntax: seed {seed} mutation accepted by us, rejected by rustc"));
                }
                continue;
            }
        };
        let next = parse(&mutated).map_err(|error| {
            violation(
                "SyntaxRejects",
                seed,
                format!("rustc accepts a mutated program, we reject it: {error}"),
                &mutated,
            )
        })?;
        compare_spans(&mutated, &next, &mutated_dump).map_err(|error| violation("SyntaxSpans", seed, error, &mutated))?;
        stats.programs += 1;
        let after = item_blocks(&mutated, &next, &mutated_dump);
        identity::diff(&parsed.items, &next.items, &mut changes);
        for (key, change) in &changes {
            if *change != Change::Unchanged || key.is_empty() {
                continue;
            }
            let old = before
                .iter()
                .find(|(candidate, _)| candidate == key)
                .and_then(|(_, block)| block.as_ref());
            let new = after
                .iter()
                .find(|(candidate, _)| candidate == key)
                .and_then(|(_, block)| block.as_ref());
            match (old, new) {
                (Some(old), Some(new)) if old == new => {}
                (Some(_), Some(_)) => {
                    return Err(violation(
                        "SyntaxIdentity",
                        seed,
                        format!("item {key} keeps its identity across an edit, but rustc's AST of it changed"),
                        &mutated,
                    ));
                }
                _ => {
                    return Err(violation(
                        "SyntaxIdentity",
                        seed,
                        format!("item {key} has no matching rustc item"),
                        &mutated,
                    ));
                }
            }
        }
    }
    Ok(())
}
