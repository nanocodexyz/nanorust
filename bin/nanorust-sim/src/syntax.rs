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
    let result = check_source(seed, &rustc, &dir, &source, stats).and_then(|()| check_crate_layout(seed, &rustc, &dir, &program, stats));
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    Inline,
    Flat,
    Nested,
    PathAttribute,
}

struct Module {
    name: String,
    parent: usize,
    style: Style,
    items: Vec<usize>,
}

struct Disk;

impl nanorust_syntax::crate_table::Sources for Disk {
    fn read(&mut self, path: &str) -> Option<Vec<u8>> {
        std::fs::read(path).ok()
    }

    fn exists(&mut self, path: &str) -> bool {
        Path::new(path).is_file()
    }
}

fn render(
    modules: &[Module],
    index: usize,
    sources: &[String],
    dir: &str,
    attribute_base: &str,
    inline_files: bool,
    files: &mut Vec<(String, String)>,
) -> String {
    let mut out = String::new();
    for &item in &modules[index].items {
        out.push_str(&sources[item]);
    }
    for (child, module) in modules.iter().enumerate() {
        if child == 0 || module.parent != index {
            continue;
        }
        let name = &module.name;
        if module.style == Style::Inline || inline_files {
            let inner = render(
                modules,
                child,
                sources,
                &format!("{dir}/{name}"),
                &format!("{dir}/{name}"),
                inline_files,
                files,
            );
            out.push_str(&format!("mod {name} {{\n{inner}}}\n"));
            continue;
        }
        let (path, child_dir) = match module.style {
            Style::Flat => (format!("{dir}/{name}.rs"), format!("{dir}/{name}")),
            Style::Nested => (format!("{dir}/{name}/mod.rs"), format!("{dir}/{name}")),
            _ => (format!("{attribute_base}/p_{name}.rs"), attribute_base.to_string()),
        };
        if module.style == Style::PathAttribute {
            out.push_str(&format!("#[path = \"p_{name}.rs\"]\n"));
        }
        out.push_str(&format!("mod {name};\n"));
        let inner = render(modules, child, sources, &child_dir, file_dir_of(&path), inline_files, files);
        files.push((path, inner));
    }
    out
}

fn layout(seed: u64, item_count: usize) -> Vec<Module> {
    let mut rng = Prng::new(seed ^ 0x6d6f_6475_6c65_7301);
    let count = rng.between(1, 7) as usize;
    let mut modules = vec![Module {
        name: String::new(),
        parent: usize::MAX,
        style: Style::Inline,
        items: Vec::new(),
    }];
    for at in 0..count {
        let parent = rng.index(modules.len());
        let style = *rng.pick(&[Style::Inline, Style::Flat, Style::Nested, Style::PathAttribute]);
        modules.push(Module {
            name: format!("m{at}"),
            parent,
            style,
            items: Vec::new(),
        });
    }
    for item in 1..item_count {
        let module = rng.index(modules.len());
        modules[module].items.push(item);
    }
    modules[0].items.insert(0, 0);
    modules
}

fn file_dir_of(path: &str) -> &str {
    match path.rfind('/') {
        Some(at) => &path[..at],
        None => "",
    }
}

fn check_crate_layout(
    seed: u64,
    rustc: &Path,
    dir: &Path,
    program: &crate::rust::ast::Program,
    stats: &mut Stats,
) -> Result<(), Violation> {
    let sources: Vec<String> = program
        .items
        .iter()
        .map(|item| crate::rust::ast::Program::print(std::iter::once(item)))
        .collect();
    let modules = layout(seed, sources.len());
    let root_dir = dir.join("crate");
    let _ = std::fs::remove_dir_all(&root_dir);
    let src = root_dir.join("src");
    let src_text = src.to_string_lossy().into_owned();
    let mut files = Vec::new();
    let root_text = render(&modules, 0, &sources, &src_text, &src_text, false, &mut files);
    files.push((format!("{src_text}/lib.rs"), root_text));
    for (path, text) in &files {
        let path = Path::new(path);
        std::fs::create_dir_all(path.parent().expect("parent")).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
        std::fs::write(path, text).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
    }
    let listing: String = files.iter().map(|(path, text)| format!("== {path}\n{text}")).collect();
    let root = format!("{src_text}/lib.rs");
    let deps = root_dir.join("out.d");
    let _ = Command::new(rustc)
        .args(["--edition", "2024", "--crate-type", "lib", "--emit=dep-info", "-o"])
        .arg(&deps)
        .arg(&root)
        .output();
    let dep_text = std::fs::read_to_string(&deps)
        .map_err(|error| violation("SyntaxCrateRustc", seed, format!("rustc wrote no dep-info: {error}"), &listing))?;
    let mut theirs: Vec<String> = dep_text
        .lines()
        .next()
        .unwrap_or("")
        .split_once(": ")
        .map(|(_, rest)| rest)
        .unwrap_or("")
        .split(' ')
        .filter(|path| path.ends_with(".rs"))
        .map(nanorust_syntax::crate_table::normalize)
        .collect();
    theirs.sort();
    let mut expected: Vec<String> = files
        .iter()
        .map(|(path, _)| nanorust_syntax::crate_table::normalize(path))
        .collect();
    expected.sort();
    if theirs != expected {
        return Err(violation(
            "SyntaxCrateLayout",
            seed,
            format!("generated module files {expected:?} but rustc loads {theirs:?}"),
            &listing,
        ));
    }
    let table = nanorust_syntax::crate_table::build(&root, Edition::E2024, "", &mut Disk)
        .map_err(|error| violation("SyntaxCrateTable", seed, format!("{error:?}"), &listing))?;
    let mut ours: Vec<String> = table
        .files
        .iter()
        .filter(|file| file.present)
        .map(|file| nanorust_syntax::crate_table::normalize(&file.path))
        .collect();
    ours.sort();
    if ours != theirs {
        return Err(violation(
            "SyntaxCrateFiles",
            seed,
            format!("we walk {ours:?} but rustc loads {theirs:?}"),
            &listing,
        ));
    }
    let mut single = Vec::new();
    let single_text = render(&modules, 0, &sources, &src_text, &src_text, true, &mut single);
    let single_root = root_dir.join("single.rs");
    std::fs::write(&single_root, &single_text).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
    let inline = nanorust_syntax::crate_table::build(&single_root.to_string_lossy(), Edition::E2024, "", &mut Disk)
        .map_err(|error| violation("SyntaxCrateTable", seed, format!("{error:?}"), &single_text))?;
    let comparable = |table: &nanorust_syntax::crate_table::Table| -> Vec<(String, u128, u128, u128)> {
        table
            .entries
            .iter()
            .filter(|entry| entry.kind != nanorust_syntax::N::ItemMod && !entry.key.ends_with(nanorust_syntax::crate_table::FILE_KEY))
            .map(|entry| (entry.key.clone(), entry.interface, entry.body, entry.layout))
            .collect()
    };
    let (split_entries, inline_entries) = (comparable(&table), comparable(&inline));
    if split_entries != inline_entries {
        let first = split_entries
            .iter()
            .zip(&inline_entries)
            .find(|(a, b)| a != b)
            .map(|(a, b)| format!("{} vs {}", a.0, b.0))
            .unwrap_or_default();
        return Err(violation(
            "SyntaxCrateIdentity",
            seed,
            format!(
                "a crate split into module files has {} entries, the same crate inline {} ({first})",
                split_entries.len(),
                inline_entries.len()
            ),
            &listing,
        ));
    }
    let mut bytes = Vec::new();
    nanorust_syntax::crate_table::encode(&table, &mut bytes);
    let record = nanorust_syntax::crate_table::Record::parse(&bytes)
        .map_err(|error| violation("SyntaxCrateRecord", seed, format!("{error:?}"), ""))?;
    let mut changes = Vec::new();
    nanorust_syntax::crate_table::diff(&record, &record, &mut changes);
    if !changes.is_empty() || record.entry_count() != table.entries.len() {
        return Err(violation("SyntaxCrateRecord", seed, "a record differs from itself".to_string(), ""));
    }
    stats.programs += 1;
    Ok(())
}
