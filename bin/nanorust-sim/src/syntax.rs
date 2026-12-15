use crate::programs::Settings;
use crate::{Stats, Violation};
use nanorust_index::DenseBitSet;
use nanorust_sim_core::{Check, Prng};
use nanorust_syntax::identity::{self, Change, Item};
use nanorust_syntax::spans::{Positions, Span, item_span, our_spans, rustc_dump_items, rustc_dump_spans};
use nanorust_syntax::{Edition, File, T};
use std::collections::BTreeMap;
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
    let result = check_source(seed, &rustc, &dir, &source, stats)
        .and_then(|()| check_crate_layout(seed, &rustc, &dir, &program, stats))
        .and_then(|()| check_macros(seed, &rustc, &dir, stats))
        .and_then(|()| check_resolution(seed, &rustc, settings.toolchain.nanorust.as_deref(), &settings.work, &dir, stats))
        .and_then(|()| check_std_expansion(seed, &rustc, &dir, &format!("{source}\n{}", assert_program(seed)), stats))
        .and_then(|()| check_cross_crate(seed, &rustc, settings.toolchain.nanorust.as_deref(), &settings.work, &dir, stats));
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

const MACRO_IDENTS: [&str; 6] = ["x", "y", "z", "alpha", "beta", "gamma"];

fn macro_expr(rng: &mut Prng, depth: u32) -> String {
    if depth == 0 || rng.chance(300) {
        return match rng.below(4) {
            0 => format!("{}", rng.below(1000)),
            1 => format!("{}u8", rng.below(200)),
            _ => rng.pick(&MACRO_IDENTS).to_string(),
        };
    }
    let a = macro_expr(rng, depth - 1);
    match rng.below(12) {
        0 => format!("-{a}"),
        1 => format!("!{a}"),
        2 => format!("({a})"),
        3 => format!("{{ {a} }}"),
        4 => format!("f({a}, {})", macro_expr(rng, depth - 1)),
        5 => format!("{a}.len()"),
        6 => format!("({a} as u32)"),
        7 => format!(
            "if {a} {{ {} }} else {{ {} }}",
            macro_expr(rng, depth - 1),
            macro_expr(rng, depth - 1)
        ),
        8 => format!("[{a}, {}]", macro_expr(rng, depth - 1)),
        9 => format!("{a}[{}]", macro_expr(rng, depth - 1)),
        _ => format!(
            "({a} {} {})",
            rng.pick(&["+", "-", "*", "/", "%", "&&", "||", "==", "<", "<<", "&", "|", "^"]),
            macro_expr(rng, depth - 1)
        ),
    }
}

fn macro_ty(rng: &mut Prng) -> String {
    rng.pick(&[
        "u8",
        "Vec<u8>",
        "&'static str",
        "(u8, u16)",
        "[u8; 4]",
        "Option<Box<dyn Fn(u8) -> u8>>",
        "Self",
        "<T as Iterator>::Item",
    ])
    .to_string()
}

fn macro_list(rng: &mut Prng, separator: &str, trailing: bool) -> String {
    let count = rng.between(0, 4);
    let mut out: Vec<String> = (0..count).map(|_| macro_expr(rng, 2)).collect();
    if trailing && count > 0 && rng.chance(500) {
        out.push(String::new());
    }
    out.join(separator)
}

pub fn macro_program(seed: u64) -> String {
    let mut rng = Prng::new(seed ^ 0x6d61_6372_6f73_0001);
    let mut defs = String::new();
    let mut items = String::new();
    let mut body = String::new();
    let templates = rng.between(3, 8);
    for index in 0..templates {
        let name = format!("m{index}");
        let template = rng.below(11);
        let uses = rng.between(1, 3);
        match template {
            0 => {
                defs.push_str(&format!("macro_rules! {name} {{ ($e:expr) => {{ $e * 2 }}; }}\n"));
                for _ in 0..uses {
                    body.push_str(&format!("    let v = {name}!({}) + 1;\n", macro_expr(&mut rng, 3)));
                }
            }
            1 => {
                defs.push_str(&format!("macro_rules! {name} {{ ($($x:expr),* $(,)?) => {{ 0 $(+ $x)* }}; }}\n"));
                for _ in 0..uses {
                    body.push_str(&format!("    let v = {name}![{}];\n", macro_list(&mut rng, ", ", true)));
                }
            }
            2 => {
                defs.push_str(&format!(
                    "macro_rules! {name} {{ ($n:ident, $t:ty) => {{ fn $n(v: $t) -> $t {{ v }} }}; }}\n"
                ));
                for at in 0..uses {
                    items.push_str(&format!("{name}!(g{index}_{at}, {});\n", macro_ty(&mut rng)));
                }
            }
            3 => {
                defs.push_str(&format!(
                    "macro_rules! {name} {{ ($a:ident = $e:expr) => {{ let $a = $e; let _ = $a; }}; }}\n"
                ));
                for _ in 0..uses {
                    body.push_str(&format!(
                        "    {name}!({} = {});\n",
                        rng.pick(&MACRO_IDENTS),
                        macro_expr(&mut rng, 3)
                    ));
                }
            }
            4 => {
                defs.push_str(&format!(
                    "macro_rules! {name} {{ (@acc [$($done:expr),*]) => {{ [$($done),*] }}; (@acc [$($done:expr),*] $head:expr $(, $tail:expr)*) => {{ {name}!(@acc [$($done,)* $head * 2] $($tail),*) }}; ($($x:expr),*) => {{ {name}!(@acc [] $($x),*) }}; }}\n"
                ));
                for _ in 0..uses {
                    body.push_str(&format!("    let v = {name}!({});\n", macro_list(&mut rng, ", ", false)));
                }
            }
            5 => {
                defs.push_str(&format!(
                    "macro_rules! {name} {{ () => {{ 0 }}; ($head:tt $($rest:tt)*) => {{ 1 + {name}!($($rest)*) }}; }}\n"
                ));
                for _ in 0..uses {
                    body.push_str(&format!("    let v = {name}!({});\n", macro_expr(&mut rng, 2)));
                }
            }
            6 => {
                defs.push_str(&format!(
                    "macro_rules! {name} {{ ($p:pat) => {{ match v {{ $p => 1, _ => 0 }} }}; }}\n"
                ));
                for _ in 0..uses {
                    let pattern = rng
                        .pick(&[
                            "Some(x)",
                            "(a, b) | (b, a)",
                            "0..=9",
                            "[first, .., last]",
                            "S { x, .. }",
                            "ref mut y @ 1",
                            "_",
                            "-3",
                        ])
                        .to_string();
                    body.push_str(&format!("    let v = {name}!({pattern});\n"));
                }
            }
            7 => {
                defs.push_str(&format!("macro_rules! {name} {{ ($t:ty) => {{ Vec<$t> }}; }}\n"));
                for _ in 0..uses {
                    body.push_str(&format!("    let v: {name}!({}) = Vec::new();\n", macro_ty(&mut rng)));
                }
            }
            8 => {
                defs.push_str(&format!(
                    "macro_rules! {name} {{ ($( [ $( $x:expr ),* ] );*) => {{ [ $( [ $( $x ),* ] ),* ] }}; }}\n"
                ));
                for _ in 0..uses {
                    let rows = rng.between(0, 3);
                    let rows: Vec<String> = (0..rows).map(|_| format!("[{}]", macro_list(&mut rng, ", ", false))).collect();
                    body.push_str(&format!("    let v = {name}!({});\n", rows.join("; ")));
                }
            }
            9 => {
                defs.push_str(&format!(
                    "macro_rules! {name} {{ ($v:vis $n:ident $b:block) => {{ $v fn $n() $b }}; }}\n"
                ));
                for at in 0..uses {
                    let visibility = rng.pick(&["", "pub", "pub(crate)"]).to_string();
                    items.push_str(&format!(
                        "{name}!({visibility} h{index}_{at} {{ let q = {}; }});\n",
                        macro_expr(&mut rng, 2)
                    ));
                }
            }
            _ => {
                defs.push_str(&format!(
                    "macro_rules! {name} {{ ($($k:ident => $v:expr),* $(,)?) => {{ [$(($k, $v)),*] }}; ($l:literal) => {{ $l }}; }}\n"
                ));
                for _ in 0..uses {
                    if rng.chance(300) {
                        body.push_str(&format!(
                            "    let v = {name}!({});\n",
                            rng.pick(&["1", "\"s\"", "-2", "b'x'", "3.5f32", "true"])
                        ));
                    } else {
                        let count = rng.between(0, 3);
                        let pairs: Vec<String> = (0..count)
                            .map(|_| format!("{} => {}", rng.pick(&MACRO_IDENTS), macro_expr(&mut rng, 2)))
                            .collect();
                        body.push_str(&format!("    let v = {name}!{{{}}};\n", pairs.join(", ")));
                    }
                }
            }
        }
    }
    format!("{defs}{items}fn main() {{\n{body}}}\n")
}

fn check_macros(seed: u64, rustc: &Path, dir: &Path, stats: &mut Stats) -> Result<(), Violation> {
    let source = macro_program(seed);
    std::fs::create_dir_all(dir).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
    let path = dir.join("macros.rs");
    std::fs::write(&path, &source).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
    let output = Command::new(rustc)
        .current_dir(dir)
        .args(["-Zunpretty=expanded", "--edition", "2024", "macros.rs"])
        .output()
        .map_err(|error| violation("SyntaxMacroRustc", seed, error.to_string(), &source))?;
    if output.stdout.is_empty() {
        return Err(violation(
            "SyntaxMacroRustc",
            seed,
            format!(
                "rustc printed no expansion: {}",
                String::from_utf8_lossy(&output.stderr)
                    .lines()
                    .take(3)
                    .collect::<Vec<_>>()
                    .join(" | ")
            ),
            &source,
        ));
    }
    let ours = nanorust_syntax::expand::expand(&source, Edition::E2024)
        .map_err(|error| violation("SyntaxMacroExpand", seed, format!("{error:?}"), &source))?;
    let theirs = nanorust_syntax::expand::comparable_tokens(
        &nanorust_syntax::expand::strip_expanded_header(&String::from_utf8_lossy(&output.stdout)),
        Edition::E2024,
    );
    let mine = nanorust_syntax::expand::comparable_tokens(&ours.source, Edition::E2024);
    if mine != theirs {
        let at = mine
            .iter()
            .zip(&theirs)
            .position(|(a, b)| a != b)
            .unwrap_or(mine.len().min(theirs.len()));
        let window = |tokens: &[(nanorust_syntax::T, String)]| {
            tokens[at.saturating_sub(5)..(at + 6).min(tokens.len())]
                .iter()
                .map(|(_, text)| text.as_str())
                .collect::<Vec<_>>()
                .join(" ")
        };
        return Err(violation(
            "SyntaxMacroExpansion",
            seed,
            format!(
                "macro expansion differs from rustc at token {at}: ours [{}] rustc [{}]",
                window(&mine),
                window(&theirs)
            ),
            &source,
        ));
    }
    stats.programs += 1;
    Ok(())
}

#[derive(Clone)]
struct GenItem {
    module: Vec<usize>,
    name: String,
    kind: &'static str,
}

fn module_path(module: &[usize]) -> String {
    module.iter().map(|index| format!("m{index}")).collect::<Vec<_>>().join("::")
}

fn reference(rng: &mut Prng, from: &[usize], item: &GenItem, imported: &[(String, String)]) -> String {
    if let Some((local, _)) = imported.iter().find(|(_, target)| *target == item.name).filter(|_| rng.chance(600)) {
        return local.clone();
    }
    if item.module == from && rng.chance(500) {
        return if rng.chance(500) {
            item.name.clone()
        } else {
            format!("self::{}", item.name)
        };
    }
    if !from.is_empty() && item.module == from[..from.len() - 1] && rng.chance(500) {
        return format!("super::{}", item.name);
    }
    let path = module_path(&item.module);
    if path.is_empty() {
        format!("crate::{}", item.name)
    } else {
        format!("crate::{path}::{}", item.name)
    }
}

const RESOLUTION_MACROS: &str = "macro_rules! shadow { ($e:expr) => {{ let p = 1u32; let q = 2u32; $e + p * q }} }\nmacro_rules! bind { ($v:ident, $e:expr) => { let $v = $e; } }\n";

fn std_value(rng: &mut Prng, a: &str, b: &str, imports: bool) -> String {
    match rng.below(if imports { 12 } else { 10 }) {
        0 => format!("std::cmp::max({a}, {b})"),
        1 => format!("core::cmp::min({a}, {b})"),
        2 => format!("{{ let v: Vec<u32> = Vec::new(); v.len() as u32 + {a} }}"),
        3 => format!("match Some({a}) {{ Some(v) => v, None => {b} }}"),
        4 => format!("{{ let r: Result<u32, u32> = Ok({a}); match r {{ Ok(v) => v, Err(e) => e }} }}"),
        5 => format!("std::option::Option::Some({a}).unwrap_or({b})"),
        6 => format!("(u32::MAX / 2u32).min({a})"),
        7 => format!(
            "{{ let mut m: std::collections::HashMap<u32, u32> = std::collections::HashMap::new(); m.insert({a}, {b}); m.len() as u32 }}"
        ),
        8 => format!("String::from(\"ab\").len() as u32 + {a}"),
        9 => format!("{{ let o: Option<u32> = None; o.unwrap_or({a}) }}"),
        10 => format!("{{ let mut m: HashMap<u32, u32> = HashMap::new(); m.insert({a}, {b}); m.len() as u32 }}"),
        _ => format!("max({a}, {b})"),
    }
}

fn resolution_program(seed: u64) -> Vec<(String, String)> {
    let mut rng = Prng::new(seed ^ 0x7265_736f_6c76_6501);
    let module_count = rng.between(1, 5) as usize;
    let mut modules: Vec<Vec<usize>> = vec![Vec::new()];
    for index in 0..module_count {
        let parent = modules[rng.index(modules.len())].clone();
        let mut path = parent;
        path.push(index);
        modules.push(path);
    }
    let mut items: Vec<GenItem> = Vec::new();
    for (index, module) in modules.iter().enumerate() {
        for kind in ["tuple", "unit", "named", "enum", "const", "static", "fn"] {
            if rng.chance(700) {
                let name = match kind {
                    "tuple" => format!("S{index}"),
                    "unit" => format!("U{index}"),
                    "named" => format!("N{index}"),
                    "enum" => format!("E{index}"),
                    "const" => format!("K{index}"),
                    "static" => format!("G{index}"),
                    _ => format!("f{index}"),
                };
                items.push(GenItem {
                    module: module.clone(),
                    name,
                    kind,
                });
            }
        }
    }
    let mut out = String::new();
    let mut bodies: Vec<String> = vec![String::new(); modules.len()];
    for (index, module) in modules.iter().enumerate() {
        let mut imported: Vec<(String, String)> = Vec::new();
        let mut text = String::new();
        let std_imports = rng.chance(400);
        if std_imports {
            text.push_str("use std::collections::HashMap;\nuse std::cmp::*;\n");
        }
        if index != 0 && rng.chance(400) {
            text.push_str("use super::*;\n");
        }
        for item in items.iter().filter(|item| item.module != *module) {
            if rng.chance(250) {
                let path = reference(&mut rng, module, item, &[]);
                if rng.chance(300) {
                    let local = format!("r{index}_{}", item.name);
                    text.push_str(&format!("use {path} as {local};\n"));
                    imported.push((local, item.name.clone()));
                } else if !imported.iter().any(|(local, _)| *local == item.name)
                    && !items.iter().any(|other| other.module == *module && other.name == item.name)
                {
                    text.push_str(&format!("use {path};\n"));
                    imported.push((item.name.clone(), item.name.clone()));
                }
            }
        }
        for item in items.iter().filter(|item| item.module == *module) {
            let i = item.name[1..].to_string();
            match item.kind {
                "tuple" => text.push_str(&format!(
                    "pub struct {}(pub u32);\nimpl {} {{ pub fn new(v: u32) -> Self {{ {}(v) }} }}\n",
                    item.name, item.name, item.name
                )),
                "unit" => text.push_str(&format!("pub struct {};\n", item.name)),
                "named" => text.push_str(&format!("pub struct {} {{ pub a: u32 }}\n", item.name)),
                "enum" => text.push_str(&format!("pub enum {} {{ A{i}, B{i}(u32), C{i} {{ x: u32 }} }}\n", item.name)),
                "const" => text.push_str(&format!("pub const {}: u32 = {};\n", item.name, rng.below(100))),
                "static" => text.push_str(&format!("pub static {}: u32 = {};\n", item.name, rng.below(100))),
                _ => {}
            }
        }
        let fns: Vec<GenItem> = items
            .iter()
            .filter(|item| item.module == *module && item.kind == "fn")
            .cloned()
            .collect();
        let mut functions: Vec<String> = fns.iter().map(|item| item.name.clone()).collect();
        if index == 0 {
            functions.push("main".to_string());
        }
        for name in functions {
            let (params, ret) = if name == "main" {
                (String::new(), String::new())
            } else {
                ("p: u32, q: u32".to_string(), " -> u32".to_string())
            };
            let mut body = String::new();
            let mut locals: Vec<String> = if name == "main" {
                Vec::new()
            } else {
                vec!["p".to_string(), "q".to_string()]
            };
            let statements = rng.between(3, 10);
            for counter in 0..statements {
                let local = if !locals.is_empty() && rng.chance(150) {
                    rng.pick(&locals).clone()
                } else {
                    format!("a{counter}")
                };
                let operand = |rng: &mut Prng, locals: &[String]| -> String {
                    if !locals.is_empty() && rng.chance(600) {
                        rng.pick(locals).clone()
                    } else {
                        format!("{}u32", rng.below(50))
                    }
                };
                let item = items[rng.index(items.len().max(1)).min(items.len().saturating_sub(1))].clone();
                if items.is_empty() {
                    break;
                }
                let path = reference(&mut rng, module, &item, &imported);
                let value = match item.kind {
                    "tuple" => {
                        if rng.chance(500) {
                            format!("{path}({}).0", operand(&mut rng, &locals))
                        } else {
                            format!("{path}::new({}).0", operand(&mut rng, &locals))
                        }
                    }
                    "unit" => format!("{{ let _u = {path}; 1u32 }}"),
                    "named" => {
                        if !locals.is_empty() && locals.contains(&"a".to_string()) && rng.chance(500) {
                            format!("{path} {{ a }}.a")
                        } else {
                            format!("{path} {{ a: {} }}.a", operand(&mut rng, &locals))
                        }
                    }
                    "enum" => {
                        let i = item.name[1..].to_string();
                        let scrutinee = format!("{path}::B{i}({})", operand(&mut rng, &locals));
                        if rng.chance(500) {
                            format!("match {scrutinee} {{ {path}::A{i} => 0u32, {path}::B{i}(v) => v, {path}::C{i} {{ x }} => x }}")
                        } else {
                            format!("if let {path}::B{i}(w) = {scrutinee} {{ w }} else {{ 0u32 }}")
                        }
                    }
                    "const" | "static" => path.clone(),
                    _ => format!("{path}({}, {})", operand(&mut rng, &locals), operand(&mut rng, &locals)),
                };
                let value = if rng.chance(350) {
                    let a = operand(&mut rng, &locals);
                    let b = operand(&mut rng, &locals);
                    std_value(&mut rng, &a, &b, std_imports)
                } else {
                    value
                };
                let named = locals.iter().find(|name| name.as_str() != local).cloned();
                let statement = match rng.below(12) {
                    5 | 6 => format!("    let {local} = shadow!({value} + {});\n", operand(&mut rng, &locals)),
                    7 => format!("    bind!({local}, {value});\n"),
                    8 => format!(
                        "    println!(\"{{}} {{}}\", {value}, {});\n    let {local} = {};\n",
                        operand(&mut rng, &locals),
                        operand(&mut rng, &locals)
                    ),
                    9 => match &named {
                        Some(name) => format!("    let {local} = format!(\"{{}}{{{name}}}\", {value}).len() as u32;\n"),
                        None => format!("    let {local} = format!(\"{{}}\", {value}).len() as u32;\n"),
                    },
                    10 => format!(
                        "    assert!({} < {} || true);\n    let {local} = {value};\n",
                        operand(&mut rng, &locals),
                        operand(&mut rng, &locals)
                    ),
                    11 => format!("    let {local} = vec![{value}, {}].len() as u32;\n", operand(&mut rng, &locals)),
                    0 => format!("    let {local} = {{ let inner = {value}; inner }};\n"),
                    1 => format!("    let {local} = (|z: u32| z + {})({value});\n", operand(&mut rng, &locals)),
                    2 => format!("    fn helper{counter}(z: u32) -> u32 {{ z * 2 }}\n    let {local} = helper{counter}({value});\n"),
                    3 => format!("    let mut {local} = 0u32;\n    for i in [1u32, 2] {{ {local} += i + {value}; }}\n"),
                    _ => format!("    let {local} = {value};\n"),
                };
                body.push_str(&statement);
                if !locals.contains(&local) {
                    locals.push(local);
                }
            }
            let tail = if name == "main" {
                String::new()
            } else {
                format!("    {}\n", locals.last().cloned().unwrap_or("0u32".to_string()))
            };
            text.push_str(&format!("pub fn {name}({params}){ret} {{\n{body}{tail}}}\n"));
        }
        bodies[index] = text;
    }
    fn emit_module(
        index: usize,
        modules: &[Vec<usize>],
        bodies: &[String],
        outline: &DenseBitSet<usize>,
        out: &mut String,
        files: &mut Vec<(String, String)>,
    ) {
        out.push_str(&bodies[index]);
        for (child, path) in modules.iter().enumerate() {
            if child != 0 && path.len() == modules[index].len() + 1 && path[..path.len() - 1] == modules[index][..] {
                if outline.contains(child) {
                    out.push_str(&format!("pub mod m{};\n", path[path.len() - 1]));
                    let mut text = String::new();
                    emit_module(child, modules, bodies, outline, &mut text, files);
                    let name: Vec<String> = path.iter().map(|segment| format!("m{segment}")).collect();
                    files.push((format!("{}.rs", name.join("/")), text));
                } else {
                    out.push_str(&format!("pub mod m{} {{\n", path[path.len() - 1]));
                    emit_module(child, modules, bodies, outline, out, files);
                    out.push_str("}\n");
                }
            }
        }
    }
    let mut outline = DenseBitSet::new_empty(modules.len());
    for index in 0..modules.len() {
        if index != 0 && rng.chance(500) {
            outline.insert(index);
        }
    }
    out.push_str(RESOLUTION_MACROS);
    let mut files = Vec::new();
    emit_module(0, &modules, &bodies, &outline, &mut out, &mut files);
    files.insert(0, ("resolve.rs".to_string(), out));
    files
}

fn normalize_rustc_res(res: &str, bindings: &BTreeMap<String, String>) -> String {
    let compact: String = res.split_whitespace().collect::<Vec<_>>().join(" ");
    let compact = compact.trim_start_matches("res:").trim().trim_end_matches(',').to_string();
    if let Some(rest) = compact.strip_prefix("Local(") {
        let hir = rest
            .trim()
            .trim_end_matches(',')
            .trim_end_matches(')')
            .trim()
            .trim_end_matches(',')
            .to_string();
        let key = hir.trim_end_matches(')').to_string();
        return match bindings.iter().find(|(id, _)| id.trim_end_matches(')') == key) {
            Some((_, span)) => format!("local {span}"),
            None => format!("local ? {hir}"),
        };
    }
    if compact.starts_with("PrimTy(") {
        let words: Vec<&str> = compact
            .split(|c: char| !c.is_alphanumeric())
            .filter(|word| !word.is_empty())
            .collect();
        return format!("prim {}", words.last().unwrap_or(&""));
    }
    if compact.starts_with("SelfTy") {
        return "self".to_string();
    }
    if compact == "Err" {
        return "err".to_string();
    }
    if let Some(rest) = compact.strip_prefix("Def(") {
        let Some(def_at) = rest.find("DefId(") else { return compact };
        let kind_text = rest[..def_at].trim().trim_end_matches(',');
        let kind: String = if kind_text.starts_with("Ctor") {
            kind_text
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect::<String>()
                .replace(",)", ")")
        } else {
            kind_text.split([' ', '{']).next().unwrap_or("").to_string()
        };
        let def = &rest[def_at + 6..];
        let crate_index: u32 = def.split(':').next().unwrap_or("1").parse().unwrap_or(1);
        let path = def.split(" ~ ").nth(1).unwrap_or("");
        let path = path.split(')').next().unwrap_or("");
        let path = if crate_index != 0 {
            let krate = path.split('[').next().unwrap_or("");
            match path.find(']') {
                Some(at) => format!("{krate}{}", &path[at + 1..]),
                None => krate.to_string(),
            }
        } else {
            match path.find("]::") {
                Some(at) => path[at + 3..].to_string(),
                None => String::new(),
            }
        };
        let path = path.trim_end_matches("::{constructor#0}");
        return format!("{kind} {path}");
    }
    compact
}

const MACRO_BINDING: &str = "pattern written by a macro";

fn rustc_resolutions(dump: &str) -> (Vec<(String, String)>, BTreeMap<String, String>) {
    let lines: Vec<&str> = dump.lines().collect();
    let indent = |line: &str| line.len() - line.trim_start().len();
    let field = |start: usize, base: usize, name: &str| -> Option<String> {
        let mut at = start + 1;
        while at < lines.len() {
            let line = lines[at];
            let depth = indent(line);
            if depth == base && line.trim_start().starts_with('}') {
                return None;
            }
            if depth == base + 4 && line.trim_start().starts_with(&format!("{name}:")) {
                let mut text = line.trim().to_string();
                if !line.trim_end().ends_with(',') {
                    let mut next = at + 1;
                    while next < lines.len() {
                        text.push(' ');
                        text.push_str(lines[next].trim());
                        if indent(lines[next]) == base + 4 {
                            break;
                        }
                        next += 1;
                    }
                }
                return Some(text);
            }
            at += 1;
        }
        None
    };
    let span_of = |text: &str| -> Option<String> {
        let text = text.trim_start_matches("span:").trim().trim_end_matches(',');
        if !text.ends_with("(#0)") {
            return None;
        }
        let body = text.trim_end_matches("(#0)").trim();
        let mut parts = body.rsplitn(4, ':');
        let hi_col = parts.next()?.trim();
        let hi_line = parts.next()?.trim();
        let lo_col = parts.next()?.trim();
        let (file, lo_line) = parts.next()?.rsplit_once(':')?;
        Some(format!("{}:{}:{lo_col}-{hi_line}:{hi_col}", file.trim(), lo_line.trim()))
    };
    let mut paths = Vec::new();
    let mut bindings = BTreeMap::new();
    for (at, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        let base = indent(line);
        if trimmed.ends_with("Path {")
            && !trimmed.starts_with("prefix")
            && let (Some(span), Some(res)) = (field(at, base, "span").as_deref().and_then(span_of), field(at, base, "res"))
            && !res.contains("PerNS")
        {
            paths.push((span, res));
        }
        if trimmed.ends_with("Pat {")
            && let (Some(hir), Some(kind), Some(span)) = (
                field(at, base, "hir_id"),
                field(at, base, "kind"),
                field(at, base, "span").as_deref().and_then(span_of),
            )
            && kind.starts_with("kind: Binding")
        {
            let id = hir.trim_start_matches("hir_id:").trim().trim_end_matches(',').to_string();
            bindings.insert(id, span.split('-').next().unwrap_or("").to_string());
        } else if trimmed.ends_with("Pat {")
            && let (Some(hir), Some(kind)) = (field(at, base, "hir_id"), field(at, base, "kind"))
            && kind.starts_with("kind: Binding")
        {
            let id = hir.trim_start_matches("hir_id:").trim().trim_end_matches(',').to_string();
            bindings.insert(id, MACRO_BINDING.to_string());
        }
    }
    (paths, bindings)
}

static STANDARD_RECORDS: std::sync::OnceLock<Result<Vec<Vec<u8>>, String>> = std::sync::OnceLock::new();

fn standard_records(rustc: &Path, plugin: &Path, work: &Path) -> &'static Result<Vec<Vec<u8>>, String> {
    STANDARD_RECORDS.get_or_init(|| {
        let dir = work.join("syntax-standard-records");
        let out = dir.join("records");
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&out).map_err(|error| error.to_string())?;
        std::fs::write(dir.join("main.rs"), "fn main() {}\n").map_err(|error| error.to_string())?;
        let output = Command::new(rustc)
            .current_dir(&dir)
            .args(["--edition", "2024", "--crate-type", "bin", "main.rs", "-o", "main"])
            .arg(format!("-Zcodegen-backend={}", plugin.display()))
            .env("NANORUST_EXPORT", &out)
            .env("NANORUST_EXPORT_EXTERN", "core,alloc,std")
            .env_remove("NANORUST_CANARY")
            .output()
            .map_err(|error| error.to_string())?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr)
                .lines()
                .take(3)
                .collect::<Vec<_>>()
                .join(" | "));
        }
        let mut records = Vec::new();
        for entry in std::fs::read_dir(&out).map_err(|error| error.to_string())? {
            let path = entry.map_err(|error| error.to_string())?.path();
            let name = path.file_name().map(|name| name.to_string_lossy().into_owned()).unwrap_or_default();
            if ["core-", "alloc-", "std-"].iter().any(|prefix| name.starts_with(prefix)) {
                records.push(std::fs::read(&path).map_err(|error| error.to_string())?);
            }
        }
        if records.len() != 3 {
            return Err(format!("expected core, alloc and std records, found {}", records.len()));
        }
        Ok(records)
    })
}

fn check_resolution(seed: u64, rustc: &Path, plugin: Option<&Path>, work: &Path, dir: &Path, stats: &mut Stats) -> Result<(), Violation> {
    let Some(plugin) = plugin else {
        stats
            .skipped
            .insert("syntax resolve: no nanorust plugin for standard library records".to_string());
        return Ok(());
    };
    let records = standard_records(rustc, plugin, work)
        .as_ref()
        .map_err(|error| violation("SyntaxResolveRecords", seed, error.clone(), ""))?;
    let blobs: Vec<&[u8]> = records.iter().map(|record| record.as_slice()).collect();
    let world = nanorust_resolve::World::new(&blobs, &[], Edition::E2024)
        .map_err(|error| violation("SyntaxResolveRecords", seed, format!("{error:?}"), ""))?;
    if !world.has_prelude() {
        return Err(violation(
            "SyntaxResolveRecords",
            seed,
            "std records carry no rust_2024 prelude".to_string(),
            "",
        ));
    }
    let library = standard_library(rustc);
    if library.is_empty() {
        stats.skipped.insert("syntax resolve: no rust-src in the sysroot".to_string());
        return Ok(());
    }
    let program = resolution_program(seed);
    let source: String = program.iter().map(|(path, text)| format!("// {path}\n{text}")).collect();
    let _ = std::fs::remove_dir_all(dir);
    for (path, text) in &program {
        let target = dir.join(path);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
        }
        std::fs::write(&target, text).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
    }
    let root = dir.join("resolve.rs").to_string_lossy().into_owned();
    let combined = nanorust_syntax::crate_table::inline_crate(&root, Edition::E2024, &mut Disk)
        .map_err(|error| violation("SyntaxResolveCrate", seed, format!("{error:?}"), &source))?;
    if combined.files.len() != program.len() {
        return Err(violation(
            "SyntaxResolveCrate",
            seed,
            format!("inlined {} files, the program has {}", combined.files.len(), program.len()),
            &source,
        ));
    }
    let prefix = format!("{}/", dir.to_string_lossy());
    let names: Vec<String> = combined
        .files
        .iter()
        .map(|path| path.strip_prefix(&prefix).unwrap_or(path).to_string())
        .collect();
    let texts: Vec<&str> = names
        .iter()
        .map(|name| {
            program
                .iter()
                .find(|(path, _)| path == name)
                .map(|(_, text)| text.as_str())
                .unwrap_or("")
        })
        .collect();
    let positions: Vec<Positions> = texts.iter().map(|text| Positions::new(text)).collect();
    let place = |at: u32| -> Option<(String, u32, u32)> {
        let (file, offset) = combined.locate(at)?;
        let (line, col) = positions[file as usize].line_col(texts[file as usize], offset);
        Some((names[file as usize].clone(), line, col))
    };
    let output = Command::new(rustc)
        .current_dir(dir)
        .args(["-Zunpretty=hir-tree", "--edition", "2024", "resolve.rs"])
        .output()
        .map_err(|error| violation("SyntaxResolveRustc", seed, error.to_string(), &source))?;
    let stderr = String::from_utf8_lossy(&output.stderr);
    if stderr.contains("error[E04") || output.stdout.is_empty() {
        return Err(violation(
            "SyntaxResolveRustc",
            seed,
            format!(
                "rustc does not resolve the program: {}",
                stderr.lines().take(3).collect::<Vec<_>>().join(" | ")
            ),
            &source,
        ));
    }
    let (theirs, bindings) = rustc_resolutions(&String::from_utf8_lossy(&output.stdout));
    let options = nanorust_syntax::expand::Options {
        edition: Edition::E2024,
        file_name: "resolve.rs",
        crate_name: "resolve",
        cfg: &rustc_cfg(rustc),
        env: Some(&[]),
        library: Some(library),
        read: None,
    };
    let whole = nanorust_syntax::expand::expand_with(&combined.text, &options)
        .map_err(|error| violation("SyntaxResolveExpand", seed, format!("{error:?}"), &source))?;
    let split = nanorust_syntax::crate_expand::expand_crate(&combined, &options, 4)
        .map_err(|error| violation("SyntaxCrateExpand", seed, format!("{error:?}"), &source))?;
    if !split.split {
        return Err(violation(
            "SyntaxCrateExpand",
            seed,
            "the crate fell back to one whole-crate expansion".to_string(),
            &source,
        ));
    }
    let expansion = split.expansion;
    let split_tokens = nanorust_syntax::expand::comparable_tokens(&expansion.source, Edition::E2024);
    let whole_tokens = nanorust_syntax::expand::comparable_tokens(&whole.source, Edition::E2024);
    if split_tokens != whole_tokens {
        let at = split_tokens
            .iter()
            .zip(&whole_tokens)
            .position(|(a, b)| a != b)
            .unwrap_or(split_tokens.len().min(whole_tokens.len()));
        return Err(violation(
            "SyntaxCrateExpand",
            seed,
            format!(
                "per-file expansion differs from the whole-crate expansion at token {at}: {:?} vs {:?}",
                split_tokens.get(at),
                whole_tokens.get(at)
            ),
            &source,
        ));
    }
    let mut file = File::default();
    if let Some(error) = file.parse(&expansion.source, Edition::E2024) {
        return Err(violation(
            "SyntaxResolveExpand",
            seed,
            format!("expanded program does not parse: {} at token {}", error.what, error.token),
            &source,
        ));
    }
    if !expansion.unsupported.is_empty() || !expansion.origins_exact || expansion.origins.len() + 1 != file.tokens.kind.len() {
        return Err(violation(
            "SyntaxResolveExpand",
            seed,
            format!(
                "expansion unusable for resolution: unsupported {:?}, exact origins {}, {} origins for {} tokens",
                expansion.unsupported,
                expansion.origins_exact,
                expansion.origins.len(),
                file.tokens.kind.len() - 1
            ),
            &source,
        ));
    }
    let input = nanorust_syntax::resolve::Input {
        source: &expansion.source,
        tokens: &file.tokens,
        ast: &file.ast,
        edition: Edition::E2024,
        contexts: &expansion.contexts,
    };
    let mut ours = Vec::new();
    nanorust_syntax::resolve::resolve(&input, &world, &mut ours);
    let mut mine: BTreeMap<String, String> = BTreeMap::new();
    for resolution in &ours {
        let lo = resolution.token_lo as usize;
        let last = resolution.token_hi as usize - 1;
        if expansion.contexts[lo] != 0 || expansion.contexts[last] != 0 {
            continue;
        }
        let width = file.tokens.end[last] - file.tokens.start[last];
        let (Some((name, lo_line, lo_col)), Some((_, hi_line, hi_col))) =
            (place(expansion.origins[lo]), place(expansion.origins[last] + width - 1))
        else {
            continue;
        };
        let hi_col = hi_col + 1;
        let res = match &resolution.res {
            nanorust_syntax::resolve::Res::Def(kind, path) => format!("{kind} {path}"),
            nanorust_syntax::resolve::Res::Local(token)
                if *token > 0
                    && expansion.contexts[*token as usize] == 0
                    && expansion.contexts[*token as usize - 1] != 0
                    && expansion.contexts.get(*token as usize + 1).is_some_and(|context| *context != 0) =>
            {
                format!("local {MACRO_BINDING}")
            }
            nanorust_syntax::resolve::Res::Local(token) if expansion.contexts[*token as usize] == 0 => {
                match place(expansion.origins[*token as usize]) {
                    Some((name, line, col)) => format!("local {name}:{line}:{col}"),
                    None => "local outside the program".to_string(),
                }
            }
            nanorust_syntax::resolve::Res::Local(_) => "local inside a macro".to_string(),
            nanorust_syntax::resolve::Res::Prim(name) => format!("prim {name}"),
            nanorust_syntax::resolve::Res::SelfTy => "self".to_string(),
            nanorust_syntax::resolve::Res::Extern(_, kind, path) => format!("{kind} {}", path.trim_end_matches("::{constructor#0}")),
            nanorust_syntax::resolve::Res::Err => "err".to_string(),
        };
        mine.insert(format!("{name}:{lo_line}:{lo_col}-{hi_line}:{hi_col}"), res);
    }
    let mut compared = 0u64;
    for (span, res) in &theirs {
        let expected = normalize_rustc_res(res, &bindings);
        match mine.get(span) {
            Some(found) if *found == expected => compared += 1,
            Some(found) => {
                return Err(violation(
                    "SyntaxResolve",
                    seed,
                    format!("path at {span} resolves to {found}, rustc says {expected}"),
                    &source,
                ));
            }
            None => {
                return Err(violation(
                    "SyntaxResolve",
                    seed,
                    format!("no resolution for the path at {span}; rustc says {expected}"),
                    &source,
                ));
            }
        }
    }
    if compared < 8 {
        return Err(violation(
            "SyntaxResolveOracle",
            seed,
            format!("only {compared} rustc paths compared; the hir-tree reader or the generator broke"),
            &source,
        ));
    }
    stats.programs += 1;
    Ok(())
}

static STANDARD_LIBRARY: std::sync::OnceLock<nanorust_syntax::expand::Library> = std::sync::OnceLock::new();

static RUSTC_CFG: std::sync::OnceLock<Vec<(String, Option<String>)>> = std::sync::OnceLock::new();

fn rustc_cfg(rustc: &Path) -> Vec<(&'static str, Option<&'static str>)> {
    let entries = RUSTC_CFG.get_or_init(|| {
        let Ok(output) = Command::new(rustc).args(["--print", "cfg"]).output() else {
            return Vec::new();
        };
        if !output.status.success() {
            return Vec::new();
        }
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter_map(|line| {
                let line = line.trim();
                if line.is_empty() {
                    return None;
                }
                if let Some((key, value)) = line.split_once('=') {
                    let unquoted = value.trim().trim_matches('"').to_string();
                    Some((key.trim().to_string(), Some(unquoted)))
                } else {
                    Some((line.to_string(), None))
                }
            })
            .collect()
    });
    if entries.is_empty() {
        return nanorust_syntax::expand::HOST_CFG.to_vec();
    }
    entries.iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect()
}

fn standard_library(rustc: &Path) -> &'static nanorust_syntax::expand::Library {
    STANDARD_LIBRARY.get_or_init(|| {
        let sysroot = Command::new(rustc)
            .args(["--print", "sysroot"])
            .output()
            .map(|output| String::from_utf8_lossy(&output.stdout).trim().to_string())
            .unwrap_or_default();
        let mut library = nanorust_syntax::expand::Library::default();
        for krate in nanorust_syntax::expand::STANDARD_CRATES {
            let root = format!("{sysroot}/lib/rustlib/src/rust/library/{krate}/src");
            let mut stack = vec![root.clone()];
            let mut files = Vec::new();
            while let Some(dir) = stack.pop() {
                let Ok(entries) = std::fs::read_dir(&dir) else { continue };
                for entry in entries.flatten() {
                    let path = entry.path();
                    if path.is_dir() {
                        stack.push(path.to_string_lossy().into_owned());
                    } else if path.extension().is_some_and(|extension| extension == "rs") {
                        files.push(path.to_string_lossy().into_owned());
                    }
                }
            }
            files.sort();
            for path in files {
                let Ok(source) = std::fs::read_to_string(&path) else { continue };
                if source.contains("macro") {
                    library.add_source(krate, &nanorust_syntax::expand::module_of(&path[root.len() + 1..]), &source);
                }
            }
        }
        library
    })
}

fn assert_expression(rng: &mut Prng, depth: u32) -> String {
    const NAMES: [&str; 6] = ["alpha", "beta_value", "gamma", "self.delta", "config.rounds_max", "queue"];
    const METHODS: [&str; 5] = ["len", "is_empty", "contains", "iter_count", "starts_with"];
    if depth == 0 || rng.chance(250) {
        return match rng.below(5) {
            0 => format!("{}u32", rng.below(1000)),
            1 => "\"text\"".to_string(),
            2 => "module::Item::LIMIT_MAX".to_string(),
            _ => rng.pick(&NAMES).to_string(),
        };
    }
    let sub = |rng: &mut Prng| assert_expression(rng, depth - 1);
    match rng.below(16) {
        0 => format!(
            "{}({}, {})",
            rng.pick(&["check", "module::verify", "Item::new"]),
            sub(rng),
            sub(rng)
        ),
        1 | 2 => {
            let receiver = sub(rng);
            let method = rng.pick(&METHODS).to_string();
            let argument = sub(rng);
            format!("{receiver}.{method}({argument})")
        }
        3 => format!("{}.field", sub(rng)),
        4 => format!("{}[{}]", sub(rng), sub(rng)),
        5 => format!("&{}", sub(rng)),
        6 => format!("!({})", sub(rng)),
        7 => format!("({} as u64)", sub(rng)),
        8 => format!("({}, {})", sub(rng), sub(rng)),
        9 => format!("[{}, {}, {}]", sub(rng), sub(rng), sub(rng)),
        10 => format!("{}.iter().all(|(entry, _)| entry != {})", sub(rng), sub(rng)),
        11 => format!("Point {{ x: {}, y }}", sub(rng)),
        12 => format!("({}..={}).contains(&{})", sub(rng), sub(rng), sub(rng)),
        13 => format!("matches!({}, Some(_) | None)", sub(rng)),
        _ => {
            let operator = rng.pick(&["&&", "||", "==", "<", "+", "*"]).to_string();
            if operator == "==" || operator == "<" {
                format!("({} {operator} {})", sub(rng), sub(rng))
            } else {
                format!("{} {operator} {}", sub(rng), sub(rng))
            }
        }
    }
}

fn assert_program(seed: u64) -> String {
    let mut rng = Prng::new(seed ^ 0x6173_7365_7274_0001);
    let mut out = String::from("#[allow(unused)]\nfn nanorust_asserts() {\n");
    for _ in 0..rng.between(4, 10) {
        let depth = rng.between(2, 6) as u32;
        out.push_str(&format!("    assert!({});\n", assert_expression(&mut rng, depth)));
    }
    out.push_str("}\n");
    out
}

fn check_std_expansion(seed: u64, rustc: &Path, dir: &Path, source: &str, stats: &mut Stats) -> Result<(), Violation> {
    let library = standard_library(rustc);
    if library.is_empty() {
        stats.skipped.insert("syntax std expansion: no rust-src in the sysroot".to_string());
        return Ok(());
    }
    std::fs::create_dir_all(dir).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
    std::fs::write(dir.join("program.rs"), source).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
    let output = Command::new(rustc)
        .current_dir(dir)
        .args(["-Zunpretty=expanded", "--edition", "2024", "program.rs"])
        .output()
        .map_err(|error| violation("SyntaxStdRustc", seed, error.to_string(), source))?;
    if output.stdout.is_empty() {
        return Err(violation(
            "SyntaxStdRustc",
            seed,
            format!(
                "rustc printed no expansion: {}",
                String::from_utf8_lossy(&output.stderr).lines().next().unwrap_or("")
            ),
            source,
        ));
    }
    let options = nanorust_syntax::expand::Options {
        edition: Edition::E2024,
        file_name: "program.rs",
        crate_name: "program",
        cfg: &rustc_cfg(rustc),
        env: Some(&[]),
        library: Some(library),
        read: None,
    };
    let ours = nanorust_syntax::expand::expand_with(source, &options)
        .map_err(|error| violation("SyntaxStdExpand", seed, format!("{error:?}"), source))?;
    if !ours.unsupported.is_empty() {
        return Err(violation(
            "SyntaxStdExpand",
            seed,
            format!("unsupported builtins: {:?}", ours.unsupported),
            source,
        ));
    }
    let theirs = nanorust_syntax::expand::comparable_tokens(
        &nanorust_syntax::expand::strip_expanded_header(&String::from_utf8_lossy(&output.stdout)),
        Edition::E2024,
    );
    let mine = nanorust_syntax::expand::comparable_tokens(&ours.source, Edition::E2024);
    if mine != theirs {
        let at = mine
            .iter()
            .zip(&theirs)
            .position(|(a, b)| a != b)
            .unwrap_or(mine.len().min(theirs.len()));
        let window = |tokens: &[(nanorust_syntax::T, String)]| {
            tokens[at.saturating_sub(5)..(at + 6).min(tokens.len())]
                .iter()
                .map(|(_, text)| text.as_str())
                .collect::<Vec<_>>()
                .join(" ")
        };
        return Err(violation(
            "SyntaxStdExpansion",
            seed,
            format!(
                "std macro expansion differs from rustc at token {at}: ours [{}] rustc [{}]",
                window(&mine),
                window(&theirs)
            ),
            source,
        ));
    }
    let mut final_tokens = nanorust_syntax::Tokens::default();
    nanorust_syntax::lex(&ours.source, Edition::E2024, &mut final_tokens);
    if !ours.origins_exact || ours.origins.len() + 1 != final_tokens.kind.len() || ours.contexts.len() != ours.origins.len() {
        return Err(violation(
            "SyntaxStdOrigins",
            seed,
            format!(
                "{} origins for {} expanded tokens (exact: {})",
                ours.origins.len(),
                final_tokens.kind.len() - 1,
                ours.origins_exact
            ),
            source,
        ));
    }
    for at in 0..ours.origins.len() {
        let text = &ours.source[final_tokens.start[at] as usize..final_tokens.end[at] as usize];
        let origin = ours.origins[at] as usize;
        let context = ours.contexts[at] as usize;
        if origin > source.len() || context >= ours.context_info.len() {
            return Err(violation(
                "SyntaxStdOrigins",
                seed,
                format!("token {at} '{text}' has origin {origin} context {context} out of range"),
                source,
            ));
        }
        let fine = if context == 0 {
            source[origin..].starts_with(text)
                || text == "!"
                || text == "format_args"
                || matches!(text, "(" | ")")
                || source[origin..].starts_with('"')
                || source[origin..].starts_with("r\"")
                || source[origin..].starts_with("r#")
        } else {
            let mut top = context;
            while ours.context_info[top].parent != 0 {
                top = ours.context_info[top].parent as usize;
            }
            let call = &ours.context_info[top];
            source[origin..].starts_with(text)
                || call.call_site as usize == origin
                    && source[origin..].starts_with(call.name.split("::").find(|segment| !segment.is_empty()).unwrap_or(""))
        };
        if !fine {
            return Err(violation(
                "SyntaxStdOrigins",
                seed,
                format!(
                    "token {at} '{text}' (context {context}) maps to source offset {origin}: '{}'",
                    source[origin..].chars().take(24).collect::<String>()
                ),
                source,
            ));
        }
    }
    stats.programs += 1;
    Ok(())
}

fn check_cross_crate(seed: u64, rustc: &Path, plugin: Option<&Path>, work: &Path, dir: &Path, stats: &mut Stats) -> Result<(), Violation> {
    let standard = standard_library(rustc);
    if standard.is_empty() {
        return Ok(());
    }
    let program = macro_program(seed);
    let main_at = program.find("fn main()").unwrap_or(program.len());
    let mut lib = String::new();
    let mut bin = String::from("use genlib::*;\n");
    let mut rng = Prng::new(seed ^ 0x6372_6f73_7363_7201);
    for line in program[..main_at].lines() {
        if line.starts_with("macro_rules!") {
            lib.push_str("#[macro_export]\n");
            lib.push_str(line);
            lib.push('\n');
        } else {
            bin.push_str(line);
            bin.push('\n');
        }
    }
    lib.push_str("pub fn f(a: u32, b: u32) -> u32 { a.wrapping_add(b) }\n");
    let mut body = program[main_at..].to_string();
    for index in 0..10 {
        let name = format!("    let v = m{index}!");
        if rng.chance(500) {
            body = body.replace(&name, &format!("    let v = genlib::m{index}!"));
        }
    }
    bin.push_str(&body);
    std::fs::create_dir_all(dir).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
    std::fs::write(dir.join("genlib.rs"), &lib).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
    std::fs::write(dir.join("crossbin.rs"), &bin).map_err(|error| violation("SyntaxCrateIo", seed, error.to_string(), ""))?;
    let records = dir.join("genlib-records");
    let _ = std::fs::remove_dir_all(&records);
    let mut build = Command::new(rustc);
    build.current_dir(dir).args([
        "--crate-type",
        "rlib",
        "--crate-name",
        "genlib",
        "--edition",
        "2024",
        "genlib.rs",
        "--out-dir",
        ".",
    ]);
    if let Some(plugin) = plugin {
        build
            .arg(format!("-Zcodegen-backend={}", plugin.display()))
            .env("NANORUST_EXPORT", &records)
            .env_remove("NANORUST_EXPORT_EXTERN")
            .env_remove("NANORUST_CANARY");
    }
    let built = build
        .output()
        .map_err(|error| violation("SyntaxCrossRustc", seed, error.to_string(), &lib))?;
    if !built.status.success() {
        return Err(violation(
            "SyntaxCrossRustc",
            seed,
            format!(
                "rustc rejects the macro library: {}",
                String::from_utf8_lossy(&built.stderr).lines().next().unwrap_or("")
            ),
            &lib,
        ));
    }
    let output = Command::new(rustc)
        .current_dir(dir)
        .args([
            "-Zunpretty=expanded",
            "--edition",
            "2024",
            "--extern",
            "genlib=libgenlib.rlib",
            "crossbin.rs",
        ])
        .output()
        .map_err(|error| violation("SyntaxCrossRustc", seed, error.to_string(), &bin))?;
    if output.stdout.is_empty() {
        return Err(violation(
            "SyntaxCrossRustc",
            seed,
            format!(
                "rustc printed no expansion: {}",
                String::from_utf8_lossy(&output.stderr).lines().next().unwrap_or("")
            ),
            &bin,
        ));
    }
    let mut library = standard.clone();
    let exported = lib.matches("#[macro_export]").count();
    match plugin {
        Some(plugin) => {
            let standard_records = standard_records(rustc, plugin, work)
                .as_ref()
                .map_err(|error| violation("SyntaxResolveRecords", seed, error.clone(), ""))?;
            let mut blobs: Vec<Vec<u8>> = standard_records.clone();
            for entry in std::fs::read_dir(&records).map_err(|error| violation("SyntaxCrossRecords", seed, error.to_string(), &lib))? {
                let path = entry
                    .map_err(|error| violation("SyntaxCrossRecords", seed, error.to_string(), &lib))?
                    .path();
                if path.file_name().is_some_and(|name| name.to_string_lossy().starts_with("genlib-")) {
                    blobs.push(std::fs::read(&path).map_err(|error| violation("SyntaxCrossRecords", seed, error.to_string(), &lib))?);
                }
            }
            let slices: Vec<&[u8]> = blobs.iter().map(Vec::as_slice).collect();
            let world = nanorust_resolve::World::new(&slices, &["genlib"], Edition::E2024)
                .map_err(|error| violation("SyntaxCrossRecords", seed, format!("{error:?}"), &lib))?;
            let loaded = nanorust_resolve::load_macros(&world, &mut library, &mut |file| std::fs::read_to_string(dir.join(file)).ok());
            if loaded != exported {
                return Err(violation(
                    "SyntaxCrossRecords",
                    seed,
                    format!("loaded {loaded} macros from genlib's record, the library exports {exported}"),
                    &lib,
                ));
            }
        }
        None => {
            library.add_source("genlib", "", &lib);
        }
    }
    let options = nanorust_syntax::expand::Options {
        edition: Edition::E2024,
        file_name: "crossbin.rs",
        crate_name: "crossbin",
        cfg: &rustc_cfg(rustc),
        env: Some(&[]),
        library: Some(&library),
        read: None,
    };
    let ours = nanorust_syntax::expand::expand_with(&bin, &options)
        .map_err(|error| violation("SyntaxCrossExpand", seed, format!("{error:?}"), &bin))?;
    let theirs = nanorust_syntax::expand::comparable_tokens(
        &nanorust_syntax::expand::strip_expanded_header(&String::from_utf8_lossy(&output.stdout)),
        Edition::E2024,
    );
    let mine = nanorust_syntax::expand::comparable_tokens(&ours.source, Edition::E2024);
    if mine != theirs {
        let at = mine
            .iter()
            .zip(&theirs)
            .position(|(a, b)| a != b)
            .unwrap_or(mine.len().min(theirs.len()));
        let window = |tokens: &[(nanorust_syntax::T, String)]| {
            tokens[at.saturating_sub(5)..(at + 6).min(tokens.len())]
                .iter()
                .map(|(_, text)| text.as_str())
                .collect::<Vec<_>>()
                .join(" ")
        };
        return Err(violation(
            "SyntaxCrossExpansion",
            seed,
            format!(
                "cross-crate expansion differs from rustc at token {at}: ours [{}] rustc [{}]",
                window(&mine),
                window(&theirs)
            ),
            &bin,
        ));
    }
    stats.programs += 1;
    Ok(())
}
