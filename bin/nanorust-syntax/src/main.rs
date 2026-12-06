use nanorust_syntax::spans::{Span, category_name, our_spans, rustc_dump_spans};
use nanorust_syntax::{Edition, File, crate_table, identity};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

pub const STACK_BYTES: usize = 512 << 20;

fn read_list(path: &str) -> Vec<(String, Edition)> {
    let text = std::fs::read_to_string(path).expect("list");
    text.lines()
        .filter_map(|line| {
            let mut fields = line.split('\t');
            let file = fields.next()?.to_string();
            let edition = fields.next().and_then(Edition::parse).unwrap_or(Edition::E2021);
            let status = fields.next().unwrap_or("0");
            if status != "0" {
                return None;
            }
            Some((file, edition))
        })
        .collect()
}

fn in_threads<F: Fn(usize) + Sync>(count: usize, jobs: usize, work: F) {
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            std::thread::Builder::new()
                .stack_size(STACK_BYTES)
                .spawn_scoped(scope, || {
                    loop {
                        let index = next.fetch_add(1, Ordering::Relaxed);
                        if index >= count {
                            return;
                        }
                        work(index);
                    }
                })
                .expect("spawn");
        }
    });
}

fn describe(source: &str, file: &File) -> String {
    let error = file.ast.error.expect("error");
    let token = error.token as usize;
    let offset = file.tokens.start.get(token).copied().unwrap_or(source.len() as u32);
    let positions = nanorust_syntax::spans::Positions::new(source);
    let (line, col) = positions.line_col(source, offset);
    format!("{line}:{col}: {}", error.what)
}

fn rustc_spans(path: &str, edition: Edition) -> Result<Vec<Span>, String> {
    let edition = match edition {
        Edition::E2015 => "2015",
        Edition::E2018 => "2018",
        Edition::E2021 => "2021",
        Edition::E2024 => "2024",
    };
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let output = Command::new(rustc)
        .args(["-Zunpretty=ast-tree", "-Zparse-crate-root-only", "--edition", edition, path])
        .output()
        .map_err(|error| error.to_string())?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).lines().next().unwrap_or("").to_string());
    }
    let text = String::from_utf8_lossy(&output.stdout);
    let mut spans = Vec::new();
    rustc_dump_spans(&text, &mut spans);
    Ok(spans)
}

pub const COMPARE_BYTES_MAX: usize = 400_000;

fn compare(path: &str, edition: Edition, verbose: bool) -> Result<usize, String> {
    let source = std::fs::read_to_string(path).map_err(|error| error.to_string())?;
    if source.len() > COMPARE_BYTES_MAX {
        return Ok(0);
    }
    let mut file = File::default();
    if file.parse(&source, edition).is_some() {
        return Err(format!("parse error {}", describe(&source, &file)));
    }
    let mut ours = Vec::new();
    our_spans(&source, &file.tokens, &file.ast, &mut ours);
    ours.retain(|span| span.category != 4);
    let mut theirs = rustc_spans(path, edition)?;
    theirs.retain(|span| span.category != 4);
    if ours == theirs {
        return Ok(ours.len());
    }
    let mut missing = Vec::new();
    let mut extra = Vec::new();
    let (mut a, mut b) = (0, 0);
    while a < ours.len() || b < theirs.len() {
        if b >= theirs.len() || (a < ours.len() && ours[a] < theirs[b]) {
            extra.push(ours[a]);
            a += 1;
        } else if a >= ours.len() || theirs[b] < ours[a] {
            missing.push(theirs[b]);
            b += 1;
        } else {
            a += 1;
            b += 1;
        }
    }
    let show = |span: &Span| {
        format!(
            "{} {}:{}-{}:{}",
            category_name(span.category),
            span.lo_line,
            span.lo_col,
            span.hi_line,
            span.hi_col
        )
    };
    let limit = if verbose { 40 } else { 3 };
    let mut text = format!("spans differ: {} only rustc, {} only ours", missing.len(), extra.len());
    for span in missing.iter().take(limit) {
        text.push_str(&format!("\n  rustc {}", show(span)));
    }
    for span in extra.iter().take(limit) {
        text.push_str(&format!("\n  ours  {}", show(span)));
    }
    Err(text)
}

struct Disk;

impl crate_table::Sources for Disk {
    fn read(&mut self, path: &str) -> Option<Vec<u8>> {
        std::fs::read(path).ok()
    }

    fn exists(&mut self, path: &str) -> bool {
        std::path::Path::new(path).is_file()
    }
}

fn crate_files(root: &str, edition: Edition) -> Result<usize, String> {
    let table = crate_table::build(root, edition, "", &mut Disk).map_err(|error| format!("{error:?}"))?;
    let ours: std::collections::BTreeSet<String> = table
        .files
        .iter()
        .filter(|file| file.present)
        .map(|file| crate_table::normalize(&file.path))
        .collect();
    let ours_rs = ours.iter().filter(|path| path.ends_with(".rs")).count();
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let out = std::env::temp_dir().join(format!(
        "nanorust-syntax-{}-{}.d",
        std::process::id(),
        crate_table::identity_of(root, edition, "") as u64
    ));
    let edition_text = match edition {
        Edition::E2015 => "2015",
        Edition::E2018 => "2018",
        Edition::E2021 => "2021",
        Edition::E2024 => "2024",
    };
    Command::new(rustc)
        .args(["--edition", edition_text, "--crate-type", "lib", "--emit=dep-info", "-o"])
        .arg(&out)
        .arg(root)
        .output()
        .map_err(|error| error.to_string())?;
    let text = std::fs::read_to_string(&out).map_err(|error| format!("no dep-info: {error}"))?;
    let _ = std::fs::remove_file(&out);
    let first = text.lines().next().unwrap_or("");
    let deps = first.split_once(": ").map(|(_, rest)| rest).unwrap_or("");
    let theirs: Vec<String> = deps
        .replace("\\ ", "\u{1}")
        .split(' ')
        .filter(|path| path.ends_with(".rs"))
        .map(|path| crate_table::normalize(&path.replace('\u{1}', " ")))
        .collect();
    let missing: Vec<&String> = theirs.iter().filter(|path| !ours.contains(*path)).collect();
    if !missing.is_empty() {
        return Err(format!(
            "rustc loads {} files we do not walk: {:?}",
            missing.len(),
            missing.iter().take(3).collect::<Vec<_>>()
        ));
    }
    Ok(ours_rs.saturating_sub(theirs.len()))
}

fn standard_library() -> nanorust_syntax::expand::Library {
    let sysroot = Command::new(std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string()))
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
            if !source.contains("macro") {
                continue;
            }
            let relative = &path[root.len() + 1..];
            library.add_source(krate, &nanorust_syntax::expand::module_of(relative), &source);
        }
    }
    library
}

fn expand_file(
    path: &str,
    edition: Edition,
    library: &nanorust_syntax::expand::Library,
) -> Result<nanorust_syntax::expand::Expansion, String> {
    let source = std::fs::read_to_string(path).map_err(|error| error.to_string())?;
    let crate_name = std::path::Path::new(path)
        .file_stem()
        .map(|stem| stem.to_string_lossy().replace('-', "_"))
        .unwrap_or_default();
    let directory = std::path::Path::new(path)
        .parent()
        .map(|parent| parent.to_path_buf())
        .unwrap_or_default();
    let read = move |relative: &str| std::fs::read(directory.join(relative)).ok();
    let options = nanorust_syntax::expand::Options {
        edition,
        file_name: path,
        crate_name: &crate_name,
        cfg: &nanorust_syntax::expand::HOST_CFG,
        env: Some(&[]),
        library: Some(library),
        read: Some(&read),
    };
    nanorust_syntax::expand::expand_with(&source, &options).map_err(|error| format!("{error:?}"))
}

fn expand_compare(path: &str, edition: Edition) -> Result<usize, String> {
    let library = standard_library();
    let expansion = expand_file(path, edition, &library)?;
    let edition_text = match edition {
        Edition::E2015 => "2015",
        Edition::E2018 => "2018",
        Edition::E2021 => "2021",
        Edition::E2024 => "2024",
    };
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let output = Command::new(rustc)
        .args(["-Zunpretty=expanded", "--edition", edition_text, path])
        .output()
        .map_err(|error| error.to_string())?;
    if output.stdout.is_empty() {
        return Err(format!(
            "rustc: {}",
            String::from_utf8_lossy(&output.stderr).lines().next().unwrap_or("")
        ));
    }
    let theirs = nanorust_syntax::expand::comparable_tokens(
        &nanorust_syntax::expand::strip_expanded_header(&String::from_utf8_lossy(&output.stdout)),
        edition,
    );
    let ours = nanorust_syntax::expand::comparable_tokens(&expansion.source, edition);
    if ours != theirs {
        let at = ours
            .iter()
            .zip(&theirs)
            .position(|(a, b)| a != b)
            .unwrap_or(ours.len().min(theirs.len()));
        let window = |tokens: &[(nanorust_syntax::T, String)]| {
            tokens[at.saturating_sub(4)..(at + 6).min(tokens.len())]
                .iter()
                .map(|(_, text)| text.as_str())
                .collect::<Vec<_>>()
                .join(" ")
        };
        return Err(format!(
            "expansion differs at token {at}: ours [{}] rustc [{}]",
            window(&ours),
            window(&theirs)
        ));
    }
    Ok(expansion.expanded)
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let jobs: usize = std::env::var("JOBS").ok().and_then(|value| value.parse().ok()).unwrap_or(32);
    match arguments.first().map(String::as_str) {
        Some("parse") => {
            let list = read_list(&arguments[1]);
            let failures = AtomicUsize::new(0);
            in_threads(list.len(), jobs, |index| {
                let (path, edition) = &list[index];
                let source = std::fs::read_to_string(path).expect("read");
                let mut file = File::default();
                if file.parse(&source, *edition).is_some() {
                    failures.fetch_add(1, Ordering::Relaxed);
                    println!("FAIL {path}:{}", describe(&source, &file));
                }
            });
            println!("parsed {} files, {} failures", list.len(), failures.load(Ordering::Relaxed));
            ExitCode::SUCCESS
        }
        Some("compare") => {
            let list = read_list(&arguments[1]);
            let verbose = list.len() == 1;
            let failures = AtomicUsize::new(0);
            let spans = AtomicUsize::new(0);
            in_threads(list.len(), jobs, |index| {
                let (path, edition) = &list[index];
                match compare(path, *edition, verbose) {
                    Ok(count) => {
                        spans.fetch_add(count, Ordering::Relaxed);
                    }
                    Err(error) => {
                        failures.fetch_add(1, Ordering::Relaxed);
                        println!("FAIL {path}: {error}");
                    }
                }
            });
            println!(
                "compared {} files, {} spans agree, {} failures",
                list.len(),
                spans.load(Ordering::Relaxed),
                failures.load(Ordering::Relaxed)
            );
            ExitCode::SUCCESS
        }
        Some("bench") => {
            let list = read_list(&arguments[1]);
            let sources: Vec<(String, Edition)> = list
                .iter()
                .map(|(path, edition)| (std::fs::read_to_string(path).expect("read"), *edition))
                .collect();
            let bytes: usize = sources.iter().map(|(source, _)| source.len()).sum();
            let rounds: usize = arguments.get(2).and_then(|value| value.parse().ok()).unwrap_or(5);
            let mut file = File::default();
            let mut best_lex = f64::MAX;
            let mut best_all = f64::MAX;
            let mut tokens = 0usize;
            let mut nodes = 0usize;
            for _ in 0..rounds {
                let start = Instant::now();
                tokens = 0;
                for (source, edition) in &sources {
                    nanorust_syntax::lex(source, *edition, &mut file.tokens);
                    tokens += file.tokens.kind.len();
                }
                best_lex = best_lex.min(start.elapsed().as_secs_f64());
                let start = Instant::now();
                nodes = 0;
                for (source, edition) in &sources {
                    file.parse(source, *edition);
                    nodes += file.ast.kind.len();
                }
                best_all = best_all.min(start.elapsed().as_secs_f64());
            }
            let mb = bytes as f64 / 1e6;
            println!(
                "{} files {:.1} MB {} tokens {} nodes: lex {:.1} ms {:.0} MB/s, lex+parse {:.1} ms {:.0} MB/s, parse alone {:.0} MB/s",
                sources.len(),
                mb,
                tokens,
                nodes,
                best_lex * 1e3,
                mb / best_lex,
                best_all * 1e3,
                mb / best_all,
                mb / (best_all - best_lex)
            );
            ExitCode::SUCCESS
        }
        Some("expand") if arguments.len() >= 2 => {
            let edition = arguments.get(2).and_then(|text| Edition::parse(text)).unwrap_or(Edition::E2024);
            let library = standard_library();
            match expand_file(&arguments[1], edition, &library) {
                Ok(expansion) => {
                    print!("{}", expansion.source);
                    eprintln!(
                        "expanded {} invocations in {} passes ({} library macros), unsupported: {:?}",
                        expansion.expanded,
                        expansion.passes,
                        library.len(),
                        expansion.unsupported
                    );
                    ExitCode::SUCCESS
                }
                Err(error) => {
                    eprintln!("{}: {error:?}", arguments[1]);
                    ExitCode::FAILURE
                }
            }
        }
        Some("resolve-all") => {
            let list = read_list(&arguments[1]);
            let paths = AtomicUsize::new(0);
            let unresolved = AtomicUsize::new(0);
            let start = Instant::now();
            in_threads(list.len(), jobs, |index| {
                let (path, edition) = &list[index];
                let source = std::fs::read_to_string(path).expect("read");
                let mut file = File::default();
                if file.parse(&source, *edition).is_some() {
                    return;
                }
                let mut out = Vec::new();
                let input = nanorust_syntax::resolve::Input {
                    source: &source,
                    tokens: &file.tokens,
                    ast: &file.ast,
                    edition: *edition,
                    contexts: &[],
                };
                nanorust_syntax::resolve::resolve(&input, &nanorust_syntax::resolve::NoExterns, &mut out);
                paths.fetch_add(out.len(), Ordering::Relaxed);
                unresolved.fetch_add(
                    out.iter()
                        .filter(|resolution| resolution.res == nanorust_syntax::resolve::Res::Err)
                        .count(),
                    Ordering::Relaxed,
                );
            });
            println!(
                "resolved {} files: {} paths, {} unresolved within one file (std, other files, macros), {:.2} s",
                list.len(),
                paths.load(Ordering::Relaxed),
                unresolved.load(Ordering::Relaxed),
                start.elapsed().as_secs_f64()
            );
            ExitCode::SUCCESS
        }
        Some("expand-all") => {
            let list = read_list(&arguments[1]);
            let failures = AtomicUsize::new(0);
            let expanded = AtomicUsize::new(0);
            let changed = AtomicUsize::new(0);
            let start = Instant::now();
            in_threads(list.len(), jobs, |index| {
                let (path, edition) = &list[index];
                let source = std::fs::read_to_string(path).expect("read");
                match nanorust_syntax::expand::expand(&source, *edition) {
                    Ok(expansion) => {
                        expanded.fetch_add(expansion.expanded, Ordering::Relaxed);
                        if expansion.expanded > 0 {
                            changed.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                    Err(error) => {
                        failures.fetch_add(1, Ordering::Relaxed);
                        println!("FAIL {path}: {error:?}");
                    }
                }
            });
            println!(
                "expanded {} files ({} with local macro_rules invocations), {} invocations, {} failures, {:.2} s",
                list.len(),
                changed.load(Ordering::Relaxed),
                expanded.load(Ordering::Relaxed),
                failures.load(Ordering::Relaxed),
                start.elapsed().as_secs_f64()
            );
            ExitCode::SUCCESS
        }
        Some("expand-std") => {
            let list = read_list(&arguments[1]);
            let library = standard_library();
            let failures = AtomicUsize::new(0);
            let expanded = AtomicUsize::new(0);
            let remaining = std::sync::Mutex::new(std::collections::BTreeMap::<String, usize>::new());
            let unsupported = std::sync::Mutex::new(std::collections::BTreeMap::<String, usize>::new());
            let start = Instant::now();
            in_threads(list.len(), jobs, |index| {
                let (path, edition) = &list[index];
                match expand_file(path, *edition, &library) {
                    Ok(expansion) => {
                        expanded.fetch_add(expansion.expanded, Ordering::Relaxed);
                        let mut tokens = nanorust_syntax::Tokens::default();
                        nanorust_syntax::lex(&expansion.source, *edition, &mut tokens);
                        let mut local = std::collections::BTreeMap::<String, usize>::new();
                        for at in 0..tokens.kind.len().saturating_sub(2) {
                            if tokens.kind[at].is_ident_like()
                                && tokens.kind[at + 1] == nanorust_syntax::T::Bang
                                && tokens.kind[at + 2].is_open()
                            {
                                let name = &expansion.source[tokens.start[at] as usize..tokens.end[at] as usize];
                                if name != "macro_rules" && name != "format_args" {
                                    *local.entry(name.to_string()).or_insert(0) += 1;
                                }
                            }
                        }
                        let mut shared = remaining.lock().expect("remaining");
                        for (name, count) in local {
                            *shared.entry(name).or_insert(0) += count;
                        }
                        let mut shared = unsupported.lock().expect("unsupported");
                        for entry in &expansion.unsupported {
                            if std::env::var("SHOW_UNSUPPORTED").is_ok_and(|value| entry.starts_with(&value)) {
                                println!("UNSUPPORTED {path}: {}", entry.replace('\n', " "));
                            }
                            *shared.entry(entry.split('!').next().unwrap_or("").to_string()).or_insert(0) += 1;
                        }
                    }
                    Err(error) => {
                        failures.fetch_add(1, Ordering::Relaxed);
                        println!("FAIL {path}: {}", error.chars().take(300).collect::<String>());
                    }
                }
            });
            let mut remaining: Vec<(String, usize)> = remaining.into_inner().expect("remaining").into_iter().collect();
            remaining.sort_by_key(|entry| std::cmp::Reverse(entry.1));
            let total_remaining: usize = remaining.iter().map(|(_, count)| count).sum();
            println!("unsupported builtins: {:?}", unsupported.into_inner().expect("unsupported"));
            println!(
                "remaining unexpanded invocations: {total_remaining}, top: {:?}",
                remaining.iter().take(30).collect::<Vec<_>>()
            );
            println!(
                "expanded {} files with std's macros: {} invocations, {} failures, {:.2} s",
                list.len(),
                expanded.load(Ordering::Relaxed),
                failures.load(Ordering::Relaxed),
                start.elapsed().as_secs_f64()
            );
            ExitCode::SUCCESS
        }
        Some("expand-compare") => {
            let list = read_list(&arguments[1]);
            let failures = AtomicUsize::new(0);
            let expanded = AtomicUsize::new(0);
            in_threads(list.len(), jobs, |index| {
                let (path, edition) = &list[index];
                match expand_compare(path, *edition) {
                    Ok(count) => {
                        expanded.fetch_add(count, Ordering::Relaxed);
                    }
                    Err(error) => {
                        failures.fetch_add(1, Ordering::Relaxed);
                        println!("FAIL {path}: {error}");
                    }
                }
            });
            println!(
                "compared {} files, {} invocations expanded, {} failures",
                list.len(),
                expanded.load(Ordering::Relaxed),
                failures.load(Ordering::Relaxed)
            );
            ExitCode::SUCCESS
        }
        Some("inline-crate") if arguments.len() >= 2 => {
            let edition = arguments.get(2).and_then(|text| Edition::parse(text)).unwrap_or(Edition::E2024);
            match crate_table::inline_crate(&arguments[1], edition, &mut Disk) {
                Ok(combined) => {
                    print!("{}", combined.text);
                    eprintln!("{} files, {} bytes", combined.files.len(), combined.text.len());
                    ExitCode::SUCCESS
                }
                Err(error) => {
                    eprintln!("{}: {error:?}", arguments[1]);
                    ExitCode::FAILURE
                }
            }
        }
        Some("resolve-crate") if arguments.len() >= 3 => {
            let edition = arguments.get(3).and_then(|text| Edition::parse(text)).unwrap_or(Edition::E2024);
            let library = standard_library();
            let mut blobs: Vec<Vec<u8>> = Vec::new();
            for entry in std::fs::read_dir(&arguments[2]).expect("records directory").flatten() {
                if entry.path().extension().is_some_and(|extension| extension == "nrx") {
                    blobs.push(std::fs::read(entry.path()).expect("record"));
                }
            }
            let slices: Vec<&[u8]> = blobs.iter().map(Vec::as_slice).collect();
            let start = Instant::now();
            let world = nanorust_resolve::World::new(&slices, &[], edition).expect("records");
            let loaded = start.elapsed();
            let start = Instant::now();
            let combined = crate_table::inline_crate(&arguments[1], edition, &mut Disk).expect("crate");
            let inlined = start.elapsed();
            let directory = std::path::Path::new(&arguments[1])
                .parent()
                .map(|parent| parent.to_path_buf())
                .unwrap_or_default();
            let read = move |relative: &str| std::fs::read(directory.join(relative)).ok();
            let options = nanorust_syntax::expand::Options {
                edition,
                file_name: &arguments[1],
                crate_name: "krate",
                cfg: &nanorust_syntax::expand::HOST_CFG,
                env: Some(&[]),
                library: Some(&library),
                read: Some(&read),
            };
            let start = Instant::now();
            let whole = nanorust_syntax::expand::expand_with(&combined.text, &options).expect("expand");
            let expanded_whole = start.elapsed();
            let start = Instant::now();
            let split = nanorust_syntax::crate_expand::expand_crate(&combined, &options, jobs).expect("expand");
            let expanded = start.elapsed();
            let expansion = split.expansion;
            let same = nanorust_syntax::expand::comparable_tokens(&expansion.source, edition)
                == nanorust_syntax::expand::comparable_tokens(&whole.source, edition);
            let start = Instant::now();
            let mut file = File::default();
            assert!(file.parse(&expansion.source, edition).is_none());
            let parsed = start.elapsed();
            let input = nanorust_syntax::resolve::Input {
                source: &expansion.source,
                tokens: &file.tokens,
                ast: &file.ast,
                edition,
                contexts: &expansion.contexts,
            };
            let start = Instant::now();
            let mut out = Vec::new();
            nanorust_syntax::resolve::resolve(&input, &world, &mut out);
            let resolved = start.elapsed();
            let ms = |duration: std::time::Duration| duration.as_secs_f64() * 1e3;
            println!(
                "{} files, {} bytes, {} expanded bytes, {} invocations in {} passes, {} paths: records {:.1} ms, inline {:.1} ms, expand {:.1} ms on {jobs} threads (split {}, same tokens {same}; whole crate {:.1} ms), parse {:.1} ms, resolve {:.1} ms",
                combined.files.len(),
                combined.text.len(),
                expansion.source.len(),
                expansion.expanded,
                expansion.passes,
                out.len(),
                ms(loaded),
                ms(inlined),
                ms(expanded),
                split.split,
                ms(expanded_whole),
                ms(parsed),
                ms(resolved)
            );
            ExitCode::SUCCESS
        }
        Some("expand-crates") if arguments.len() >= 2 => {
            let list = read_list(&arguments[1]);
            let library = standard_library();
            let counters: [AtomicUsize; 5] = Default::default();
            let nanos: [AtomicUsize; 2] = Default::default();
            in_threads(list.len(), jobs, |index| {
                let (path, edition) = &list[index];
                let Ok(combined) = crate_table::inline_crate(path, *edition, &mut Disk) else {
                    return;
                };
                let directory = std::path::Path::new(path)
                    .parent()
                    .map(|parent| parent.to_path_buf())
                    .unwrap_or_default();
                let read = move |relative: &str| std::fs::read(directory.join(relative)).ok();
                let options = nanorust_syntax::expand::Options {
                    edition: *edition,
                    file_name: path,
                    crate_name: "krate",
                    cfg: &nanorust_syntax::expand::HOST_CFG,
                    env: Some(&[]),
                    library: Some(&library),
                    read: Some(&read),
                };
                let start = Instant::now();
                let whole = nanorust_syntax::expand::expand_with(&combined.text, &options);
                let whole_time = start.elapsed();
                let start = Instant::now();
                let split = nanorust_syntax::crate_expand::expand_crate(&combined, &options, 1);
                let split_time = start.elapsed();
                counters[0].fetch_add(1, Ordering::Relaxed);
                nanos[0].fetch_add(whole_time.as_nanos() as usize, Ordering::Relaxed);
                nanos[1].fetch_add(split_time.as_nanos() as usize, Ordering::Relaxed);
                match (whole, split) {
                    (Ok(whole), Ok(split)) => {
                        if split.split {
                            counters[1].fetch_add(1, Ordering::Relaxed);
                        }
                        let mine = nanorust_syntax::expand::comparable_tokens(&split.expansion.source, *edition);
                        let theirs = nanorust_syntax::expand::comparable_tokens(&whole.source, *edition);
                        if mine == theirs {
                            counters[2].fetch_add(1, Ordering::Relaxed);
                        } else {
                            let at = mine
                                .iter()
                                .zip(&theirs)
                                .position(|(a, b)| a != b)
                                .unwrap_or(mine.len().min(theirs.len()));
                            let window = |tokens: &[(nanorust_syntax::T, String)]| {
                                tokens[at.saturating_sub(6)..(at + 6).min(tokens.len())]
                                    .iter()
                                    .map(|(_, text)| text.as_str())
                                    .collect::<Vec<_>>()
                                    .join(" ")
                            };
                            println!(
                                "DIFFERS {path} at token {at}: per file [{}] whole [{}]",
                                window(&mine),
                                window(&theirs)
                            );
                        }
                    }
                    (Err(_), Err(_)) => {
                        counters[3].fetch_add(1, Ordering::Relaxed);
                    }
                    (whole, split) => {
                        counters[4].fetch_add(1, Ordering::Relaxed);
                        println!("ONE FAILS {path}: whole {:?} per file {:?}", whole.err(), split.err());
                    }
                }
            });
            let count = |at: usize| counters[at].load(Ordering::Relaxed);
            println!(
                "expanded {} crates: {} split per file, {} identical tokens, {} fail both ways, {} fail one way; summed time whole {:.2} s, per file on one thread {:.2} s",
                count(0),
                count(1),
                count(2),
                count(3),
                count(4),
                nanos[0].load(Ordering::Relaxed) as f64 / 1e9,
                nanos[1].load(Ordering::Relaxed) as f64 / 1e9
            );
            ExitCode::SUCCESS
        }
        Some("resolve-crates") if arguments.len() >= 3 => {
            let list = read_list(&arguments[1]);
            let library = standard_library();
            let mut blobs: Vec<Vec<u8>> = Vec::new();
            for entry in std::fs::read_dir(&arguments[2]).expect("records directory").flatten() {
                if entry.path().extension().is_some_and(|extension| extension == "nrx") {
                    blobs.push(std::fs::read(entry.path()).expect("record"));
                }
            }
            let slices: Vec<&[u8]> = blobs.iter().map(Vec::as_slice).collect();
            let editions = [Edition::E2015, Edition::E2018, Edition::E2021, Edition::E2024];
            let worlds: Vec<nanorust_resolve::World> = editions
                .iter()
                .map(|edition| nanorust_resolve::World::new(&slices, &[], *edition).expect("records"))
                .collect();
            let counters: [AtomicUsize; 7] = Default::default();
            let start = Instant::now();
            in_threads(list.len(), jobs, |index| {
                let (path, edition) = &list[index];
                let Ok(combined) = crate_table::inline_crate(path, *edition, &mut Disk) else {
                    counters[0].fetch_add(1, Ordering::Relaxed);
                    return;
                };
                let directory = std::path::Path::new(path)
                    .parent()
                    .map(|parent| parent.to_path_buf())
                    .unwrap_or_default();
                let read = move |relative: &str| std::fs::read(directory.join(relative)).ok();
                let options = nanorust_syntax::expand::Options {
                    edition: *edition,
                    file_name: path,
                    crate_name: "krate",
                    cfg: &nanorust_syntax::expand::HOST_CFG,
                    env: Some(&[]),
                    library: Some(&library),
                    read: Some(&read),
                };
                let Ok(expansion) = nanorust_syntax::expand::expand_with(&combined.text, &options) else {
                    counters[0].fetch_add(1, Ordering::Relaxed);
                    return;
                };
                let mut file = File::default();
                if file.parse(&expansion.source, *edition).is_some() || expansion.contexts.len() + 1 != file.tokens.kind.len() {
                    counters[0].fetch_add(1, Ordering::Relaxed);
                    return;
                }
                let input = nanorust_syntax::resolve::Input {
                    source: &expansion.source,
                    tokens: &file.tokens,
                    ast: &file.ast,
                    edition: *edition,
                    contexts: &expansion.contexts,
                };
                let world = &worlds[editions.iter().position(|known| known == edition).unwrap_or(3)];
                let mut out = Vec::new();
                nanorust_syntax::resolve::resolve(&input, world, &mut out);
                counters[1].fetch_add(1, Ordering::Relaxed);
                counters[2].fetch_add(combined.files.len(), Ordering::Relaxed);
                for resolution in &out {
                    if expansion.contexts[resolution.token_lo as usize] != 0 {
                        continue;
                    }
                    let slot = match resolution.res {
                        nanorust_syntax::resolve::Res::Err => 4,
                        nanorust_syntax::resolve::Res::Extern(..) => 5,
                        nanorust_syntax::resolve::Res::Local(_) => 6,
                        _ => 3,
                    };
                    counters[slot].fetch_add(1, Ordering::Relaxed);
                }
            });
            let count = |at: usize| counters[at].load(Ordering::Relaxed);
            let user = count(3) + count(4) + count(5) + count(6);
            println!(
                "resolved {} crates ({} files, {} failed before resolution) in {:.2} s: {user} user paths, {} local, {} crate items, {} std/core/alloc, {} unresolved ({:.1}%)",
                count(1),
                count(2),
                count(0),
                start.elapsed().as_secs_f64(),
                count(6),
                count(3),
                count(5),
                count(4),
                100.0 * count(4) as f64 / user.max(1) as f64
            );
            ExitCode::SUCCESS
        }
        Some("crate") if arguments.len() >= 2 => {
            let edition = arguments.get(2).and_then(|text| Edition::parse(text)).unwrap_or(Edition::E2024);
            let cfg = arguments.get(3).map(String::as_str).unwrap_or("");
            let start = Instant::now();
            let table = match crate_table::build(&arguments[1], edition, cfg, &mut Disk) {
                Ok(table) => table,
                Err(error) => {
                    eprintln!("{}: {error:?}", arguments[1]);
                    return ExitCode::FAILURE;
                }
            };
            let mut bytes = Vec::new();
            crate_table::encode(&table, &mut bytes);
            let elapsed = start.elapsed();
            let missing = table.files.iter().filter(|file| !file.present).count();
            println!(
                "{} files ({missing} missing), {} entries, {} record bytes, {:.2} ms",
                table.files.len(),
                table.entries.len(),
                bytes.len(),
                elapsed.as_secs_f64() * 1e3
            );
            if let Some(out) = arguments.get(4) {
                std::fs::write(out, &bytes).expect("write record");
            }
            ExitCode::SUCCESS
        }
        Some("crate-diff") if arguments.len() >= 3 => {
            let old = std::fs::read(&arguments[1]).expect("read old");
            let new = std::fs::read(&arguments[2]).expect("read new");
            let (old, new) = match (crate_table::Record::parse(&old), crate_table::Record::parse(&new)) {
                (Ok(old), Ok(new)) => (old, new),
                (old, new) => {
                    eprintln!("bad record: {:?} {:?}", old.err(), new.err());
                    return ExitCode::FAILURE;
                }
            };
            let mut changes = Vec::new();
            crate_table::diff(&old, &new, &mut changes);
            for (key, change) in &changes {
                println!("{} {key}", change.name());
            }
            println!("{} changes, body only: {}", changes.len(), crate_table::body_only(&changes));
            ExitCode::SUCCESS
        }
        Some("crate-files") if arguments.len() >= 2 => {
            let list = read_list(&arguments[1]);
            let failures = AtomicUsize::new(0);
            let extra = AtomicUsize::new(0);
            in_threads(list.len(), jobs, |index| {
                let (root, edition) = &list[index];
                match crate_files(root, *edition) {
                    Ok(count) => {
                        extra.fetch_add(count, Ordering::Relaxed);
                    }
                    Err(error) => {
                        failures.fetch_add(1, Ordering::Relaxed);
                        println!("FAIL {root}: {error}");
                    }
                }
            });
            println!(
                "checked {} crate roots, {} failures, {} files only we walk (cfg-gated modules)",
                list.len(),
                failures.load(Ordering::Relaxed),
                extra.load(Ordering::Relaxed)
            );
            ExitCode::SUCCESS
        }
        Some("neutralbench") => {
            let list = &arguments[1];
            let runs: usize = arguments.get(2).and_then(|s| s.parse().ok()).unwrap_or(1);
            let entries = read_list(list);
            let loaded: Vec<(String, Edition)> = entries
                .iter()
                .filter_map(|(path, edition)| std::fs::read_to_string(path).ok().map(|text| (text, *edition)))
                .collect();
            let total_bytes: usize = loaded.iter().map(|(text, _)| text.len()).sum();
            let mut best = u128::MAX;
            let mut sink = 0u128;
            for _ in 0..runs {
                let start = Instant::now();
                for (text, edition) in &loaded {
                    sink ^= nanorust_syntax::hash_neutral(text, *edition);
                }
                best = best.min(start.elapsed().as_nanos());
            }
            let seconds = best as f64 / 1e9;
            println!(
                "neutral {:.1} ms {:.0} MB/s (files={} avg={:.3} ms xor={sink:#x})",
                seconds * 1e3,
                total_bytes as f64 / 1e6 / seconds,
                loaded.len(),
                seconds * 1e3 / loaded.len().max(1) as f64
            );
            ExitCode::SUCCESS
        }
        Some("lexbench") => {
            let list = read_list(&arguments[1]);
            let sources: Vec<(String, Edition)> = list
                .iter()
                .map(|(path, edition)| (std::fs::read_to_string(path).expect("read"), *edition))
                .collect();
            let rounds: usize = arguments.get(2).and_then(|value| value.parse().ok()).unwrap_or(5);
            let bytes: usize = sources.iter().map(|(source, _)| source.len()).sum();
            let mut tokens = nanorust_syntax::Tokens::default();
            let mut best = f64::MAX;
            for _ in 0..rounds {
                let start = Instant::now();
                for (source, edition) in &sources {
                    nanorust_syntax::lex(source, *edition, &mut tokens);
                }
                best = best.min(start.elapsed().as_secs_f64());
            }
            println!("lex {:.1} ms {:.0} MB/s", best * 1e3, bytes as f64 / 1e6 / best);
            ExitCode::SUCCESS
        }
        Some("digest") => {
            let list = read_list(&arguments[1]);
            let mut file = File::default();
            let mut digest = nanorust_syntax::hash::Hasher::new();
            for (path, edition) in &list {
                let source = std::fs::read_to_string(path).expect("read");
                file.parse(&source, *edition);
                for at in 0..file.tokens.kind.len() {
                    digest.word(file.tokens.kind[at] as u64 | (file.tokens.start[at] as u64) << 8 | (file.tokens.end[at] as u64) << 36);
                }
                for at in 0..file.ast.kind.len() {
                    digest.word(file.ast.kind[at] as u64 | (file.ast.lo[at] as u64) << 8 | (file.ast.hi[at] as u64) << 36);
                    digest.word(file.ast.size[at] as u64);
                }
            }
            println!("{:032x}", digest.finish());
            ExitCode::SUCCESS
        }
        Some("items") if arguments.len() >= 2 => {
            let edition = arguments.get(2).and_then(|text| Edition::parse(text)).unwrap_or(Edition::E2024);
            let source = std::fs::read_to_string(&arguments[1]).expect("read");
            let mut file = File::default();
            if file.parse(&source, edition).is_some() {
                eprintln!("{}: {}", arguments[1], describe(&source, &file));
                return ExitCode::FAILURE;
            }
            let mut items = Vec::new();
            identity::items(&source, &file.tokens, &file.ast, &mut items);
            for item in &items {
                println!(
                    "{:032x} {:032x} {:032x} {:>6} {:?} {}",
                    item.interface, item.body, item.layout, item.anchor, item.kind, item.key
                );
            }
            ExitCode::SUCCESS
        }
        Some("diff") if arguments.len() >= 3 => {
            let edition = arguments.get(3).and_then(|text| Edition::parse(text)).unwrap_or(Edition::E2024);
            let mut tables = Vec::new();
            for path in &arguments[1..3] {
                let source = std::fs::read_to_string(path).expect("read");
                let mut file = File::default();
                if file.parse(&source, edition).is_some() {
                    eprintln!("{path}: {}", describe(&source, &file));
                    return ExitCode::FAILURE;
                }
                let mut items = Vec::new();
                identity::items(&source, &file.tokens, &file.ast, &mut items);
                tables.push(items);
            }
            let mut changes = Vec::new();
            identity::diff(&tables[0], &tables[1], &mut changes);
            for (key, change) in &changes {
                if *change != identity::Change::Unchanged {
                    println!("{} {}", change.name(), if key.is_empty() { "<file>" } else { key });
                }
            }
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!("usage: nanorust-syntax parse|compare|bench LIST | items FILE [EDITION] | diff OLD NEW [EDITION]");
            ExitCode::FAILURE
        }
    }
}
