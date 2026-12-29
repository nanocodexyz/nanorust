pub mod ast;
pub mod builtin;
pub mod crate_expand;
pub mod crate_table;
pub mod expand;
pub mod expr;
pub mod hash;
pub mod identity;
pub mod lex;
pub mod parse;
pub mod pp;
pub mod resolve;
pub mod spans;
pub mod token;

pub use ast::{Ast, Category, N, ParseError};
pub use lex::{LexError, Tokens, lex, line_starts};
pub use parse::parse;
pub use token::{Edition, T};

#[derive(Default)]
pub struct File {
    pub tokens: Tokens,
    pub ast: Ast,
    pub edition: Option<Edition>,
}

impl File {
    pub fn parse(&mut self, source: &str, edition: Edition) -> Option<ParseError> {
        self.edition = Some(edition);
        lex(source, edition, &mut self.tokens);
        parse(&self.tokens, source, edition, &mut self.ast);
        self.ast.error
    }
}

pub use lex::hash_neutral;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BatchStats {
    pub files: usize,
    pub errors: usize,
    pub bytes: usize,
    pub tokens: usize,
    pub nodes: usize,
}

#[derive(Default)]
pub struct BatchScratch {
    files: Vec<File>,
    order: Vec<usize>,
}

impl BatchScratch {
    pub fn parse_batch(&mut self, sources: &[(&str, Edition)], threads: usize) -> (BatchStats, Vec<Option<ParseError>>) {
        let count = sources.len();
        if count == 0 {
            return (BatchStats::default(), Vec::new());
        }
        let workers = threads.max(1).min(count);
        if self.files.len() < workers {
            self.files.resize_with(workers, File::default);
        }
        if workers == 1 {
            let file = &mut self.files[0];
            let mut stats = BatchStats {
                files: count,
                ..BatchStats::default()
            };
            let mut out = Vec::with_capacity(count);
            for &(source, edition) in sources {
                let err = file.parse(source, edition);
                if err.is_some() {
                    stats.errors += 1;
                }
                stats.bytes += source.len();
                stats.tokens += file.tokens.kind.len();
                stats.nodes += file.ast.kind.len();
                out.push(err);
            }
            return (stats, out);
        }
        self.order.clear();
        self.order.extend(0..count);
        self.order.sort_unstable_by(|&a, &b| sources[b].0.len().cmp(&sources[a].0.len()));
        let order = &self.order;
        let next = std::sync::atomic::AtomicUsize::new(0);
        let mut results: Vec<Option<ParseError>> = vec![None; count];
        struct Partial {
            stats: BatchStats,
            errors: Vec<(usize, ParseError)>,
        }
        let partials: Vec<Partial> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            for file in self.files.iter_mut().take(workers) {
                let next_ref = &next;
                handles.push(scope.spawn(move || {
                    let mut local = BatchStats::default();
                    let mut local_errors: Vec<(usize, ParseError)> = Vec::new();
                    loop {
                        let slot = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if slot >= count {
                            break;
                        }
                        let idx = order[slot];
                        let (source, edition) = sources[idx];
                        let err = file.parse(source, edition);
                        local.files += 1;
                        local.bytes += source.len();
                        local.tokens += file.tokens.kind.len();
                        local.nodes += file.ast.kind.len();
                        if let Some(e) = err {
                            local.errors += 1;
                            local_errors.push((idx, e));
                        }
                    }
                    Partial {
                        stats: local,
                        errors: local_errors,
                    }
                }));
            }
            handles.into_iter().map(|h| h.join().expect("parse worker")).collect()
        });
        let mut total = BatchStats::default();
        for part in partials {
            total.files += part.stats.files;
            total.errors += part.stats.errors;
            total.bytes += part.stats.bytes;
            total.tokens += part.stats.tokens;
            total.nodes += part.stats.nodes;
            for (idx, err) in part.errors {
                results[idx] = Some(err);
            }
        }
        (total, results)
    }
}

pub fn parse_batch(sources: &[(&str, Edition)], threads: usize) -> (BatchStats, Vec<Option<ParseError>>) {
    let mut scratch = BatchScratch::default();
    scratch.parse_batch(sources, threads)
}
