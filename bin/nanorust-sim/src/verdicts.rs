use crate::{Stats, Violation};
use nanorust::compare::{Kind, Outcome, compare};
use nanorust_sim_core::{Check, Prng};

pub const LINES_MAX: u64 = 12;
pub const TESTS_MAX: u64 = 8;
pub const VARIANTS_PER_SEED: u64 = 8;

const WORDS: [&str; 12] = [
    "alpha", "beta", "gamma", "delta", "seed", "step", "ok", "commit", "replica", "log", "sum", "node",
];
const UNITS: [&str; 4] = ["ns", "µs", "ms", "us"];
const STATUS: [&str; 5] = ["Compiling", "Finished", "Blocking", "Fresh", "Checking"];

#[derive(Clone, Debug)]
enum Piece {
    Word(usize),
    Number(u64),
    Duration(u64, u64, usize),
    Seconds(u64, u64),
    Panic(u64),
}

#[derive(Clone, Debug)]
struct Program {
    kind: Kind,
    exit: i32,
    timed_out: bool,
    stdout: Vec<Vec<Piece>>,
    stderr: Vec<Vec<Piece>>,
    tests: Vec<(String, bool)>,
}

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn piece(prng: &mut Prng) -> Piece {
    match prng.below(10) {
        0..=4 => Piece::Word(prng.index(WORDS.len())),
        5 | 6 => Piece::Number(prng.below(100_000)),
        7 | 8 => Piece::Duration(prng.below(1000), prng.below(1000), prng.index(UNITS.len())),
        _ => Piece::Seconds(prng.below(60), prng.between(1, 999)),
    }
}

fn line(prng: &mut Prng, panics: bool) -> Vec<Piece> {
    let length = prng.between(1, 6);
    let mut pieces: Vec<Piece> = (0..length).map(|_| piece(prng)).collect();
    if panics && prng.chance(100) {
        pieces.insert(0, Piece::Panic(prng.between(1, 999_999)));
    }
    pieces
}

fn generate(prng: &mut Prng) -> Program {
    let kind = if prng.chance(400) { Kind::Tests } else { Kind::Exact };
    let stdout = (0..prng.below(LINES_MAX)).map(|_| line(prng, false)).collect();
    let stderr = (0..prng.below(LINES_MAX)).map(|_| line(prng, true)).collect();
    let tests = (0..prng.below(TESTS_MAX))
        .map(|index| (format!("module::case_{index}"), prng.chance(850)))
        .collect();
    let exit = if prng.chance(700) {
        0
    } else {
        i32::try_from(prng.between(1, 101)).expect("small exit fits i32")
    };
    Program {
        kind,
        exit,
        timed_out: prng.chance(50),
        stdout,
        stderr,
        tests,
    }
}

fn render(pieces: &[Piece]) -> String {
    let mut words: Vec<String> = Vec::new();
    for piece in pieces {
        words.push(match piece {
            Piece::Word(index) => WORDS[*index].to_string(),
            Piece::Number(value) => format!("#{value}"),
            Piece::Duration(whole, fraction, unit) => format!("took {whole}.{fraction:03}{}", UNITS[*unit]),
            Piece::Seconds(whole, fraction) => format!("in {whole}.{fraction:03}s"),
            Piece::Panic(thread) => format!("thread 'worker' ({thread}) panicked at src/lib.rs:7:9:"),
        });
    }
    words.join(" ")
}

fn outcome(program: &Program, prng: Option<&mut Prng>) -> Outcome {
    let mut stdout = String::new();
    let mut stderr = String::new();
    let mut noise = prng;
    for pieces in &program.stdout {
        stdout.push_str(&render(&jitter(pieces, noise.as_deref_mut())));
        stdout.push('\n');
    }
    if program.kind == Kind::Tests {
        let mut order: Vec<usize> = (0..program.tests.len()).collect();
        if let Some(prng) = noise.as_deref_mut() {
            for index in (1..order.len()).rev() {
                order.swap(index, prng.index(index + 1));
            }
        }
        for index in order {
            let (name, passed) = &program.tests[index];
            stdout.push_str(&format!("test {name} ... {}\n", if *passed { "ok" } else { "FAILED" }));
        }
    }
    let mut prefix = vec!["   Compiling demo v0.1.0".to_string(), "    Finished dev profile".to_string()];
    if let Some(prng) = noise.as_deref_mut() {
        for _ in 0..prng.below(4) {
            let at = prng.index(prefix.len() + 1);
            prefix.insert(at, format!("    {} crate_{}", STATUS[prng.index(STATUS.len())], prng.below(100)));
        }
        if prng.chance(500) {
            prefix.insert(0, "nanorust: warning: demo built with LLVM: reason".to_string());
        }
    }
    prefix.push("     Running target/debug/demo".to_string());
    for text in prefix {
        stderr.push_str(&text);
        stderr.push('\n');
    }
    for pieces in &program.stderr {
        stderr.push_str(&render(&jitter(pieces, noise.as_deref_mut())));
        stderr.push('\n');
        if let Some(prng) = noise.as_deref_mut()
            && prng.chance(100)
        {
            stderr.push_str("nanorust: note: noise\n");
        }
    }
    Outcome {
        exit: program.exit,
        timed_out: program.timed_out,
        stdout,
        stderr,
    }
}

fn jitter(pieces: &[Piece], prng: Option<&mut Prng>) -> Vec<Piece> {
    let Some(prng) = prng else { return pieces.to_vec() };
    pieces
        .iter()
        .map(|piece| match piece {
            Piece::Duration(_, _, unit) => Piece::Duration(prng.below(1000), prng.below(1000), *unit),
            Piece::Seconds(..) => Piece::Seconds(prng.below(60), prng.between(1, 999)),
            Piece::Panic(_) => Piece::Panic(prng.between(1, 999_999)),
            other => other.clone(),
        })
        .collect()
}

fn mutate(program: &Program, prng: &mut Prng) -> Option<(Program, String)> {
    let mut changed = program.clone();
    let what = match prng.below(6) {
        0 => {
            changed.exit = if program.exit == 0 { 101 } else { 0 };
            "exit status"
        }
        1 => {
            changed.timed_out = !program.timed_out;
            "timeout"
        }
        2 if program.kind == Kind::Tests && !program.tests.is_empty() => {
            let index = prng.index(program.tests.len());
            changed.tests[index].1 = !program.tests[index].1;
            "test result"
        }
        3 if program.kind == Kind::Tests && !program.tests.is_empty() => {
            changed.tests.remove(prng.index(program.tests.len()));
            "missing test"
        }
        4 if program.kind == Kind::Exact => {
            let lines = if prng.chance(500) {
                &mut changed.stdout
            } else {
                &mut changed.stderr
            };
            let mut words: Vec<(usize, usize)> = Vec::new();
            for (row, pieces) in lines.iter().enumerate() {
                for (column, piece) in pieces.iter().enumerate() {
                    if matches!(piece, Piece::Word(_)) {
                        words.push((row, column));
                    }
                }
            }
            if words.is_empty() {
                return None;
            }
            let (row, column) = words[prng.index(words.len())];
            let Piece::Word(index) = lines[row][column] else {
                unreachable!("picked a word")
            };
            lines[row][column] = Piece::Word((index + 1 + prng.index(WORDS.len() - 1)) % WORDS.len());
            "output word"
        }
        5 if program.kind == Kind::Exact => {
            let lines = if prng.chance(500) {
                &mut changed.stdout
            } else {
                &mut changed.stderr
            };
            let at = prng.index(lines.len() + 1);
            lines.insert(at, vec![Piece::Word(prng.index(WORDS.len())), Piece::Number(prng.below(100))]);
            "extra line"
        }
        _ => return None,
    };
    Some((changed, what.to_string()))
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x7665_7264);
    for _ in 0..VARIANTS_PER_SEED {
        let program = generate(&mut prng);
        let reference = outcome(&program, None);
        let noisy = outcome(&program, Some(&mut prng));
        let differences = compare(program.kind, &reference, &noisy);
        if !differences.is_empty() {
            return Err(violation(
                "VerifyFlagsNoise",
                seed,
                format!(
                    "{:?} outcomes that differ only in timing, thread ids and status lines compared unequal: {}",
                    program.kind,
                    differences.join("; ")
                ),
            ));
        }
        stats.keys += 1;
        let Some((changed, what)) = mutate(&program, &mut prng) else {
            continue;
        };
        let different = outcome(&changed, Some(&mut prng));
        if compare(program.kind, &reference, &different).is_empty() {
            return Err(violation(
                "VerifyMissesDifference",
                seed,
                format!("{:?} outcomes with a changed {what} compared equal", program.kind),
            ));
        }
        stats.keys += 1;
    }
    Ok(())
}
