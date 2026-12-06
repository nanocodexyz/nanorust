use nanorust_export::{Record, S, section};
use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!("usage: nanorust-export dump FILE | stats FILE...");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((command, files)) = args.split_first() else {
        return usage();
    };
    for file in files {
        let bytes = match std::fs::read(file) {
            Ok(bytes) => bytes,
            Err(error) => {
                eprintln!("nanorust-export: read {file}: {error}");
                return ExitCode::FAILURE;
            }
        };
        let record = match Record::parse(&bytes) {
            Ok(record) => record,
            Err(error) => {
                eprintln!("nanorust-export: {file}: {error}");
                return ExitCode::FAILURE;
            }
        };
        match command.as_str() {
            "dump" => {
                let mut out = String::new();
                nanorust_export::render(&record, &mut out);
                print!("{out}");
            }
            "stats" => {
                println!(
                    "{} bytes={} defs={} types={} lists={} impls={} adts={} layouts={} monos={} bodies={} mir_words={}",
                    record.krate(),
                    record.bytes(),
                    record.defs(),
                    record.rows(S::TyKind),
                    record.rows(S::ListStart),
                    record.rows(S::ImplDef),
                    record.rows(S::AdtDef),
                    record.rows(S::LayTy),
                    record.rows(S::MonoDef),
                    record.rows(S::MirDef),
                    record.rows(S::MirCode)
                );
                let mut sections: Vec<(usize, &str)> = section::ALL
                    .iter()
                    .map(|&s| (record.section_bytes(s).len(), section::NAMES[s as usize]))
                    .collect();
                sections.sort_by(|a, b| b.cmp(a));
                for (bytes, name) in sections.iter().take(12) {
                    println!("  {name:<16} {bytes}");
                }
            }
            _ => return usage(),
        }
    }
    ExitCode::SUCCESS
}
