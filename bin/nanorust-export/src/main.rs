use nanorust_export::{Record, S, section};
use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!("usage: nanorust-export dump FILE... | stats FILE... | resolve PATH FILE...");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((command, mut files)) = args.split_first() else {
        return usage();
    };
    let mut target = "";
    if command == "resolve" {
        let Some((path, rest)) = files.split_first() else {
            return usage();
        };
        target = path;
        files = rest;
    }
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
            "resolve" => resolve(&record, target),
            _ => return usage(),
        }
    }
    ExitCode::SUCCESS
}

fn resolve(record: &Record, path: &str) {
    let mut segments = path.split("::");
    let Some(krate) = segments.next() else {
        return;
    };
    if krate != record.krate() {
        return;
    }
    let Some(mut current) = (0..record.defs() as u32).find(|&def| {
        record.def_parent(def) == nanorust_export::schema::NONE && record.def_flags(def) & nanorust_export::schema::DEF_FOREIGN == 0
    }) else {
        return;
    };
    let namespaces =
        nanorust_export::schema::CHILD_NS_TYPE | nanorust_export::schema::CHILD_NS_VALUE | nanorust_export::schema::CHILD_NS_MACRO;
    for segment in segments {
        let Some(row) = record.child(current, segment, namespaces) else {
            println!("{path}: no {segment} in {}", record.def_path_string(current));
            return;
        };
        let res = record.u32(S::ChildRes, row);
        if res == nanorust_export::schema::NONE {
            println!("{path}: primitive {}", record.u8(S::ChildPrim, row));
            return;
        }
        current = res;
    }
    println!("{path} = {} ({:032x})", record.def_path_string(current), record.def_hash(current));
}
