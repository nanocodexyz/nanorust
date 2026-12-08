mod map;

use nanorust_export::{Record, S, section};
use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!("usage: nanorust-export dump FILE... | stats FILE... | resolve PATH FILE...");
    ExitCode::from(2)
}

fn sections(files: &[String]) -> ExitCode {
    let mut totals = vec![0usize; section::ALL.len()];
    let mut bytes = 0usize;
    for file in files {
        let Ok(data) = std::fs::read(file) else {
            eprintln!("nanorust-export: read {file}");
            return ExitCode::FAILURE;
        };
        let Ok(record) = Record::parse(&data) else {
            eprintln!("nanorust-export: parse {file}");
            return ExitCode::FAILURE;
        };
        bytes += record.bytes();
        for &s in section::ALL.iter() {
            totals[s as usize] += record.section_bytes(s).len();
        }
    }
    let mut sorted: Vec<(usize, &str)> = totals.iter().enumerate().map(|(at, &size)| (size, section::NAMES[at])).collect();
    sorted.sort_by(|a, b| b.cmp(a));
    println!("{} records {bytes} bytes", files.len());
    for (size, name) in sorted.iter().take(30) {
        println!("  {name:<16} {size:>12} {:>5.1}%", *size as f64 * 100.0 / bytes as f64);
    }
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((command, mut files)) = args.split_first() else {
        return usage();
    };
    if command == "sections" {
        return sections(files);
    }
    if command == "load" {
        return load(files);
    }
    if command == "map" {
        return load_mapped(files);
    }
    if command == "resolve" {
        let Some((path, rest)) = files.split_first() else {
            return usage();
        };
        return resolve_universe(path, rest);
    }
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
            "coverage" => {
                let c = record.coverage();
                println!(
                    "{} bytes={} defs={} adts={} concrete_adts={}/{} layouts={} trait_impls={} inherent_impls={} assoc_fns={} assoc_types={} assoc_consts={} evaluated_consts={} reexports={} monos={} bodies={}",
                    record.krate(),
                    c.bytes,
                    c.defs,
                    c.adts,
                    c.concrete_adts_with_layout,
                    c.concrete_adts,
                    c.layouts,
                    c.trait_impls,
                    c.inherent_impls,
                    c.assoc_fns,
                    c.assoc_types,
                    c.assoc_consts,
                    c.evaluated_consts,
                    c.reexports,
                    c.monos,
                    c.bodies,
                );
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

fn resolve_universe(path: &str, files: &[String]) -> ExitCode {
    let mut blobs = Vec::with_capacity(files.len());
    for file in files {
        match std::fs::read(file) {
            Ok(bytes) => blobs.push(bytes),
            Err(error) => {
                eprintln!("nanorust-export: read {file}: {error}");
                return ExitCode::FAILURE;
            }
        }
    }
    let slices: Vec<&[u8]> = blobs.iter().map(|blob| blob.as_slice()).collect();
    let universe = match nanorust_export::Universe::new(&slices) {
        Ok(universe) => universe,
        Err(error) => {
            eprintln!("nanorust-export: {error:?}");
            return ExitCode::FAILURE;
        }
    };
    let start = std::time::Instant::now();
    let found = universe.resolve(path);
    let elapsed = start.elapsed();
    match found {
        Some(def) => {
            let record = &universe.records[def.record as usize];
            println!(
                "{path} = {} in {} ({:032x}) {:.1} us",
                record.def_path_string(def.def),
                record.krate(),
                record.def_hash(def.def),
                elapsed.as_secs_f64() * 1e6
            );
            ExitCode::SUCCESS
        }
        None => match universe.resolve_prim(path) {
            Some(prim) => {
                println!("{path} = primitive {prim} {:.1} us", elapsed.as_secs_f64() * 1e6);
                ExitCode::SUCCESS
            }
            None => {
                println!("{path}: unresolved");
                ExitCode::FAILURE
            }
        },
    }
}

fn load(files: &[String]) -> ExitCode {
    let start = std::time::Instant::now();
    let mut blobs = Vec::with_capacity(files.len());
    for file in files {
        match std::fs::read(file) {
            Ok(bytes) => blobs.push(bytes),
            Err(error) => {
                eprintln!("nanorust-export: read {file}: {error}");
                return ExitCode::FAILURE;
            }
        }
    }
    let read = start.elapsed();
    let bytes: usize = blobs.iter().map(Vec::len).sum();
    let slices: Vec<&[u8]> = blobs.iter().map(|blob| blob.as_slice()).collect();
    let mut best = std::time::Duration::MAX;
    for _ in 0..5 {
        let parse = std::time::Instant::now();
        let universe = nanorust_export::Universe::new(&slices);
        let elapsed = parse.elapsed();
        if universe.is_err() {
            eprintln!("nanorust-export: universe failed");
            return ExitCode::FAILURE;
        }
        best = best.min(elapsed);
    }
    let universe = nanorust_export::Universe::new(&slices).expect("parsed above");
    let paths = [
        "std::option::Option",
        "std::vec::Vec::push",
        "std::collections::HashMap::insert",
        "core::iter::Iterator::next",
        "std::string::String",
    ];
    let resolve = std::time::Instant::now();
    let mut found = 0;
    for _ in 0..100 {
        for path in paths {
            found += universe.resolve(path).is_some() as usize;
        }
    }
    let per_resolve = resolve.elapsed() / (100 * paths.len() as u32);
    println!(
        "{} records {bytes} bytes: read {:.2} ms, Universe::new best of 5 {:.3} ms, resolve {:.2} us ({found} found)",
        files.len(),
        read.as_secs_f64() * 1e3,
        best.as_secs_f64() * 1e3,
        per_resolve.as_secs_f64() * 1e6
    );
    ExitCode::SUCCESS
}

fn load_mapped(files: &[String]) -> ExitCode {
    let mut best = std::time::Duration::MAX;
    let mut count = 0;
    for _ in 0..5 {
        let start = std::time::Instant::now();
        let mut slices: Vec<&'static [u8]> = Vec::with_capacity(files.len());
        for file in files {
            match map::map(std::path::Path::new(file)) {
                Some(bytes) => slices.push(bytes),
                None => {
                    eprintln!("nanorust-export: map {file}");
                    return ExitCode::FAILURE;
                }
            }
        }
        let Ok(universe) = nanorust_export::Universe::open(&slices) else {
            eprintln!("nanorust-export: universe failed");
            return ExitCode::FAILURE;
        };
        count = universe.records.len();
        best = best.min(start.elapsed());
    }
    let slices: Vec<&'static [u8]> = files.iter().filter_map(|file| map::map(std::path::Path::new(file))).collect();
    let universe = nanorust_export::Universe::open(&slices).expect("opened above");
    let paths = [
        "std::option::Option",
        "std::vec::Vec::push",
        "std::collections::HashMap::insert",
        "core::iter::Iterator::next",
        "std::string::String",
    ];
    let first = std::time::Instant::now();
    let found = paths.iter().filter(|path| universe.resolve(path).is_some()).count();
    println!(
        "{count} records mapped: map + Universe::open best of 5 {:.3} ms, first {} resolves (cold pages) {:.1} us, {found} found",
        best.as_secs_f64() * 1e3,
        paths.len(),
        first.elapsed().as_secs_f64() * 1e6
    );
    ExitCode::SUCCESS
}
