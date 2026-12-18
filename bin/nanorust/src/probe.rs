use crate::native_build;
use nanorust_syntax::Edition;
use std::env;
use std::fs;
use std::io::Read;
use std::path::PathBuf;

const PROBE_RUSTC_RELEASE: &str = "1.88.0";

pub fn is_rustc_probe_invocation(args: &[String]) -> bool {
    if env::var("NANORUST_PROBE_RUSTC").is_ok_and(|v| v == "1") {
        return true;
    }
    let Some(first) = args.first().map(String::as_str) else {
        return false;
    };
    if matches!(
        first,
        "build"
            | "b"
            | "check"
            | "c"
            | "run"
            | "r"
            | "test"
            | "t"
            | "bootstrap"
            | "setup"
            | "doctor"
            | "store"
            | "verify"
            | "help"
            | "-h"
            | "--help"
            | "version"
            | "__native-cc"
            | "__native-ar"
            | "__store-bg-gc"
    ) {
        return false;
    }
    let mut has_version = false;
    let mut has_verbose = false;
    for arg in args {
        let a = arg.as_str();
        if a == "-vV" || a == "-Vv" {
            return true;
        }
        if a == "-V" || a == "--version" {
            has_version = true;
        }
        if a == "-v" || a == "--verbose" {
            has_verbose = true;
        }
        if a == "--print"
            || a.starts_with("--print=")
            || a == "--crate-name"
            || a.starts_with("--crate-name=")
            || a == "--crate-type"
            || a.starts_with("--crate-type=")
            || a == "--emit"
            || a.starts_with("--emit=")
            || a == "--edition"
            || a.starts_with("--edition=")
            || a == "--out-dir"
            || a.starts_with("--out-dir=")
            || a == "--cap-lints"
            || a.starts_with("--cap-lints=")
            || a == "--cfg"
            || a.starts_with("--cfg=")
            || a == "--check-cfg"
            || a.starts_with("--check-cfg=")
            || a == "--extern"
            || a.starts_with("--extern=")
            || a == "--error-format"
            || a.starts_with("--error-format=")
            || a == "--target"
            || a.starts_with("--target=")
            || a == "-"
            || a.ends_with(".rs")
        {
            return true;
        }
    }
    has_version && has_verbose
}

pub fn run(args: &[String]) -> i32 {
    let host = native_build::host_triple();
    let mut version = false;
    let mut verbose = false;
    let mut prints: Vec<String> = Vec::new();
    let mut crate_name = String::from("probe");
    let mut crate_types: Vec<String> = Vec::new();
    let mut edition = Edition::E2021;
    let mut out_dir: Option<PathBuf> = None;
    let mut out_file: Option<PathBuf> = None;
    let mut emits: Vec<String> = Vec::new();
    let mut extra_cfgs: Vec<(String, Option<String>)> = Vec::new();
    let mut input_path: Option<String> = None;
    let mut read_stdin = false;

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-V" | "--version" => version = true,
            "-v" | "--verbose" => verbose = true,
            "-vV" | "-Vv" => {
                version = true;
                verbose = true;
            }
            "--print" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    prints.push(v.clone());
                }
            }
            "--crate-name" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    crate_name = v.clone();
                }
            }
            "--crate-type" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    for part in v.split(',') {
                        if !part.is_empty() {
                            crate_types.push(part.to_string());
                        }
                    }
                }
            }
            "--edition" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    edition = parse_edition(v);
                }
            }
            "--out-dir" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    out_dir = Some(PathBuf::from(v));
                }
            }
            "-o" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    out_file = Some(PathBuf::from(v));
                }
            }
            "--emit" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    for part in v.split(',') {
                        if !part.is_empty() {
                            emits.push(part.to_string());
                        }
                    }
                }
            }
            "--cfg" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    push_cfg(&mut extra_cfgs, v);
                }
            }
            "--target"
            | "--cap-lints"
            | "--check-cfg"
            | "--extern"
            | "--error-format"
            | "--color"
            | "--sysroot"
            | "-C"
            | "-L"
            | "-l"
            | "-Z"
            | "-W"
            | "-A"
            | "-D"
            | "-F"
            | "--remap-path-prefix" => {
                i += 1;
            }
            "-" => read_stdin = true,
            _ if arg.starts_with("--print=") => {
                prints.push(arg["--print=".len()..].to_string());
            }
            _ if arg.starts_with("--crate-name=") => {
                crate_name = arg["--crate-name=".len()..].to_string();
            }
            _ if arg.starts_with("--crate-type=") => {
                for part in arg["--crate-type=".len()..].split(',') {
                    if !part.is_empty() {
                        crate_types.push(part.to_string());
                    }
                }
            }
            _ if arg.starts_with("--edition=") => {
                edition = parse_edition(&arg["--edition=".len()..]);
            }
            _ if arg.starts_with("--out-dir=") => {
                out_dir = Some(PathBuf::from(&arg["--out-dir=".len()..]));
            }
            _ if arg.starts_with("--emit=") => {
                for part in arg["--emit=".len()..].split(',') {
                    if !part.is_empty() {
                        emits.push(part.to_string());
                    }
                }
            }
            _ if arg.starts_with("--cfg=") => {
                push_cfg(&mut extra_cfgs, &arg["--cfg=".len()..]);
            }
            _ if arg.starts_with('-') => {}
            _ => {
                if input_path.is_none() {
                    input_path = Some(arg.to_string());
                }
            }
        }
        i += 1;
    }

    if version {
        println!("rustc {PROBE_RUSTC_RELEASE} (nanorust {} 2026-01-01)", env!("CARGO_PKG_VERSION"));
        if verbose {
            println!("binary: rustc");
            println!("commit-hash: nanorust");
            println!("commit-date: 2026-01-01");
            println!("host: {host}");
            println!("release: {PROBE_RUSTC_RELEASE}");
            println!("LLVM version: 20.1.0");
        }
        return 0;
    }

    if !prints.is_empty() {
        for kind in &prints {
            match kind.as_str() {
                "cfg" => {
                    let mut cfgs = native_build::default_host_cfg();
                    cfgs.push(("panic".to_string(), Some("unwind".to_string())));
                    cfgs.push(("target_has_atomic_equal_alignment".to_string(), Some("8".to_string())));
                    cfgs.push(("target_has_atomic_equal_alignment".to_string(), Some("16".to_string())));
                    cfgs.push(("target_has_atomic_equal_alignment".to_string(), Some("32".to_string())));
                    cfgs.push(("target_has_atomic_equal_alignment".to_string(), Some("64".to_string())));
                    cfgs.push(("target_has_atomic_equal_alignment".to_string(), Some("ptr".to_string())));
                    cfgs.push(("target_has_atomic_load_store".to_string(), Some("8".to_string())));
                    cfgs.push(("target_has_atomic_load_store".to_string(), Some("16".to_string())));
                    cfgs.push(("target_has_atomic_load_store".to_string(), Some("32".to_string())));
                    cfgs.push(("target_has_atomic_load_store".to_string(), Some("64".to_string())));
                    cfgs.push(("target_has_atomic_load_store".to_string(), Some("ptr".to_string())));
                    if cfg!(target_arch = "x86_64") {
                        cfgs.push(("target_feature".to_string(), Some("fxsr".to_string())));
                        cfgs.push(("target_feature".to_string(), Some("sse".to_string())));
                        cfgs.push(("target_feature".to_string(), Some("sse2".to_string())));
                    } else if cfg!(target_arch = "aarch64") {
                        cfgs.push(("target_feature".to_string(), Some("neon".to_string())));
                    }
                    cfgs.extend(extra_cfgs.iter().cloned());
                    cfgs.sort();
                    cfgs.dedup();
                    for (k, v) in cfgs {
                        if let Some(val) = v {
                            println!("{k}=\"{val}\"");
                        } else {
                            println!("{k}");
                        }
                    }
                }
                "target-libdir" => {
                    if let Some(dir) = native_build::probe_sysroot_lib_dir() {
                        println!("{}", dir.display());
                    } else {
                        println!("/usr/lib");
                    }
                }
                "sysroot" => {
                    if let Some(dir) = native_build::probe_sysroot_lib_dir()
                        && let Some(root) = dir
                            .parent()
                            .and_then(|p| p.parent())
                            .and_then(|p| p.parent())
                            .and_then(|p| p.parent())
                    {
                        println!("{}", root.display());
                    } else {
                        println!("/usr");
                    }
                }
                "crate-name" => {
                    println!("{crate_name}");
                }
                "file-names" => {
                    if crate_types.is_empty() {
                        println!("lib{crate_name}.rlib");
                    } else {
                        for ct in &crate_types {
                            match ct.as_str() {
                                "bin" => println!("{crate_name}"),
                                "cdylib" | "dylib" | "proc-macro" => println!("lib{crate_name}.so"),
                                "staticlib" => println!("lib{crate_name}.a"),
                                _ => println!("lib{crate_name}.rlib"),
                            }
                        }
                    }
                }
                "target-list" | "host-tuple" => {
                    println!("{host}");
                }
                _ => {}
            }
        }
        return 0;
    }

    let (source_name, source) = if read_stdin {
        let mut buf = String::new();
        if std::io::stdin().read_to_string(&mut buf).is_err() {
            eprintln!("error: failed to read probe source from stdin");
            return 1;
        }
        ("<stdin>".to_string(), buf)
    } else if let Some(path) = input_path {
        match fs::read_to_string(&path) {
            Ok(text) => (path, text),
            Err(err) => {
                eprintln!("error: couldn't read {path}: {err}");
                return 1;
            }
        }
    } else {
        return 0;
    };

    if has_unstable_feature_attr(&source) {
        eprintln!("error[E0554]: #![feature] may not be used on the stable release channel");
        return 1;
    }

    match native_build::probe_check_source(&source_name, &source, &crate_name, edition, &extra_cfgs) {
        Ok(()) => {
            if let Some(ref dir) = out_dir {
                let _ = fs::create_dir_all(dir);
                for emit in &emits {
                    let kind = emit.split('=').next().unwrap_or(emit);
                    match kind {
                        "dep-info" => {
                            let _ = fs::write(dir.join(format!("{crate_name}.d")), format!("{crate_name}: {source_name}\n"));
                        }
                        "metadata" => {
                            let _ = fs::write(dir.join(format!("lib{crate_name}.rmeta")), b"");
                        }
                        "llvm-ir" => {
                            let _ = fs::write(dir.join(format!("{crate_name}.ll")), b"");
                        }
                        "obj" => {
                            let _ = fs::write(dir.join(format!("{crate_name}.o")), b"");
                        }
                        _ => {}
                    }
                }
            }
            if let Some(ref out) = out_file {
                let _ = fs::write(out, b"");
            }
            0
        }
        Err(err) => {
            eprintln!("error: {err}");
            1
        }
    }
}

fn parse_edition(raw: &str) -> Edition {
    match raw {
        "2015" => Edition::E2015,
        "2018" => Edition::E2018,
        "2021" => Edition::E2021,
        "2024" => Edition::E2024,
        _ => Edition::E2021,
    }
}

fn push_cfg(out: &mut Vec<(String, Option<String>)>, raw: &str) {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return;
    }
    if let Some((k, v)) = trimmed.split_once('=') {
        let val = v.trim().trim_matches('"').to_string();
        out.push((k.trim().to_string(), Some(val)));
    } else {
        out.push((trimmed.to_string(), None));
    }
}

fn has_unstable_feature_attr(source: &str) -> bool {
    for line in source.lines() {
        let trimmed = line.trim();
        let bytes = trimmed.as_bytes();
        if bytes.first() == Some(&b'/') && bytes.get(1) == Some(&b'/') {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("#!") {
            let inner = rest.trim_start();
            if inner.starts_with("[feature(") || inner.starts_with("[ feature(") {
                return true;
            }
        }
    }
    false
}
