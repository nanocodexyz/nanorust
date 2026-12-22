use crate::config::nanorust_home;
use crate::store::{Store, write_atomic};
use std::fs;
use std::path::PathBuf;

pub fn run(args: &[String]) -> i32 {
    if !args.is_empty() {
        eprintln!("nanorust setup: unsupported arguments");
        return 2;
    }
    let home = nanorust_home();
    let exe = match std::env::current_exe() {
        Ok(exe) => exe,
        Err(error) => {
            eprintln!("nanorust setup: cannot locate executable: {error}");
            return 1;
        }
    };
    let bin_dir = home.join("bin");
    let tools = [
        "nanorust",
        "nanorust-ld",
        "nanorust-front",
        "nanorust-jit",
        "nanorust-ir",
        "nanorust-export",
        "nanorust-syntax",
    ];
    let src_dir = exe.parent().map(PathBuf::from).unwrap_or_default();
    for tool in tools {
        let src = if tool == "nanorust" { exe.clone() } else { src_dir.join(tool) };
        if !src.is_file() {
            continue;
        }
        let bytes = match fs::read(&src) {
            Ok(bytes) => bytes,
            Err(error) => {
                eprintln!("nanorust setup: {}: {error}", src.display());
                return 1;
            }
        };
        let dst = bin_dir.join(tool);
        if let Err(error) = write_atomic(&dst, &bytes, 0o755) {
            eprintln!("nanorust setup: {}: {error}", dst.display());
            return 1;
        }
        println!("installed {}", dst.display());
    }
    if let Err(error) = Store::open(&home.join("store")) {
        eprintln!("nanorust setup: {error}");
        return 1;
    }
    0
}
