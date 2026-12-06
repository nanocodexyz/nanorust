use crate::config::{BACKEND_FILE, PINNED_TOOLCHAIN, nanorust_home};
use crate::store::{Store, write_atomic};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const BACKEND_CRATE: &str = "rustc_codegen_nanorust";
pub const SETUP_TARGET: &str = "setup";

fn find_source(given: Option<&str>) -> Option<PathBuf> {
    if let Some(given) = given {
        return Some(PathBuf::from(given));
    }
    if let Ok(source) = std::env::var("NANORUST_SOURCE")
        && !source.is_empty()
    {
        return Some(PathBuf::from(source));
    }
    let exe = std::env::current_exe().ok()?;
    exe.ancestors()
        .find(|directory| directory.join("bin").join("nanorust").join("Cargo.toml").is_file())
        .map(Path::to_path_buf)
}

pub fn source_toolchain(source: &Path) -> String {
    fs::read_to_string(source.join("rust-toolchain.toml"))
        .ok()
        .and_then(|text| {
            text.lines().find_map(|line| {
                let (name, value) = line.split_once('=')?;
                (name.trim() == "channel").then(|| value.trim().trim_matches('"').to_string())
            })
        })
        .unwrap_or_else(|| PINNED_TOOLCHAIN.to_string())
}

fn install_self(home: &Path) -> Result<PathBuf, String> {
    let exe = std::env::current_exe().map_err(|error| format!("cannot find own executable: {error}"))?;
    let bytes = fs::read(&exe).map_err(|error| format!("{}: {error}", exe.display()))?;
    let destination = home.join("bin").join("nanorust");
    write_atomic(&destination, &bytes, 0o755).map_err(|error| error.to_string())?;
    Ok(destination)
}

pub fn run(args: &[String]) -> i32 {
    let mut source = None;
    let mut index = 0usize;
    while index < args.len() {
        match args[index].as_str() {
            "--source" => {
                source = args.get(index + 1).map(String::as_str);
                index += 1;
            }
            other => {
                eprintln!("nanorust setup: unknown argument {other}");
                return 2;
            }
        }
        index += 1;
    }
    let home = nanorust_home();
    let store = match Store::open(&home.join("store")) {
        Ok(store) => store,
        Err(error) => {
            eprintln!("nanorust setup: {error}");
            return 1;
        }
    };
    match install_self(&home) {
        Ok(path) => println!("installed {}", path.display()),
        Err(error) => {
            eprintln!("nanorust setup: {error}");
            return 1;
        }
    }
    let Some(source) = find_source(source) else {
        eprintln!("nanorust setup: nanorust source not found; pass --source DIR (every crate builds with LLVM until then)");
        return 1;
    };
    let toolchain = source_toolchain(&source);
    if !source.join("crates").join(BACKEND_CRATE).join("Cargo.toml").is_file() {
        println!(
            "{} has no crates/{BACKEND_CRATE} yet: every crate builds with LLVM",
            source.display()
        );
        let _ = fs::remove_file(home.join("backend").join("current"));
        return 0;
    }
    println!("building {BACKEND_CRATE} in {} with {toolchain}", source.display());
    let source = fs::canonicalize(&source).unwrap_or(source);
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| source.join("target"))
        .join(SETUP_TARGET);
    let cargo_home = std::env::var_os("CARGO_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| crate::config::home_dir().join(".cargo"));
    let mut remaps = vec![(source.clone(), "/nanorust".to_string()), (cargo_home, "/cargo".to_string())];
    if let Ok(environment) = crate::driver::locate_toolchain(&toolchain) {
        remaps.push((environment.sysroot, "/sysroot".to_string()));
    }
    if !target.starts_with(&source) {
        remaps.push((target.clone(), "/nanorust/target".to_string()));
    }
    let flags: Vec<String> = remaps
        .iter()
        .map(|(from, to)| format!("--remap-path-prefix={}={to}", from.display()))
        .collect();
    let status = Command::new("cargo")
        .args(["build", "--release", "--locked", "-p", BACKEND_CRATE])
        .current_dir(&source)
        .env("RUSTUP_TOOLCHAIN", &toolchain)
        .env("CARGO_TARGET_DIR", &target)
        .env("CARGO_ENCODED_RUSTFLAGS", flags.join("\u{1f}"))
        .env_remove("RUSTFLAGS")
        .env_remove("RUSTC_WRAPPER")
        .env_remove("CARGO_BUILD_RUSTC_WRAPPER")
        .env_remove("NANORUST_WRAPPER")
        .env_remove("RUSTC")
        .status();
    match status {
        Ok(status) if status.success() => {}
        Ok(status) => {
            eprintln!("nanorust setup: building the backend failed ({status})");
            return 1;
        }
        Err(error) => {
            eprintln!("nanorust setup: cannot run cargo: {error}");
            return 1;
        }
    }
    let built = target.join("release").join(BACKEND_FILE);
    let bytes = match fs::read(&built) {
        Ok(bytes) => bytes,
        Err(error) => {
            eprintln!("nanorust setup: {}: {error}", built.display());
            return 1;
        }
    };
    let digest = nanorust::sha256::digest(&bytes);
    let installed = home.join("backend").join(digest.hex()).join(BACKEND_FILE);
    if let Err(error) = write_atomic(&installed, &bytes, 0o755) {
        eprintln!("nanorust setup: {error}");
        return 1;
    }
    store.note_written(&installed, &digest);
    let commit = Command::new("rustup")
        .args(["run", &toolchain, "rustc", "-vV"])
        .output()
        .ok()
        .and_then(|output| String::from_utf8(output.stdout).ok())
        .and_then(|version| crate::config::commit_of(&version).map(str::to_string))
        .unwrap_or_default();
    let pointer = home.join("backend").join("current");
    if let Err(error) = write_atomic(
        &pointer,
        format!("{}\n{toolchain}\n{commit}\n", installed.display()).as_bytes(),
        0o644,
    ) {
        eprintln!("nanorust setup: {error}");
        return 1;
    }
    println!("installed backend {} ({} bytes, sha256 {digest})", installed.display(), bytes.len());
    0
}
