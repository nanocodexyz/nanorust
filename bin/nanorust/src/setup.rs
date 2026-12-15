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

fn posix_quote(value: &str) -> String {
    let mut quoted = String::with_capacity(value.len() + 2);
    quoted.push('\'');
    for ch in value.chars() {
        if ch == '\'' {
            quoted.push_str("'\\''");
        } else {
            quoted.push(ch);
        }
    }
    quoted.push('\'');
    quoted
}

fn cargo_shim_script(installed_exe: &Path) -> String {
    let exe = posix_quote(&installed_exe.display().to_string());
    format!(
        "#!/bin/sh\n\
set -eu\n\
SHIM_DIR=$(CDPATH= cd -- \"$(dirname -- \"$0\")\" && pwd)\n\
SHIM_DIR_REAL=$(CDPATH= cd -- \"$SHIM_DIR\" && pwd -P 2>/dev/null || printf '%s' \"$SHIM_DIR\")\n\
OLD_PATH=${{PATH:-}}\n\
NEW_PATH=\n\
OLD_IFS=$IFS\n\
IFS=:\n\
set -f\n\
for entry in $OLD_PATH; do\n\
    [ -n \"$entry\" ] || continue\n\
    clean=${{entry%/}}\n\
    [ -n \"$clean\" ] || clean=/\n\
    if [ \"$clean\" = \"$SHIM_DIR\" ] || [ \"$clean\" = \"$SHIM_DIR_REAL\" ]; then\n\
        continue\n\
    fi\n\
    if [ -d \"$clean\" ]; then\n\
        entry_real=$(CDPATH= cd -- \"$clean\" 2>/dev/null && pwd -P 2>/dev/null || printf '%s' \"$clean\")\n\
        if [ \"$entry_real\" = \"$SHIM_DIR_REAL\" ]; then\n\
            continue\n\
        fi\n\
    fi\n\
    if [ -n \"$NEW_PATH\" ]; then\n\
        NEW_PATH=\"$NEW_PATH:$entry\"\n\
    else\n\
        NEW_PATH=\"$entry\"\n\
    fi\n\
done\n\
set +f\n\
IFS=$OLD_IFS\n\
PATH=$NEW_PATH\n\
export PATH\n\
REAL_CARGO=$(command -v cargo 2>/dev/null || true)\n\
if [ -n \"$REAL_CARGO\" ]; then\n\
    export NANORUST_REAL_CARGO=\"$REAL_CARGO\"\n\
fi\n\
export NANORUST_SHIM_ACTIVE=1\n\
exec {exe} \"$@\"\n"
    )
}

fn cargo_nanorust_script(installed_exe: &Path) -> String {
    let exe = posix_quote(&installed_exe.display().to_string());
    format!(
        "#!/bin/sh\n\
set -eu\n\
if [ \"${{1:-}}\" = \"nanorust\" ]; then\n\
    shift\n\
fi\n\
SHIM_DIR=$(CDPATH= cd -- \"$(dirname -- \"$0\")\" && pwd)\n\
SHIM_DIR_REAL=$(CDPATH= cd -- \"$SHIM_DIR\" && pwd -P 2>/dev/null || printf '%s' \"$SHIM_DIR\")\n\
OLD_PATH=${{PATH:-}}\n\
NEW_PATH=\n\
OLD_IFS=$IFS\n\
IFS=:\n\
set -f\n\
for entry in $OLD_PATH; do\n\
    [ -n \"$entry\" ] || continue\n\
    clean=${{entry%/}}\n\
    [ -n \"$clean\" ] || clean=/\n\
    if [ \"$clean\" = \"$SHIM_DIR\" ] || [ \"$clean\" = \"$SHIM_DIR_REAL\" ]; then\n\
        continue\n\
    fi\n\
    if [ -d \"$clean\" ]; then\n\
        entry_real=$(CDPATH= cd -- \"$clean\" 2>/dev/null && pwd -P 2>/dev/null || printf '%s' \"$clean\")\n\
        if [ \"$entry_real\" = \"$SHIM_DIR_REAL\" ]; then\n\
            continue\n\
        fi\n\
    fi\n\
    if [ -n \"$NEW_PATH\" ]; then\n\
        NEW_PATH=\"$NEW_PATH:$entry\"\n\
    else\n\
        NEW_PATH=\"$entry\"\n\
    fi\n\
done\n\
set +f\n\
IFS=$OLD_IFS\n\
PATH=$NEW_PATH\n\
export PATH\n\
REAL_CARGO=$(command -v cargo 2>/dev/null || true)\n\
if [ -n \"$REAL_CARGO\" ]; then\n\
    export NANORUST_REAL_CARGO=\"$REAL_CARGO\"\n\
fi\n\
PT_LIST=$(printf '%s' \"${{NANORUST_ENV_PASSTHROUGH:-}}\" | tr -d ' \\t\\r\\n')\n\
ENV_NAMES=$(awk 'BEGIN {{ for (k in ENVIRON) print k }}' 2>/dev/null | LC_ALL=C sort || env | sed -n 's|=.*||p' | LC_ALL=C sort -u)\n\
ORIG_ARGC=$#\n\
OLD_IFS=$IFS\n\
IFS='\n'\n\
set -f\n\
for k in $ENV_NAMES; do\n\
    case \"$k\" in\n\
        \"\"|[0-9]*|*[!A-Za-z0-9_]*) continue ;;\n\
    esac\n\
    explicit=0\n\
    if [ -n \"$PT_LIST\" ]; then\n\
        case \",$PT_LIST,\" in\n\
            *\",${{k}},\"*) explicit=1 ;;\n\
        esac\n\
    fi\n\
    if [ \"$explicit\" -eq 0 ]; then\n\
        case \"$k\" in\n\
            *TOKEN*|*SECRET*|*KEY*|*AUTH*|GITHUB_*|AWS_*|SSH_*) continue ;;\n\
        esac\n\
        case \"$k\" in\n\
            PATH|HOME|USER|TMPDIR|LANG|LC_*|TERM|TZ|CARGO_*|RUST*|CC|CXX|AR|LD|CFLAGS|CXXFLAGS|LDFLAGS|PKG_CONFIG_*|OPENSSL_*|LLVM_*|PROTOC*|NEXTEST_*|NANORUST_*|SOURCE_DATE_EPOCH) ;;\n\
            *) continue ;;\n\
        esac\n\
    fi\n\
    eval \"val=\\${{$k}}\"\n\
    set -- \"$@\" \"$k=$val\"\n\
done\n\
set +f\n\
IFS=$OLD_IFS\n\
set -- \"$@\" {exe}\n\
i=0\n\
while [ \"$i\" -lt \"$ORIG_ARGC\" ]; do\n\
    arg=$1\n\
    shift\n\
    set -- \"$@\" \"$arg\"\n\
    i=$((i + 1))\n\
done\n\
exec env -i \"$@\"\n"
    )
}

fn install_shims(shim_dir: &Path, installed_exe: &Path) -> Result<(PathBuf, PathBuf), String> {
    fs::create_dir_all(shim_dir).map_err(|error| format!("{}: {error}", shim_dir.display()))?;
    let exe_canonical = fs::canonicalize(installed_exe).unwrap_or_else(|_| installed_exe.to_path_buf());
    let cargo_shim = shim_dir.join("cargo");
    let wrapper_shim = shim_dir.join("cargo-nanorust");
    write_atomic(&cargo_shim, cargo_shim_script(&exe_canonical).as_bytes(), 0o755).map_err(|error| error.to_string())?;
    write_atomic(&wrapper_shim, cargo_nanorust_script(&exe_canonical).as_bytes(), 0o755).map_err(|error| error.to_string())?;
    Ok((cargo_shim, wrapper_shim))
}

pub fn run(args: &[String]) -> i32 {
    let mut source = None;
    let mut shim_dir: Option<PathBuf> = None;
    let mut shim_only = false;
    let mut index = 0usize;
    while index < args.len() {
        let arg = args[index].as_str();
        if arg == "--source" {
            source = args.get(index + 1).map(String::as_str);
            index += 1;
        } else if let Some(value) = arg.strip_prefix("--source=") {
            source = Some(value);
        } else if arg == "--shim" {
            let dir = args.get(index + 1).filter(|next| !next.starts_with('-')).map(PathBuf::from);
            if dir.is_some() {
                index += 1;
            }
            shim_dir = Some(dir.unwrap_or_else(|| nanorust_home().join("shims")));
        } else if let Some(value) = arg.strip_prefix("--shim=") {
            shim_dir = Some(if value.is_empty() {
                nanorust_home().join("shims")
            } else {
                PathBuf::from(value)
            });
        } else if arg == "--shim-only" {
            shim_only = true;
            let dir = args.get(index + 1).filter(|next| !next.starts_with('-')).map(PathBuf::from);
            if dir.is_some() {
                index += 1;
            }
            shim_dir = Some(dir.unwrap_or_else(|| nanorust_home().join("shims")));
        } else if let Some(value) = arg.strip_prefix("--shim-only=") {
            shim_only = true;
            shim_dir = Some(if value.is_empty() {
                nanorust_home().join("shims")
            } else {
                PathBuf::from(value)
            });
        } else {
            eprintln!("nanorust setup: unknown argument {arg}");
            return 2;
        }
        index += 1;
    }
    let home = nanorust_home();
    let installed_exe = match install_self(&home) {
        Ok(path) => {
            println!("installed {}", path.display());
            path
        }
        Err(error) => {
            eprintln!("nanorust setup: {error}");
            return 1;
        }
    };
    if let Some(dir) = &shim_dir {
        match install_shims(dir, &installed_exe) {
            Ok((cargo_shim, wrapper_shim)) => {
                println!("installed shim {}", cargo_shim.display());
                println!("installed shim {}", wrapper_shim.display());
            }
            Err(error) => {
                eprintln!("nanorust setup: {error}");
                return 1;
            }
        }
    }
    if shim_only {
        return 0;
    }
    let store = match Store::open(&home.join("store")) {
        Ok(store) => store,
        Err(error) => {
            eprintln!("nanorust setup: {error}");
            return 1;
        }
    };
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
