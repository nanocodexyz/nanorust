mod config;
mod doctor;
mod http;
mod native;
mod native_build;
mod probe;
mod serve;
mod setup;
mod store;
mod storecmd;
mod verify;

const USAGE: &str = "usage: nanorust <command> [args]
  build | b [args]       compile and link workspace natively with zero cargo and zero rustc
  check | c [args]       type-check and compile workspace natively without linking binaries
  run   | r [args]       compile, link, and execute a workspace binary natively
  test  | t [args]       compile and execute workspace tests natively
      --standalone       compile and link statically with zero sysroot and zero libc
      --jit              execute standalone tests or binaries in-process without linking
      -j, --jobs N       parallel compilation workers
      -p, --package SPEC package(s) to build
      --bin NAME         binary target(s) to build
      --lib              compile only library targets
      --features LIST    comma/space-separated features to activate
      --all-features     activate all available features
      --no-default-features
                         do not activate default features
      --manifest-path P  path to Cargo.toml
      --target-dir DIR   directory for generated artifacts
  bootstrap [--verify] [--jobs N] [--out-dir DIR]
                         compile workspace natively and verify T=1 == T=N SHA-256 fixed point
  setup                  install nanorust and sibling native tools into ~/.nanorust/bin
  doctor                 check native tools, store, and optional remote cache
  verify [--jobs N] [--manifest-path P] [--bin NAME]
                         verify T=1 == T=N deterministic native build output
  store stats            what the store holds and how builds used it
  store gc [--max-size SIZE] [--background]
                         evict the least recently used results (default 20G)
  store verify [--repair]
                         rehash every blob and check every record
  store serve [--listen ADDR] [--read-only] [--max-size SIZE] [--upstream URL[,URL...]]
              [--token TOK] [--write-token TOK] [--write-tokens-file PATH]
              [--read-token TOK] [--read-tokens-file PATH] [--quarantine-dir DIR]
                         serve this store over HTTP to other machines' NANORUST_REMOTE
  store push             upload the local store's entries the NANORUST_REMOTE server lacks
  store warm [--push] [--manifest-path PATH]...
                         build manifest(s) natively into the local store and optionally push to NANORUST_REMOTE
environment:
  NANORUST_HOME          state directory (default ~/.nanorust)
  NANORUST_STORE         content-addressed store directory (default $NANORUST_HOME/store)
  NANORUST_REMOTE        http://host:port of a 'nanorust store serve'
  NANORUST_REMOTE_TOKEN  bearer token for NANORUST_REMOTE
  NANORUST_MAX_THREADS   maximum parallel worker threads
  NANORUST_STORE_MAX_SIZE
                         size the background store gc keeps the store under (default 20G)
  NANORUST_STORE_COMPRESS=0
                         disable LZ4 compression for store blobs
  NANORUST_DEBUG=1       print verbose diagnostic lines";

fn main() {
    if let Ok(name) = std::env::var("NANORUST_CANARY")
        && let Some(canary) = nanorust_sim_core::Canary::from_name(&name)
        && canary != nanorust_sim_core::Canary::None
    {
        nanorust_sim_core::arm(canary);
    }
    let raw: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    let Some(args) = raw
        .iter()
        .map(|arg| arg.to_str().map(str::to_string))
        .collect::<Option<Vec<String>>>()
    else {
        eprintln!("nanorust: arguments are not UTF-8");
        std::process::exit(1);
    };
    let code = run(&args);
    std::process::exit(code);
}

fn run(args: &[String]) -> i32 {
    let invoked = std::env::args_os()
        .next()
        .and_then(|argv0| {
            std::path::Path::new(&argv0)
                .file_name()
                .map(|name| name.to_string_lossy().into_owned())
        })
        .unwrap_or_default();
    if invoked == "nanorust-cc" || invoked == "nanorust-c++" {
        return native::cc(&invoked, args);
    }
    if invoked == "nanorust-ar" {
        return native::ar(args);
    }
    if probe::is_rustc_probe_invocation(args) {
        return probe::run(args);
    }
    match args.first().map(String::as_str) {
        Some("__native-cc") => native::run_cc(&args[1..]),
        Some("__native-ar") => native::run_ar(&args[1..]),
        Some("__store-bg-gc") => storecmd::run_bg_gc(&args[1..]),
        None | Some("-h" | "--help" | "help") => {
            println!("{USAGE}");
            if args.is_empty() { 2 } else { 0 }
        }
        Some("-V" | "--version" | "version") => {
            println!("nanorust {}", env!("CARGO_PKG_VERSION"));
            0
        }
        Some("setup") => setup::run(&args[1..]),
        Some("doctor") => doctor::run(&args[1..]),
        Some("store") => storecmd::run(&args[1..]),
        Some("verify") => verify::run(&args[1..]),
        Some("bootstrap") => native_build::run_bootstrap(&args[1..]),
        Some(sub @ ("build" | "b" | "check" | "c" | "run" | "r" | "test" | "t")) => {
            if std::env::var_os("NANORUST_TIER").is_none() {
                unsafe {
                    std::env::set_var("NANORUST_TIER", "auto");
                }
            }
            let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("."));
            native_build::run(sub, args, &cwd, false, false)
        }
        Some(other) => {
            eprintln!("nanorust: unknown command '{other}'\n{USAGE}");
            2
        }
    }
}
