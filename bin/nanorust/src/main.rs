mod buildscript;
mod config;
mod daemon;
mod direct;
mod doctor;
mod driver;
mod fastpath;
mod fnstore;
mod http;
mod incremental;
mod jit_daemon;
mod lease;
mod mirror;
mod native;
mod native_build;
mod neutral;
mod noop;
mod runfast;
mod serve;
mod setup;
mod store;
mod storecmd;
mod toolchain;
mod verify;
mod worktree;
mod wrapper;

const USAGE: &str = "usage: nanorust <command> [args]
  build | check | test | run | bench | doc | <any cargo command>
                         run cargo with nanorust as the codegen backend and the store
      --llvm             compile every crate with LLVM
      --no-store         neither restore from nor add to the store
      --cold-front       compile eligible debug crates in-process via nanorust-front
      --no-rustc         panic loudly if any crate cannot compile without rustc
      --trace-rustc      print one line for every crate that still required rustc
      --jit              with test, run cached test objects through sibling nanorust-jit
      --native           compile and link workspace natively via nanorust-front and nanorust-ld with zero cargo and zero rustc
      --standalone       compile and link statically with zero cargo, zero rustc, zero gcc, and zero sysroot
      --daemon           execute standalone JIT through the resident in-process JIT daemon
      --socket PATH      Unix domain socket path for the resident JIT daemon
  jit-daemon <start|stop|status|run|evict> [--socket PATH] [--foreground] [--idle-secs N]
                         manage or invoke the resident in-process standalone JIT daemon
  bootstrap [--verify] [--jobs N] [--out-dir DIR]
                         compile workspace natively and verify T=1 == T=N / multi-stage SHA-256 fixed point
  setup [--source DIR] [--shim [DIR]] [--shim-only [DIR]]
                         build the backend and install it into ~/.nanorust (and optional PATH shims)
  doctor                 check the toolchain, backend and store
  verify [--timeout S] [--bisect] test|run [args...]
                         build and run with LLVM and with nanorust, compare results;
                         --bisect narrows a disagreement to one nanorust crate
  store stats            what the store holds and how builds used it
  store gc [--max-size SIZE] [--background]
                         evict the least recently used results (default 20G)
  store verify [--repair]
                         rehash every blob and check every record
  store serve [--listen ADDR] [--read-only] [--max-size SIZE] [--upstream URL[,URL...]]
              [--token TOK] [--write-token TOK] [--write-tokens-file PATH]
              [--read-token TOK] [--read-tokens-file PATH] [--quarantine-dir DIR]
                         serve this store over HTTP to other machines' NANORUST_REMOTE;
                         with --upstream, also fill misses from (and forward uploads to) those servers
  store push             upload the local store's entries the NANORUST_REMOTE server lacks
  store warm [--push] [--release] [--all-targets] [--locked] [--json] [--manifest-path PATH]...
                         build manifest(s) into the local store and optionally push entries to NANORUST_REMOTE
environment:
  NANORUST_HOME          state directory (default ~/.nanorust)
  NANORUST_STORE         store directory (default $NANORUST_HOME/store)
  NANORUST_BACKEND       path to librustc_codegen_nanorust.{so,dylib}
  NANORUST_LLVM_CRATES   comma-separated crates to build with LLVM ('*' for all)
  NANORUST_REMOTE        http://host:port of a 'nanorust store serve' (a comma list shards the cache): read on a local miss,
                         written after each compile (NANORUST_REMOTE_PUSH=0 to only read)
  NANORUST_REMOTE_TOKEN  bearer token the server requires, when it was started with one
  NANORUST_REMOTE_TOKEN_FILE
                         file containing a rotating bearer token (used when NANORUST_REMOTE_TOKEN is unset)
  NANORUST_NODE_TIER=0   reach NANORUST_REMOTE directly instead of through the per-node cache daemon
  NANORUST_NODE_DIR      per-node daemon directory (default ~/.nanorust/node), shared by every NANORUST_HOME
  NANORUST_NODE_IDLE_SECONDS
                         seconds the node daemon idles before it exits (default 600)
  NANORUST_NODE_MAX_SIZE size the node daemon keeps its store under (default 20G)
  NANORUST_TOOLCHAIN     rustup toolchain (default: the one setup recorded)
  NANORUST_HOST_OPT=0    leave crates that build scripts and proc macros link unoptimized
  NANORUST_HOST_UNITS=llvm
                         compile build scripts and proc macros with LLVM
  NANORUST_INCREMENTAL_STORE=0
                         neither seed rustc's incremental state from the store nor snapshot it
  NANORUST_STORE_MAX_SIZE
                         size the background store gc keeps the store under (default 20G)
  NANORUST_STORE_COMPRESS=0
                         disable LZ4 compression for store blobs
  NANORUST_LINKER=default
                         link with rustc's default linker instead of nanorust-ld (or mold)
  NANORUST_LINKER=mold   link with ld.mold instead of the nanorust-ld beside this driver
  NANORUST_BACKEND_BY_PATH=1
                         pass the backend to rustc by its path, not installed under a content name
  NANORUST_COLD_FRONT=1  compile eligible debug crates in-process via nanorust-front
  NANORUST_NO_RUSTC=1    panic loudly whenever a crate cannot compile without rustc
  NANORUST_TRACE_RUSTC=1 print one line for every crate that still required rustc
  NANORUST_TEST_JIT=1    run tests through sibling nanorust-jit without cargo or linker
  NANORUST_NATIVE=1      compile and link natively via nanorust-front and nanorust-ld with zero cargo and zero rustc
  NANORUST_STANDALONE=1  compile and link statically with zero cargo, zero rustc, zero gcc, and zero sysroot
  NANORUST_TELEMETRY_JSON
                         append one JSON summary line per driver invocation to this file
  NANORUST_TELEMETRY=1   print one compact telemetry line per driver invocation to stderr
  NANORUST_RESPECT_FOREIGN_WRAPPER=1
                         pass through to cargo when another RUSTC_WRAPPER is already set
  NANORUST_ENV_PASSTHROUGH
                         comma-separated extra env var names preserved by cargo-nanorust
  NANORUST_DEBUG=1       print one line per crate";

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
        if std::env::var_os("NANORUST_WRAPPER").is_some() && !raw.is_empty() {
            use std::os::unix::process::CommandExt;
            let error = std::process::Command::new(&raw[0]).args(&raw[1..]).exec();
            eprintln!("nanorust: {error}");
        }
        std::process::exit(1);
    };
    let code = run(&args);
    std::process::exit(code);
}

fn fast_standalone_jit_args(args: &[String]) -> bool {
    let mut has_standalone = std::env::var("NANORUST_STANDALONE").is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
    let mut has_jit = std::env::var("NANORUST_TEST_JIT").is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
    for arg in &args[1..] {
        if arg == "--" {
            break;
        }
        match arg.as_str() {
            "--standalone" => has_standalone = true,
            "--jit" => has_jit = true,
            "--llvm" | "--no-store" | "--cold-front" | "--no-rustc" | "--trace-rustc" | "-C" => return false,
            _ => {}
        }
    }
    has_standalone && has_jit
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
    if invoked == "rustdoc"
        && let Ok(rustdoc) = std::env::var("NANORUST_RUSTDOC")
    {
        return wrapper::run_rustdoc(&rustdoc, args);
    }
    if invoked == "nanorust-cc" || invoked == "nanorust-c++" {
        return native::cc(&invoked, args);
    }
    if invoked == "nanorust-ar" {
        return native::ar(args);
    }
    if invoked == runfast::RUNNER {
        return runfast::runner(args);
    }
    if let Some(first) = args.first()
        && std::env::var_os("NANORUST_WRAPPER").is_some()
        && wrapper::rustdoc_like(first)
    {
        return wrapper::run_rustdoc(first, &args[1..]);
    }
    if args.len() >= 2 && !wrapper::real_rustc(&args[0]) && wrapper::real_rustc(&args[1]) && std::env::var_os("NANORUST_WRAPPER").is_some()
    {
        let _ = wrapper::WORKSPACE_WRAPPER.set(args[0].clone());
        return wrapper::run(&args[1], &args[2..]);
    }
    if let Some(first) = args.first()
        && (wrapper::rustc_like(first) || (std::env::var_os("NANORUST_WRAPPER").is_some() && first.contains('/')))
    {
        if wrapper::rustc_like(first) {
            return wrapper::run(first, &args[1..]);
        }
        use std::os::unix::process::CommandExt;
        let error = std::process::Command::new(first).args(&args[1..]).exec();
        eprintln!("nanorust: cannot run {first}: {error}");
        return 1;
    }
    match args.first().map(String::as_str) {
        Some("__run-build-script") if args.len() >= 3 => return buildscript::run(&args[1], &args[2], &args[3..]),
        Some("__push") => return mirror::run_push(&args[1..]),
        Some("__node-serve") => return daemon::run_daemon(&args[1..]),
        Some("__jit-daemon-serve") => return jit_daemon::serve(&args[1..]),
        Some("__native-cc") => return native::run_cc(&args[1..]),
        Some("__native-ar") => return native::run_ar(&args[1..]),
        Some("__record-script") if args.len() >= 3 => return buildscript::run_deferred(&args[1], &args[2], &args[3..]),
        Some("__incremental-snapshot") => return incremental::run_snapshot(&args[1..]),
        Some("__store-bg-gc") => return storecmd::run_bg_gc(&args[1..]),
        Some("__record") => return wrapper::run_record(&args[1..]),
        _ => {}
    }
    let shim_active = std::env::var("NANORUST_SHIM_ACTIVE").is_ok_and(|value| value == "1") || invoked == "cargo";
    if shim_active {
        return driver::cargo(args);
    }
    match args.first().map(String::as_str) {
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
        Some("jit-daemon") => jit_daemon::run(&args[1..]),
        Some(sub @ ("test" | "t" | "run" | "r")) if fast_standalone_jit_args(args) => {
            let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("."));
            native_build::run(sub, args, &cwd, true, true)
        }
        Some(_) => driver::cargo(args),
    }
}
