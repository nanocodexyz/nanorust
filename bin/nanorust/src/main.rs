mod buildscript;
mod config;
mod direct;
mod doctor;
mod driver;
mod fastpath;
mod fnstore;
mod http;
mod incremental;
mod mirror;
mod native;
mod neutral;
mod noop;
mod runfast;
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
      --jit              with test, run tests through sibling nanorust-jit
  setup [--source DIR]   build the backend and install it into ~/.nanorust
  doctor                 check the toolchain, backend and store
  verify [--timeout S] [--bisect] test|run [args...]
                         build and run with LLVM and with nanorust, compare results;
                         --bisect narrows a disagreement to one nanorust crate
  store stats            what the store holds and how builds used it
  store gc [--max-size SIZE]
                         evict the least recently used results (default 20G)
  store verify [--repair]
                         rehash every blob and check every record
  store serve [--listen ADDR] [--read-only]
                         serve this store over HTTP to other machines' NANORUST_REMOTE
  store push             upload the local store's entries the NANORUST_REMOTE server lacks
environment:
  NANORUST_HOME          state directory (default ~/.nanorust)
  NANORUST_STORE         store directory (default $NANORUST_HOME/store)
  NANORUST_BACKEND       path to librustc_codegen_nanorust.so
  NANORUST_LLVM_CRATES   comma-separated crates to build with LLVM ('*' for all)
  NANORUST_REMOTE        http://host:port of a 'nanorust store serve': read on a local miss,
                         written after each compile (NANORUST_REMOTE_PUSH=0 to only read)
  NANORUST_REMOTE_TOKEN  bearer token the server requires, when it was started with one
  NANORUST_TOOLCHAIN     rustup toolchain (default: the one setup recorded)
  NANORUST_HOST_OPT=0    leave crates that build scripts and proc macros link unoptimized
  NANORUST_HOST_UNITS=llvm
                         compile build scripts and proc macros with LLVM
  NANORUST_INCREMENTAL_STORE=0
                         neither seed rustc's incremental state from the store nor snapshot it
  NANORUST_STORE_MAX_SIZE
                         size the background store gc keeps the store under (default 20G)
  NANORUST_LINKER=default
                         link with rustc's default linker instead of nanorust-ld (or mold)
  NANORUST_LINKER=mold   link with ld.mold instead of the nanorust-ld beside this driver
  NANORUST_BACKEND_BY_PATH=1
                         pass the backend to rustc by its path, not installed under a content name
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

fn run(args: &[String]) -> i32 {
    let invoked_as_rustdoc = std::env::args_os()
        .next()
        .is_some_and(|argv0| std::path::Path::new(&argv0).file_name().is_some_and(|name| name == "rustdoc"));
    if invoked_as_rustdoc && let Ok(rustdoc) = std::env::var("NANORUST_RUSTDOC") {
        return wrapper::run_rustdoc(&rustdoc, args);
    }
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
        None | Some("-h" | "--help" | "help") => {
            println!("{USAGE}");
            if args.is_empty() { 2 } else { 0 }
        }
        Some("-V" | "--version" | "version") => {
            println!("nanorust {}", env!("CARGO_PKG_VERSION"));
            0
        }
        Some("__run-build-script") if args.len() >= 3 => buildscript::run(&args[1], &args[2], &args[3..]),
        Some("__push") => mirror::run_push(&args[1..]),
        Some("__native-cc") => native::run_cc(&args[1..]),
        Some("__native-ar") => native::run_ar(&args[1..]),
        Some("__record-script") if args.len() >= 3 => buildscript::run_deferred(&args[1], &args[2], &args[3..]),
        Some("__incremental-snapshot") => incremental::run_snapshot(&args[1..]),
        Some("__record") => wrapper::run_record(&args[1..]),
        Some("setup") => setup::run(&args[1..]),
        Some("doctor") => doctor::run(&args[1..]),
        Some("store") => storecmd::run(&args[1..]),
        Some("verify") => verify::run(&args[1..]),
        Some(_) => {
            if let Some(code) = try_test_jit(args) {
                return code;
            }
            driver::cargo(args)
        }
    }
}

fn try_test_jit(args: &[String]) -> Option<i32> {
    let separator = args.iter().position(|arg| arg == "--").unwrap_or(args.len());
    let head = &args[..separator];
    let mut subcommand_idx: Option<usize> = None;
    let mut jit_idx: Option<usize> = None;
    for (index, arg) in head.iter().enumerate() {
        if arg == "--jit" {
            if jit_idx.is_none() {
                jit_idx = Some(index);
            }
            continue;
        }
        if subcommand_idx.is_none() && !arg.starts_with('-') && !arg.starts_with('+') {
            subcommand_idx = Some(index);
        }
    }
    let sub_idx = subcommand_idx?;
    let sub = head[sub_idx].as_str();
    if (sub != "test" && sub != "t") || jit_idx.is_none() {
        return None;
    }
    let mut forwarded = Vec::with_capacity(args.len());
    forwarded.push("test".to_string());
    for (index, arg) in head.iter().enumerate() {
        if index == sub_idx || arg == "--jit" {
            continue;
        }
        forwarded.push(arg.clone());
    }
    if separator < args.len() {
        forwarded.extend(args[separator..].iter().cloned());
    }
    let sibling = std::env::current_exe()
        .ok()
        .and_then(|exe| exe.parent().map(|dir| dir.join("nanorust-jit")))
        .filter(|path| path.is_file());
    let program = sibling.unwrap_or_else(|| std::path::PathBuf::from("nanorust-jit"));
    match std::process::Command::new(&program).args(&forwarded).status() {
        Ok(status) => Some(status.code().unwrap_or(1)),
        Err(error) => {
            eprintln!("nanorust: failed to launch {}: {error}", program.display());
            Some(1)
        }
    }
}
