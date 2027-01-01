mod config;
mod doctor;
mod http;
mod mcp;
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
  doctor [--json]        check sysroot, native tools, store, build cache, and system resources
  cc-wrap <cc> [args...] cache single-file C/C++ translation unit compilations via Store
  mcp [--cwd DIR] [--timeout SECS]
                         run stdio JSON-RPC 2.0 MCP server (protocol 2024-11-05)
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
  hydrate <path>         hydrate NRSTUB01 and NRXSTUB1 thin stubs in place
  stub <write|inspect|symlink> [args]
                         manage NRSTUB01 pointer stubs and NRXSTUB1 self-hydrating exec stubs
  delta <encode|decode> [args]
                         encode or decode NRBD0001 striped parallel binary deltas
  hash <path> [--threads N] [--striped [STRIPE_BYTES]]
                         compute parallel pread SHA-256 or striped Merkle hash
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
  NANORUST_TRACE_FILE    append per-crate JSONL build trace records to PATH
  NANORUST_BUILD_CACHE=0 disable content-addressed build.rs result cache
  NANORUST_CC_WRAP=1     intercept build.rs CC/CXX invocations through cc-wrap cache
  NANORUST_DEBUG=1       print verbose diagnostic lines";

fn main() {
    if let Ok(name) = std::env::var("NANORUST_CANARY")
        && let Some(canary) = nanorust_sim_core::Canary::from_name(&name)
        && canary != nanorust_sim_core::Canary::None
    {
        nanorust_sim_core::arm(canary);
    }
    let invoked = std::env::args_os()
        .next()
        .and_then(|argv0| {
            std::path::Path::new(&argv0)
                .file_name()
                .map(|name| name.to_string_lossy().into_owned())
        })
        .unwrap_or_default();
    let raw: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    if invoked == nanorust::thin_stub::EXEC_STUB_BIN_NAME {
        let code = run_exec_stub(&raw);
        std::process::exit(code);
    }
    let Some(args) = raw
        .iter()
        .map(|arg| arg.to_str().map(str::to_string))
        .collect::<Option<Vec<String>>>()
    else {
        eprintln!("nanorust: arguments are not UTF-8");
        std::process::exit(1);
    };
    let code = run(&invoked, &args);
    std::process::exit(code);
}

fn run_exec_stub(raw_args: &[std::ffi::OsString]) -> i32 {
    use std::os::unix::process::CommandExt as _;
    let Some(invoked_path) = raw_args.first() else {
        eprintln!("nanorust-exec-stub: missing target stub path");
        return 2;
    };
    let target_path = std::fs::canonicalize(invoked_path).unwrap_or_else(|_| std::path::PathBuf::from(invoked_path));
    let config = config::Config::from_env();
    let store = match store::Store::open(&config.store) {
        Ok(store) => store,
        Err(err) => {
            eprintln!("nanorust-exec-stub: cannot open store: {err}");
            return 1;
        }
    };
    let mirror = http::direct_from_env(&config.home);
    let exec_path = match store.hydrate_exec_for_run(&target_path, mirror.as_ref()) {
        Ok(path) => path,
        Err(err) => {
            eprintln!("nanorust-exec-stub: failed to hydrate {}: {err}", target_path.display());
            return 1;
        }
    };
    let err = std::process::Command::new(&exec_path)
        .arg0(invoked_path)
        .args(&raw_args[1..])
        .exec();
    eprintln!("nanorust-exec-stub: exec {} failed: {err}", exec_path.display());
    126
}

fn run(invoked: &str, args: &[String]) -> i32 {
    if invoked == "nanorust-cc-wrap" || invoked == "nanorust-cxx-wrap" {
        let var = if invoked == "nanorust-cxx-wrap" {
            "NANORUST_REAL_CXX"
        } else {
            "NANORUST_REAL_CC"
        };
        let fallback = if invoked == "nanorust-cxx-wrap" { "c++" } else { "cc" };
        let real_cc = std::env::var(var)
            .ok()
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| fallback.to_string());
        let store_root = nanorust::build_cache::store_root_from_env();
        return nanorust::build_cache::run_cc_wrap(&real_cc, args, &store_root);
    }
    if invoked == "nanorust-cc" || invoked == "nanorust-c++" {
        return native::cc(invoked, args);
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
        Some("cc-wrap") => nanorust::build_cache::run_cc_wrap_cli(&args[1..]),
        Some("mcp") => mcp::run(&args[1..]),
        Some("store") => storecmd::run(&args[1..]),
        Some("hydrate") => run_hydrate(&args[1..]),
        Some("stub") => run_stub(&args[1..]),
        Some("delta") => run_delta(&args[1..]),
        Some("hash") => run_hash(&args[1..]),
        Some("wan") => run_wan(&args[1..]),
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

fn run_hydrate(args: &[String]) -> i32 {
    let Some(first) = args.first() else {
        eprintln!("usage: nanorust hydrate [--overlay <dst>] <path>");
        return 2;
    };
    let config = config::Config::from_env();
    let store = match store::Store::open(&config.store) {
        Ok(store) => store,
        Err(err) => {
            eprintln!("nanorust hydrate: {err}");
            return 1;
        }
    };
    let mirror = http::direct_from_env(&config.home);
    if first == "--overlay" {
        let (Some(dst), Some(src)) = (args.get(1), args.get(2)) else {
            eprintln!("usage: nanorust hydrate --overlay <dst> <stub-path>");
            return 2;
        };
        let info = match nanorust::thin_stub::inspect_path(std::path::Path::new(src)) {
            Ok(Some(info)) => info,
            Ok(None) => {
                eprintln!("nanorust hydrate: {src} is not a stub");
                return 1;
            }
            Err(err) => {
                eprintln!("nanorust hydrate: {err}");
                return 1;
            }
        };
        let dst_path = std::path::Path::new(dst);
        match store.hardlink_blob_readonly(&info.digest, dst_path) {
            Ok(true) => {
                println!("overlay hardlinked");
                return 0;
            }
            Ok(false) => match store.materialize_blob_preserving_mtime(&info.digest, info.size_bytes, dst_path, info.is_executable, None) {
                Ok(_) => {
                    println!("overlay materialized");
                    return 0;
                }
                Err(err) => {
                    eprintln!("nanorust hydrate: {err}");
                    return 1;
                }
            },
            Err(err) => {
                eprintln!("nanorust hydrate: {err}");
                return 1;
            }
        }
    }
    match store.hydrate_path_recursive(std::path::Path::new(first), mirror.as_ref()) {
        Ok(count) => {
            println!("hydrated {count}");
            0
        }
        Err(err) => {
            eprintln!("nanorust hydrate: {err}");
            1
        }
    }
}

fn run_stub(args: &[String]) -> i32 {
    match args.first().map(String::as_str) {
        Some("inspect") => {
            let Some(path) = args.get(1) else {
                eprintln!("usage: nanorust stub inspect <path>");
                return 2;
            };
            match nanorust::thin_stub::inspect_logical(std::path::Path::new(path)) {
                Ok(info) => {
                    let kind = match info.stub_kind {
                        Some(nanorust::thin_stub::StubKind::Pointer) => "NRSTUB01",
                        Some(nanorust::thin_stub::StubKind::Exec) => "NRXSTUB1",
                        None => "real",
                    };
                    println!(
                        "{{\"is_stub\":{},\"stub_kind\":\"{kind}\",\"digest\":\"{}\",\"size_bytes\":{},\"is_executable\":{},\"artifact_kind\":\"{}\"}}",
                        info.is_stub,
                        info.digest.hex(),
                        info.size_bytes,
                        info.is_executable,
                        info.artifact_kind.as_str()
                    );
                    0
                }
                Err(err) => {
                    eprintln!("nanorust stub inspect: {err}");
                    1
                }
            }
        }
        Some("symlink") => {
            let Some(dir) = args.get(1) else {
                eprintln!("usage: nanorust stub symlink <bin-dir>");
                return 2;
            };
            let exe = match std::env::current_exe() {
                Ok(exe) => exe,
                Err(err) => {
                    eprintln!("nanorust stub symlink: {err}");
                    return 1;
                }
            };
            match nanorust::thin_stub::ensure_exec_stub_symlink(std::path::Path::new(dir), &exe) {
                Ok(link) => {
                    println!("{}", link.display());
                    0
                }
                Err(err) => {
                    eprintln!("nanorust stub symlink: {err}");
                    1
                }
            }
        }
        Some("write") => {
            let Some(target) = args.get(1) else {
                eprintln!(
                    "usage: nanorust stub write <path> [--from <src>] [--digest <hex> --size <n>] [--mode pointer|exec] [--kind <kind>] [--exec] [--stub-bin <path>]"
                );
                return 2;
            };
            let mut from_path: Option<String> = None;
            let mut digest_opt: Option<nanorust::sha256::Digest> = None;
            let mut size_opt: Option<u64> = None;
            let mut mode = "pointer".to_string();
            let mut kind_opt: Option<nanorust::thin_stub::ArtifactKind> = None;
            let mut is_exec = false;
            let mut stub_bin: Option<String> = None;
            let mut i = 2usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--from" => {
                        i += 1;
                        from_path = args.get(i).cloned();
                    }
                    "--digest" => {
                        i += 1;
                        digest_opt = args.get(i).and_then(|s| nanorust::sha256::Digest::from_hex(s));
                    }
                    "--size" => {
                        i += 1;
                        size_opt = args.get(i).and_then(|s| s.parse::<u64>().ok());
                    }
                    "--mode" => {
                        i += 1;
                        if let Some(m) = args.get(i) {
                            mode = m.clone();
                        }
                    }
                    "--kind" => {
                        i += 1;
                        kind_opt = args.get(i).and_then(|s| nanorust::thin_stub::ArtifactKind::from_name(s));
                    }
                    "--exec" => {
                        is_exec = true;
                    }
                    "--stub-bin" => {
                        i += 1;
                        stub_bin = args.get(i).cloned();
                    }
                    other => {
                        eprintln!("nanorust stub write: unknown flag {other}");
                        return 2;
                    }
                }
                i += 1;
            }
            let config = config::Config::from_env();
            let store = match store::Store::open(&config.store) {
                Ok(store) => store,
                Err(err) => {
                    eprintln!("nanorust stub write: {err}");
                    return 1;
                }
            };
            if let Some(src) = from_path {
                match std::fs::read(&src) {
                    Ok(bytes) => {
                        size_opt = Some(bytes.len() as u64);
                        match store.put_blob_bytes(&bytes) {
                            Ok(d) => digest_opt = Some(d),
                            Err(err) => {
                                eprintln!("nanorust stub write: {err}");
                                return 1;
                            }
                        }
                    }
                    Err(err) => {
                        eprintln!("nanorust stub write: {src}: {err}");
                        return 1;
                    }
                }
            }
            let (Some(digest), Some(size_bytes)) = (digest_opt, size_opt) else {
                eprintln!("nanorust stub write: provide --from or both --digest and --size");
                return 2;
            };
            let target_path = std::path::Path::new(target);
            if mode == "exec" {
                let interp = match stub_bin {
                    Some(bin) => bin,
                    None => {
                        let bin_dir = config.home.join("bin");
                        let exe = match std::env::current_exe() {
                            Ok(exe) => exe,
                            Err(err) => {
                                eprintln!("nanorust stub write: {err}");
                                return 1;
                            }
                        };
                        match nanorust::thin_stub::ensure_exec_stub_symlink(&bin_dir, &exe) {
                            Ok(link) => link.to_string_lossy().into_owned(),
                            Err(err) => {
                                eprintln!("nanorust stub write: {err}");
                                return 1;
                            }
                        }
                    }
                };
                let stub = match nanorust::thin_stub::ExecStub::new(interp, digest, size_bytes) {
                    Ok(stub) => stub,
                    Err(err) => {
                        eprintln!("nanorust stub write: {err}");
                        return 1;
                    }
                };
                if let Err(err) = store.write_exec_stub(target_path, &stub) {
                    eprintln!("nanorust stub write: {err}");
                    return 1;
                }
            } else {
                let stub = nanorust::thin_stub::PointerStub {
                    digest,
                    size_bytes,
                    is_executable: is_exec,
                    artifact_kind: kind_opt.unwrap_or_else(|| nanorust::thin_stub::ArtifactKind::from_path(target_path)),
                };
                if let Err(err) = store.write_pointer_stub(target_path, &stub) {
                    eprintln!("nanorust stub write: {err}");
                    return 1;
                }
            }
            println!("{{\"digest\":\"{}\",\"size_bytes\":{size_bytes}}}", digest.hex());
            0
        }
        _ => {
            eprintln!("usage: nanorust stub <write|inspect|symlink> [args]");
            2
        }
    }
}

fn run_delta(args: &[String]) -> i32 {
    match args.first().map(String::as_str) {
        Some("encode") => {
            let (Some(base), Some(target), Some(out)) = (args.get(1), args.get(2), args.get(3)) else {
                eprintln!("usage: nanorust delta encode <base> <target> <delta> [--stripe-bytes N] [--overlap-bytes N] [--threads N]");
                return 2;
            };
            let mut opts = nanorust::delta::DeltaEncodeOptions::default();
            let mut i = 4usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--stripe-bytes" => {
                        i += 1;
                        if let Some(v) = args.get(i).and_then(|s| s.parse::<u32>().ok()) {
                            opts.stripe_size = v;
                        }
                    }
                    "--overlap-bytes" => {
                        i += 1;
                        if let Some(v) = args.get(i).and_then(|s| s.parse::<u32>().ok()) {
                            opts.overlap_bytes = v;
                        }
                    }
                    "--threads" => {
                        i += 1;
                        if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                            opts.max_threads = v;
                        }
                    }
                    other => {
                        eprintln!("nanorust delta encode: unknown flag {other}");
                        return 2;
                    }
                }
                i += 1;
            }
            match nanorust::delta::encode_file(
                std::path::Path::new(base),
                std::path::Path::new(target),
                std::path::Path::new(out),
                opts,
            ) {
                Ok(stats) => {
                    println!(
                        "{{\"base_digest\":\"{}\",\"target_digest\":\"{}\",\"delta_digest\":\"{}\",\"base_size\":{},\"target_size\":{},\"delta_size\":{},\"stripe_count\":{},\"identical_stripes\":{},\"elapsed_ms\":{}}}",
                        stats.base_digest.hex(),
                        stats.target_digest.hex(),
                        stats.delta_digest.hex(),
                        stats.base_size,
                        stats.target_size,
                        stats.delta_size,
                        stats.stripe_count,
                        stats.identical_stripes,
                        stats.elapsed_ms
                    );
                    0
                }
                Err(err) => {
                    eprintln!("nanorust delta encode: {err}");
                    1
                }
            }
        }
        Some("decode") => {
            let (Some(base), Some(delta), Some(out)) = (args.get(1), args.get(2), args.get(3)) else {
                eprintln!("usage: nanorust delta decode <base> <delta> <output> [--threads N]");
                return 2;
            };
            let mut opts = nanorust::delta::DeltaDecodeOptions::default();
            let mut i = 4usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--threads" => {
                        i += 1;
                        if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                            opts.max_threads = v;
                        }
                    }
                    other => {
                        eprintln!("nanorust delta decode: unknown flag {other}");
                        return 2;
                    }
                }
                i += 1;
            }
            match nanorust::delta::decode_file(
                std::path::Path::new(base),
                std::path::Path::new(delta),
                std::path::Path::new(out),
                opts,
            ) {
                Ok(stats) => {
                    println!(
                        "{{\"base_digest\":\"{}\",\"target_digest\":\"{}\",\"delta_digest\":\"{}\",\"base_size\":{},\"target_size\":{},\"delta_size\":{},\"stripe_count\":{},\"identical_stripes\":{},\"elapsed_ms\":{}}}",
                        stats.base_digest.hex(),
                        stats.target_digest.hex(),
                        stats.delta_digest.hex(),
                        stats.base_size,
                        stats.target_size,
                        stats.delta_size,
                        stats.stripe_count,
                        stats.identical_stripes,
                        stats.elapsed_ms
                    );
                    0
                }
                Err(err) => {
                    eprintln!("nanorust delta decode: {err}");
                    1
                }
            }
        }
        _ => {
            eprintln!("usage: nanorust delta <encode|decode> ...");
            2
        }
    }
}

fn run_hash(args: &[String]) -> i32 {
    let Some(path) = args.first() else {
        eprintln!("usage: nanorust hash <path> [--threads N] [--striped [STRIPE_BYTES]]");
        return 2;
    };
    let mut threads = nanorust::delta::DEFAULT_MAX_THREADS;
    let mut striped: Option<u64> = None;
    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    threads = v.max(1);
                }
            }
            "--striped" => {
                let next_val = args.get(i + 1).and_then(|s| s.parse::<u64>().ok());
                if let Some(bytes) = next_val {
                    i += 1;
                    striped = Some(bytes);
                } else {
                    striped = Some(u64::from(nanorust::delta::DEFAULT_STRIPE_SIZE));
                }
            }
            other => {
                eprintln!("nanorust hash: unknown flag {other}");
                return 2;
            }
        }
        i += 1;
    }
    let p = std::path::Path::new(path);
    match striped {
        Some(stripe_bytes) => match store::hash_file_striped_parallel_pread(p, stripe_bytes, threads) {
            Ok((root, leaves, len)) => {
                println!(
                    "{{\"merkle_root\":\"{}\",\"stripes\":{},\"size_bytes\":{len}}}",
                    root.hex(),
                    leaves.len()
                );
                0
            }
            Err(err) => {
                eprintln!("nanorust hash: {err}");
                1
            }
        },
        None => match store::hash_file_parallel_pread(p, threads) {
            Ok((digest, len)) => {
                println!("{{\"digest\":\"{}\",\"size_bytes\":{len}}}", digest.hex());
                0
            }
            Err(err) => {
                eprintln!("nanorust hash: {err}");
                1
            }
        },
    }
}

fn run_wan(args: &[String]) -> i32 {
    let config = config::Config::from_env();
    let Some(mirror) = http::direct_from_env(&config.home) else {
        eprintln!("nanorust wan: NANORUST_REMOTE is not configured");
        return 1;
    };
    match args.first().map(String::as_str) {
        Some("prepare") => {
            let (Some(pre_hex), Some(json_body)) = (args.get(1), args.get(2)) else {
                eprintln!("usage: nanorust wan prepare <pre-key-hex> <json-req>");
                return 2;
            };
            let Some(pre_key) = nanorust::sha256::Digest::from_hex(pre_hex) else {
                eprintln!("nanorust wan prepare: invalid pre-key");
                return 2;
            };
            let req = match nanorust::batch::PrepareRequest::decode_json(json_body.as_bytes()) {
                Ok(req) => req,
                Err(err) => {
                    eprintln!("nanorust wan prepare: {err}");
                    return 2;
                }
            };
            match mirror.prepare_action(&pre_key, &req) {
                Ok(resp) => {
                    println!("{}", resp.encode_json());
                    0
                }
                Err(err) => {
                    eprintln!("nanorust wan prepare: {err}");
                    1
                }
            }
        }
        Some("verify-pin") => {
            let Some(json_body) = args.get(1) else {
                eprintln!("usage: nanorust wan verify-pin <json-req>");
                return 2;
            };
            let req = match nanorust::batch::VerifyAndPinRequest::decode_json(json_body.as_bytes()) {
                Ok(req) => req,
                Err(err) => {
                    eprintln!("nanorust wan verify-pin: {err}");
                    return 2;
                }
            };
            let route_key = nanorust::sha256::digest(req.session_id.as_bytes());
            match mirror.verify_and_pin(&route_key, &req) {
                Ok(resp) => {
                    println!("{}", resp.encode_json());
                    0
                }
                Err(err) => {
                    eprintln!("nanorust wan verify-pin: {err}");
                    1
                }
            }
        }
        Some("purge") => {
            let ns = args.get(1).map_or(nanorust::batch::DEFAULT_NAMESPACE, String::as_str);
            let route_key = nanorust::sha256::digest(ns.as_bytes());
            match mirror.purge_cache(&route_key, ns) {
                Ok(body) => {
                    print!("{body}");
                    0
                }
                Err(err) => {
                    eprintln!("nanorust wan purge: {err}");
                    1
                }
            }
        }
        _ => {
            eprintln!("usage: nanorust wan <prepare|verify-pin|purge> ...");
            2
        }
    }
}
