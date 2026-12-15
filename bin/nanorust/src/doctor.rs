use crate::config::{Config, installed_backend};
use crate::driver::{chosen_toolchain, locate_toolchain};
use crate::store::Store;
use std::fs;
use std::path::Path;
use std::process::Command;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    Pass,
    Warn,
    Fail,
}

struct Report {
    worst: Verdict,
}

impl Report {
    fn line(&mut self, verdict: Verdict, check: &str, detail: &str) {
        let word = match verdict {
            Verdict::Pass => "pass",
            Verdict::Warn => "warn",
            Verdict::Fail => "FAIL",
        };
        println!("{word:<4}  {check:<14} {detail}");
        self.worst = self.worst.max(verdict);
    }
}

const PROBE_PROGRAM: &str = "fn fib(n: u64) -> u64 { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }\nfn main() { let v: Vec<u64> = (0..20).map(fib).collect(); println!(\"{}\", v.iter().sum::<u64>()); }\n";
const PROBE_EXPECTED: &str = "10945";

fn probe_backend(rustc: &Path, backend: Option<&Path>, scratch: &Path) -> Result<String, String> {
    fs::create_dir_all(scratch).map_err(|error| error.to_string())?;
    let source = scratch.join("probe.rs");
    fs::write(&source, PROBE_PROGRAM).map_err(|error| error.to_string())?;
    let name = if backend.is_some() { "probe-nanorust" } else { "probe-llvm" };
    let mut command = Command::new(rustc);
    command.arg(&source).arg("-o").arg(scratch.join(name)).arg("--edition=2024");
    if let Some(backend) = backend {
        command.arg(format!("-Zcodegen-backend={}", backend.display()));
    }
    let output = command.output().map_err(|error| error.to_string())?;
    if !output.status.success() {
        let text = String::from_utf8_lossy(&output.stderr);
        return Err(text
            .lines()
            .find(|line| !line.trim().is_empty())
            .unwrap_or("compile failed")
            .to_string());
    }
    let run = Command::new(scratch.join(name)).output().map_err(|error| error.to_string())?;
    let stdout = String::from_utf8_lossy(&run.stdout).trim().to_string();
    if !run.status.success() || stdout != PROBE_EXPECTED {
        return Err(format!("probe printed {stdout:?} with {}, expected {PROBE_EXPECTED}", run.status));
    }
    Ok(stdout)
}

pub fn run(_args: &[String]) -> i32 {
    let mut report = Report { worst: Verdict::Pass };
    let config = Config::from_env();
    match nanorust::sha256::self_test() {
        Ok(()) => {
            let engine = nanorust::sha256::best_engine();
            report.line(Verdict::Pass, "sha256", &format!("known answers match ({engine:?} engine)"));
        }
        Err(error) => report.line(Verdict::Fail, "sha256", &error),
    }
    let toolchain = chosen_toolchain();
    let environment = match locate_toolchain(&toolchain) {
        Ok(environment) => {
            report.line(
                Verdict::Pass,
                "toolchain",
                &format!("{toolchain} at {}", environment.sysroot.display()),
            );
            Some(environment)
        }
        Err(error) => {
            report.line(
                Verdict::Fail,
                "toolchain",
                &format!("{error} (rustup toolchain install {toolchain} --component rustc-dev)"),
            );
            None
        }
    };
    if let Some(environment) = &environment {
        let host = nanorust::invocation::host_triple();
        let lib = environment.sysroot.join("lib").join("rustlib").join(host).join("lib");
        let has_dev = fs::read_dir(&lib).ok().is_some_and(|entries| {
            entries
                .filter_map(Result::ok)
                .any(|entry| entry.file_name().to_string_lossy().starts_with("librustc_middle-"))
        });
        if has_dev {
            report.line(Verdict::Pass, "rustc-dev", "installed (needed to build the backend)");
        } else {
            report.line(
                Verdict::Warn,
                "rustc-dev",
                &format!("missing: rustup component add rustc-dev --toolchain {toolchain}"),
            );
        }
        let cargo = environment.sysroot.join("bin").join("cargo");
        if cargo.is_file() {
            report.line(Verdict::Pass, "cargo", &cargo.display().to_string());
        } else {
            report.line(Verdict::Fail, "cargo", &format!("{} missing", cargo.display()));
        }
    }
    match crate::toolchain::resolve_program("cc") {
        Some(path) => report.line(Verdict::Pass, "linker", &format!("cc at {}", path.display())),
        None => report.line(Verdict::Fail, "linker", "cc not on PATH"),
    }
    let backend = config.backend.clone().filter(|path| path.is_file());
    match (&config.backend, &backend) {
        (Some(path), Some(_)) => report.line(Verdict::Pass, "backend", &path.display().to_string()),
        (Some(path), None) => report.line(Verdict::Fail, "backend", &format!("{} does not exist", path.display())),
        (None, _) => {
            let detail = if installed_backend(&config.home).is_none() {
                "not installed: every crate builds with LLVM (nanorust setup)"
            } else {
                ""
            };
            report.line(Verdict::Warn, "backend", detail);
        }
    }
    if let Some(environment) = &environment {
        let rustc = environment.sysroot.join("bin").join("rustc");
        let scratch = config.home.join("doctor");
        match probe_backend(&rustc, None, &scratch) {
            Ok(_) => report.line(Verdict::Pass, "llvm probe", "compiles and runs a probe program"),
            Err(error) => report.line(Verdict::Fail, "llvm probe", &error),
        }
        if let Some(backend) = &backend {
            match probe_backend(&rustc, Some(backend), &scratch) {
                Ok(_) => report.line(
                    Verdict::Pass,
                    "backend probe",
                    "the probe program compiled by nanorust prints what LLVM's does",
                ),
                Err(error) => report.line(Verdict::Warn, "backend probe", &format!("{error} (such crates fall back to LLVM)")),
            }
        }
        let _ = fs::remove_dir_all(&scratch);
    }
    match &config.store {
        None => report.line(Verdict::Warn, "store", "disabled by NANORUST_NO_STORE"),
        Some(root) => match Store::open(root) {
            Ok(store) => {
                let probe = store.layout.tmp().join(crate::store::temporary_name("doctor"));
                match fs::write(&probe, b"probe") {
                    Ok(()) => {
                        let _ = fs::remove_file(&probe);
                        report.line(Verdict::Pass, "store", &format!("{} is writable", root.display()));
                    }
                    Err(error) => report.line(Verdict::Fail, "store", &format!("{}: {error}", root.display())),
                }
            }
            Err(error) => report.line(Verdict::Fail, "store", &error.to_string()),
        },
    }
    if let Some(list) = crate::mirror::remote_url(&config.home) {
        let token = crate::config::TokenSource::from_env();
        let urls = nanorust::shard::parse_list(&list);
        if urls.is_empty() {
            report.line(Verdict::Fail, "remote", &format!("{list}: no server"));
        }
        for url in urls {
            match crate::http::Remote::parse(&url, token.clone()).map(|remote| remote.request("GET", nanorust::batch::STATS_PATH, &[])) {
                Err(error) => report.line(Verdict::Fail, "remote", &error),
                Ok(Err(error)) => report.line(
                    Verdict::Warn,
                    "remote",
                    &format!("{url}: {error} (builds skip it for 60 s after each failed connect)"),
                ),
                Ok(Ok(response)) if response.status == 401 => report.line(
                    Verdict::Warn,
                    "remote",
                    &format!("{url} wants a token: set NANORUST_REMOTE_TOKEN or NANORUST_REMOTE_TOKEN_FILE"),
                ),
                Ok(Ok(response)) if response.status == 200 => {
                    report.line(Verdict::Pass, "remote", &format!("{url} answers batch requests"))
                }
                Ok(Ok(response)) if response.status == 404 => report.line(
                    Verdict::Warn,
                    "remote",
                    &format!("{url} answers but is an older server: one request per object (upgrade it for batches)"),
                ),
                Ok(Ok(response)) => report.line(Verdict::Warn, "remote", &format!("{url} answered {}", response.status)),
            }
        }
    }
    match std::env::var("RUSTC_WRAPPER") {
        Ok(wrapper) if !wrapper.is_empty() => report.line(
            Verdict::Warn,
            "wrapper",
            &format!("RUSTC_WRAPPER={wrapper} is set; nanorust replaces it during its builds"),
        ),
        _ => report.line(Verdict::Pass, "wrapper", "no other RUSTC_WRAPPER"),
    }
    if report.worst == Verdict::Fail { 1 } else { 0 }
}
