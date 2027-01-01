use crate::config::Config;
use crate::store::Store;
use nanorust::build_cache;
use nanorust::trace::push_json_escaped;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Verdict {
    Pass,
    Warn,
    Fail,
}

impl Verdict {
    fn word(self) -> &'static str {
        match self {
            Verdict::Pass => "pass",
            Verdict::Warn => "warn",
            Verdict::Fail => "FAIL",
        }
    }
}

pub struct CheckItem {
    pub verdict: Verdict,
    pub check: String,
    pub detail: String,
}

pub struct DoctorReport {
    pub worst: Verdict,
    pub checks: Vec<CheckItem>,
    pub cores: usize,
    pub mem_total_mib: u64,
    pub mem_avail_mib: u64,
    pub store_blobs: usize,
    pub store_bytes: u64,
    pub store_actions: usize,
    pub build_cache_bs_entries: usize,
    pub build_cache_cc_entries: usize,
    pub build_cache_bytes: u64,
    pub crate_times_entries: usize,
}

impl DoctorReport {
    fn push(&mut self, verdict: Verdict, check: &str, detail: String) {
        self.worst = self.worst.max(verdict);
        self.checks.push(CheckItem {
            verdict,
            check: check.to_string(),
            detail,
        });
    }

    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(1024);
        out.push_str("{\"ok\":");
        out.push_str(if self.worst == Verdict::Fail { "false" } else { "true" });
        out.push_str(",\"worst\":\"");
        out.push_str(self.worst.word());
        out.push_str("\",\"cores\":");
        out.push_str(&self.cores.to_string());
        out.push_str(",\"mem_total_mib\":");
        out.push_str(&self.mem_total_mib.to_string());
        out.push_str(",\"mem_avail_mib\":");
        out.push_str(&self.mem_avail_mib.to_string());
        out.push_str(",\"store_blobs\":");
        out.push_str(&self.store_blobs.to_string());
        out.push_str(",\"store_bytes\":");
        out.push_str(&self.store_bytes.to_string());
        out.push_str(",\"store_actions\":");
        out.push_str(&self.store_actions.to_string());
        out.push_str(",\"build_cache_bs_entries\":");
        out.push_str(&self.build_cache_bs_entries.to_string());
        out.push_str(",\"build_cache_cc_entries\":");
        out.push_str(&self.build_cache_cc_entries.to_string());
        out.push_str(",\"build_cache_bytes\":");
        out.push_str(&self.build_cache_bytes.to_string());
        out.push_str(",\"crate_times_entries\":");
        out.push_str(&self.crate_times_entries.to_string());
        out.push_str(",\"checks\":[");
        for (i, item) in self.checks.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"verdict\":\"");
            out.push_str(item.verdict.word());
            out.push_str("\",\"check\":\"");
            push_json_escaped(&mut out, &item.check);
            out.push_str("\",\"detail\":\"");
            push_json_escaped(&mut out, &item.detail);
            out.push_str("\"}");
        }
        out.push_str("]}");
        out
    }
}

fn sibling(name: &str) -> Option<PathBuf> {
    let exe = env::current_exe().ok()?;
    for base in [exe.parent(), fs::canonicalize(&exe).ok().as_deref().and_then(|p| p.parent())]
        .into_iter()
        .flatten()
    {
        let candidate = base.join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn find_in_path(names: &[&str]) -> Option<PathBuf> {
    let path_env = env::var_os("PATH")?;
    for dir in env::split_paths(&path_env) {
        for name in names {
            let p = dir.join(name);
            if p.is_file() {
                return Some(p);
            }
        }
    }
    None
}

fn discover_sysroot_detail(home: &Path) -> (Verdict, String) {
    for var in ["NANORUST_SYSROOT_NRX", "NANORUST_SYSROOT_EXPORT"] {
        if let Ok(explicit) = env::var(var)
            && !explicit.is_empty()
            && Path::new(&explicit).is_dir()
        {
            return (Verdict::Pass, format!("exported sysroot at {explicit}"));
        }
    }
    for sub in ["sysroot-export", "sysroot"] {
        let home_sys = home.join(sub);
        if home_sys.is_dir() {
            return (Verdict::Pass, format!("cached sysroot at {}", home_sys.display()));
        }
    }
    let rustup_base = env::var_os("RUSTUP_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| crate::config::home_dir().join(".rustup"));
    let rustup = rustup_base.join("toolchains");
    if let Ok(rd) = fs::read_dir(&rustup) {
        for entry in rd.flatten() {
            let lib = entry.path().join("lib").join("rustlib");
            if lib.is_dir() {
                return (Verdict::Pass, format!("rustlib discovered at {}", lib.display()));
            }
        }
    }
    (Verdict::Warn, "no exported sysroot found (standalone mode still ready)".to_string())
}

fn count_dir_files_and_bytes(root: &Path) -> (usize, u64) {
    let mut files = 0usize;
    let mut bytes = 0u64;
    let mut stack = vec![root.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(rd) = fs::read_dir(&cur) else {
            continue;
        };
        for entry in rd.flatten() {
            let Ok(meta) = entry.metadata() else {
                continue;
            };
            if meta.is_dir() {
                stack.push(entry.path());
            } else if meta.is_file() {
                files += 1;
                bytes = bytes.saturating_add(meta.len());
            }
        }
    }
    (files, bytes)
}

fn read_memory_mib() -> (u64, u64) {
    let Ok(text) = fs::read_to_string("/proc/meminfo") else {
        return (0, 0);
    };
    let mut total_kib = 0u64;
    let mut avail_kib = 0u64;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("MemTotal:") {
            total_kib = rest.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
        } else if let Some(rest) = line.strip_prefix("MemAvailable:") {
            avail_kib = rest.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
        }
    }
    (total_kib / 1024, avail_kib / 1024)
}

fn human_bytes(bytes: u64) -> String {
    const UNITS: [&str; 5] = ["B", "KiB", "MiB", "GiB", "TiB"];
    let mut value = bytes as f64;
    let mut idx = 0usize;
    while value >= 1024.0 && idx + 1 < UNITS.len() {
        value /= 1024.0;
        idx += 1;
    }
    if idx == 0 {
        format!("{bytes} B")
    } else {
        format!("{value:.1} {}", UNITS[idx])
    }
}

pub fn collect_report(config: &Config) -> DoctorReport {
    let cores = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
    let (mem_total_mib, mem_avail_mib) = read_memory_mib();
    let bc_stats = build_cache::collect_stats(&config.store, &config.home);
    let mut report = DoctorReport {
        worst: Verdict::Pass,
        checks: Vec::new(),
        cores,
        mem_total_mib,
        mem_avail_mib,
        store_blobs: 0,
        store_bytes: 0,
        store_actions: 0,
        build_cache_bs_entries: bc_stats.bs_entries,
        build_cache_cc_entries: bc_stats.cc_entries,
        build_cache_bytes: bc_stats.total_bytes,
        crate_times_entries: bc_stats.crate_times_entries,
    };

    report.push(Verdict::Pass, "mode", "pure-native (zero rustc, zero cargo)".to_string());
    let (sys_verdict, sys_detail) = discover_sysroot_detail(&config.home);
    report.push(sys_verdict, "sysroot", sys_detail);

    for tool in ["nanorust-ld", "nanorust-front", "nanorust-jit", "nanorust-ir", "nanorust-export"] {
        match sibling(tool) {
            Some(path) => report.push(Verdict::Pass, tool, path.display().to_string()),
            None => report.push(Verdict::Warn, tool, "not found beside nanorust binary".to_string()),
        }
    }
    match (find_in_path(&["cc", "gcc", "clang"]), find_in_path(&["ar", "llvm-ar"])) {
        (Some(cc), Some(ar)) => report.push(Verdict::Pass, "c-toolchain", format!("cc={} ar={}", cc.display(), ar.display())),
        (cc, ar) => report.push(
            Verdict::Warn,
            "c-toolchain",
            format!(
                "cc={} ar={}",
                cc.map_or_else(|| "missing".to_string(), |p| p.display().to_string()),
                ar.map_or_else(|| "missing".to_string(), |p| p.display().to_string())
            ),
        ),
    }

    match Store::open(&config.store) {
        Ok(store) => {
            let probe = store.layout.tmp().join(crate::store::temporary_name("doctor"));
            match fs::write(&probe, b"probe") {
                Ok(()) => {
                    let _ = fs::remove_file(&probe);
                    let (blobs, blob_bytes) = count_dir_files_and_bytes(&store.layout.blobs());
                    let (actions, _) = count_dir_files_and_bytes(&store.layout.actions());
                    report.store_blobs = blobs;
                    report.store_bytes = blob_bytes;
                    report.store_actions = actions;
                    report.push(
                        Verdict::Pass,
                        "store",
                        format!(
                            "{} writable ({blobs} blobs, {}, {actions} actions)",
                            config.store.display(),
                            human_bytes(blob_bytes)
                        ),
                    );
                }
                Err(error) => report.push(Verdict::Fail, "store", format!("{}: {error}", config.store.display())),
            }
        }
        Err(error) => report.push(Verdict::Fail, "store", error.to_string()),
    }

    report.push(
        Verdict::Pass,
        "build-cache",
        format!(
            "build.rs={} cc={} ({}) crate_times={}",
            bc_stats.bs_entries,
            bc_stats.cc_entries,
            human_bytes(bc_stats.total_bytes),
            bc_stats.crate_times_entries
        ),
    );

    let mem_text = if mem_total_mib > 0 {
        format!("{cores} cores, {mem_avail_mib} MiB available / {mem_total_mib} MiB total")
    } else {
        format!("{cores} cores")
    };
    report.push(Verdict::Pass, "system", mem_text);

    if let Some(list) = crate::http::remote_url(&config.home) {
        let token = crate::config::TokenSource::from_env();
        let urls = nanorust::shard::parse_list(&list);
        if urls.is_empty() {
            report.push(Verdict::Fail, "remote", format!("{list}: no server"));
        }
        for url in urls {
            match crate::http::Remote::parse(&url, token.clone()).map(|remote| remote.request("GET", nanorust::batch::STATS_PATH, &[])) {
                Err(error) => report.push(Verdict::Fail, "remote", error),
                Ok(Err(error)) => report.push(Verdict::Warn, "remote", format!("{url}: {error}")),
                Ok(Ok(response)) if response.status == 401 => {
                    report.push(Verdict::Warn, "remote", format!("{url} requires NANORUST_REMOTE_TOKEN"))
                }
                Ok(Ok(response)) if response.status == 200 => report.push(Verdict::Pass, "remote", format!("{url} ready")),
                Ok(Ok(response)) => report.push(Verdict::Warn, "remote", format!("{url} answered {}", response.status)),
            }
        }
    }

    report
}

pub fn run(args: &[String]) -> i32 {
    let mut json_mode = false;
    for arg in args {
        if arg == "--json" {
            json_mode = true;
        } else {
            eprintln!("nanorust doctor: unexpected argument '{arg}'");
            return 2;
        }
    }
    let config = Config::from_env();
    let report = collect_report(&config);
    if json_mode {
        println!("{}", report.to_json());
    } else {
        for item in &report.checks {
            println!("{:<4}  {:<14} {}", item.verdict.word(), item.check, item.detail);
        }
    }
    if report.worst == Verdict::Fail { 1 } else { 0 }
}
