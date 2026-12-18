use crate::config::Config;
use crate::store::Store;
use std::fs;
use std::path::PathBuf;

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

fn sibling(name: &str) -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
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

pub fn run(args: &[String]) -> i32 {
    if !args.is_empty() {
        eprintln!("nanorust doctor: takes no arguments");
        return 2;
    }
    let config = Config::from_env();
    let mut report = Report { worst: Verdict::Pass };
    report.line(Verdict::Pass, "mode", "pure-native (zero rustc, zero cargo)");
    for tool in ["nanorust-ld", "nanorust-front", "nanorust-jit", "nanorust-ir", "nanorust-export"] {
        match sibling(tool) {
            Some(path) => report.line(Verdict::Pass, tool, &path.display().to_string()),
            None => report.line(Verdict::Warn, tool, "not found beside nanorust binary"),
        }
    }
    match Store::open(&config.store) {
        Ok(store) => {
            let probe = store.layout.tmp().join(crate::store::temporary_name("doctor"));
            match fs::write(&probe, b"probe") {
                Ok(()) => {
                    let _ = fs::remove_file(&probe);
                    report.line(Verdict::Pass, "store", &format!("{} is writable", config.store.display()));
                }
                Err(error) => report.line(Verdict::Fail, "store", &format!("{}: {error}", config.store.display())),
            }
        }
        Err(error) => report.line(Verdict::Fail, "store", &error.to_string()),
    }
    if let Some(list) = crate::http::remote_url(&config.home) {
        let token = crate::config::TokenSource::from_env();
        let urls = nanorust::shard::parse_list(&list);
        if urls.is_empty() {
            report.line(Verdict::Fail, "remote", &format!("{list}: no server"));
        }
        for url in urls {
            match crate::http::Remote::parse(&url, token.clone()).map(|remote| remote.request("GET", nanorust::batch::STATS_PATH, &[])) {
                Err(error) => report.line(Verdict::Fail, "remote", &error),
                Ok(Err(error)) => report.line(Verdict::Warn, "remote", &format!("{url}: {error}")),
                Ok(Ok(response)) if response.status == 401 => {
                    report.line(Verdict::Warn, "remote", &format!("{url} requires NANORUST_REMOTE_TOKEN"))
                }
                Ok(Ok(response)) if response.status == 200 => report.line(Verdict::Pass, "remote", &format!("{url} ready")),
                Ok(Ok(response)) => report.line(Verdict::Warn, "remote", &format!("{url} answered {}", response.status)),
            }
        }
    }
    if report.worst == Verdict::Fail { 1 } else { 0 }
}
