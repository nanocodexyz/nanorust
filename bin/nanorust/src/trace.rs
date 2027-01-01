use crate::json::{self, Value};
use std::collections::BTreeMap;
use std::env;
use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

pub const CRATE_TIMES_VERSION: u64 = 2;
const EWMA_ALPHA: f64 = 0.35;
const UNIT_MS_MIN: f64 = 1.0;
const UNIT_MS_MAX: f64 = 3_600_000.0;
const COLD_ESTIMATE_MS_PER_KIB: u64 = 5;
const COLD_ESTIMATE_MIN_MS: u64 = 10;
const COLD_ESTIMATE_MAX_MS: u64 = 60_000;
const SOURCE_SCAN_FILES_MAX: usize = 256;

static TRACE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrateTimeEntry {
    pub ewma_ms: u64,
    pub samples: u64,
}

#[derive(Clone, Debug, Default)]
pub struct CrateTimeHistory {
    entries: BTreeMap<String, CrateTimeEntry>,
}

impl CrateTimeHistory {
    pub fn load(path: &Path) -> Self {
        let Ok(text) = fs::read_to_string(path) else {
            return Self::default();
        };
        let Ok(val) = json::parse(&text) else {
            return Self::default();
        };
        let version = val.get("version").and_then(json_u64).unwrap_or(0);
        if version != CRATE_TIMES_VERSION {
            return Self::default();
        }
        let mut entries = BTreeMap::new();
        if let Some(Value::Object(crates)) = val.get("crates") {
            for (name, item) in crates {
                let Some(ewma_ms) = item.get("ewma_ms").and_then(json_u64) else {
                    continue;
                };
                let samples = item.get("samples").and_then(json_u64).unwrap_or(1);
                entries.insert(
                    name.clone(),
                    CrateTimeEntry {
                        ewma_ms: ewma_ms.max(1),
                        samples,
                    },
                );
            }
        }
        Self { entries }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn record(&mut self, crate_name: &str, wall_ms: u64, speed_score: f64) {
        let factor = if speed_score.is_finite() && speed_score > 0.0 {
            speed_score
        } else {
            1.0
        };
        let sample = ((wall_ms.max(1) as f64) * factor).clamp(UNIT_MS_MIN, UNIT_MS_MAX);
        match self.entries.get_mut(crate_name) {
            Some(entry) => {
                let prev = entry.ewma_ms as f64;
                let next = (EWMA_ALPHA * sample + (1.0 - EWMA_ALPHA) * prev).clamp(UNIT_MS_MIN, UNIT_MS_MAX);
                entry.ewma_ms = next.round().max(1.0) as u64;
                entry.samples = entry.samples.saturating_add(1);
            }
            None => {
                self.entries.insert(
                    crate_name.to_string(),
                    CrateTimeEntry {
                        ewma_ms: sample.round().max(1.0) as u64,
                        samples: 1,
                    },
                );
            }
        }
    }

    pub fn estimate_ms(&self, crate_name: &str, source_bytes: u64) -> u64 {
        if let Some(entry) = self.entries.get(crate_name) {
            return entry.ewma_ms.max(1);
        }
        let kib = (source_bytes / 1024).max(1);
        kib.saturating_mul(COLD_ESTIMATE_MS_PER_KIB)
            .clamp(COLD_ESTIMATE_MIN_MS, COLD_ESTIMATE_MAX_MS)
    }

    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(64 + self.entries.len() * 48);
        out.push_str("{\"version\":");
        out.push_str(&CRATE_TIMES_VERSION.to_string());
        out.push_str(",\"crates\":{");
        for (idx, (name, entry)) in self.entries.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            out.push('"');
            push_json_escaped(&mut out, name);
            out.push_str("\":{\"ewma_ms\":");
            out.push_str(&entry.ewma_ms.to_string());
            out.push_str(",\"samples\":");
            out.push_str(&entry.samples.to_string());
            out.push('}');
        }
        out.push_str("}}\n");
        out
    }

    pub fn save_atomic(&self, path: &Path) {
        let Some(parent) = path.parent() else {
            return;
        };
        if fs::create_dir_all(parent).is_err() {
            return;
        }
        let seq = TRACE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = parent.join(format!(".crate_times.{}.{seq}.tmp", std::process::id()));
        let body = self.to_json();
        if fs::write(&tmp, body.as_bytes()).is_ok() {
            if fs::rename(&tmp, path).is_err() {
                let _ = fs::remove_file(&tmp);
            }
        } else {
            let _ = fs::remove_file(&tmp);
        }
    }
}

pub fn estimate_crate_source_bytes(root_file: &Path) -> u64 {
    let mut total = fs::metadata(root_file).map_or(0u64, |m| m.len());
    let Some(dir) = root_file.parent() else {
        return total;
    };
    let mut stack = vec![dir.to_path_buf()];
    let mut seen = 0usize;
    while let Some(cur) = stack.pop() {
        let Ok(rd) = fs::read_dir(&cur) else {
            continue;
        };
        let mut children: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        children.sort();
        for path in children {
            if seen >= SOURCE_SCAN_FILES_MAX {
                return total;
            }
            if path == root_file {
                continue;
            }
            let Ok(meta) = fs::metadata(&path) else {
                continue;
            };
            if meta.is_dir() {
                if !path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| matches!(n, "target" | ".git"))
                {
                    stack.push(path);
                }
            } else if meta.is_file() && path.extension().and_then(|e| e.to_str()) == Some("rs") {
                seen += 1;
                total = total.saturating_add(meta.len());
            }
        }
    }
    total
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LptPriority {
    pub critical_path_ms: u64,
    pub self_ms: u64,
    pub descendant_weight_ms: u64,
    pub height: usize,
}

pub fn compute_lpt_priorities(deps: &[Vec<usize>], self_est_ms: &[u64]) -> Vec<LptPriority> {
    let n = deps.len();
    assert_eq!(n, self_est_ms.len());
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut out_deg: Vec<usize> = vec![0; n];
    for (nid, node_deps) in deps.iter().enumerate() {
        for &dep in node_deps {
            if dep < n {
                dependents[dep].push(nid);
                out_deg[dep] += 1;
            }
        }
    }
    let mut critical = vec![0u64; n];
    let mut desc_weight = vec![0u64; n];
    let mut height = vec![0usize; n];
    let mut queue: Vec<usize> = (0..n).filter(|&i| out_deg[i] == 0).collect();
    while let Some(u) = queue.pop() {
        let u_self = self_est_ms[u].max(1);
        let u_cp = critical[u].max(u_self);
        critical[u] = u_cp;
        let u_desc = desc_weight[u];
        let u_h = height[u];
        for &dep in &deps[u] {
            if dep >= n {
                continue;
            }
            let cand_cp = self_est_ms[dep].max(1).saturating_add(u_cp);
            if cand_cp > critical[dep] {
                critical[dep] = cand_cp;
            }
            desc_weight[dep] = desc_weight[dep].saturating_add(u_self).saturating_add(u_desc);
            if u_h + 1 > height[dep] {
                height[dep] = u_h + 1;
            }
            if out_deg[dep] > 0 {
                out_deg[dep] -= 1;
                if out_deg[dep] == 0 {
                    queue.push(dep);
                }
            }
        }
    }
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let self_ms = self_est_ms[i].max(1);
        out.push(LptPriority {
            critical_path_ms: critical[i].max(self_ms),
            self_ms,
            descendant_weight_ms: desc_weight[i],
            height: height[i],
        });
    }
    out
}

pub fn sort_ready_queue_lpt(ready: &mut [usize], priorities: &[LptPriority]) {
    ready.sort_unstable_by(|&a, &b| {
        let pa = priorities[a];
        let pb = priorities[b];
        pa.critical_path_ms
            .cmp(&pb.critical_path_ms)
            .then_with(|| pa.self_ms.cmp(&pb.self_ms))
            .then_with(|| pa.descendant_weight_ms.cmp(&pb.descendant_weight_ms))
            .then_with(|| pa.height.cmp(&pb.height))
            .then_with(|| b.cmp(&a))
    });
}

pub fn trace_file_from_env() -> Option<PathBuf> {
    env::var_os("NANORUST_TRACE_FILE").filter(|v| !v.is_empty()).map(PathBuf::from)
}

pub fn unix_now_ms() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_millis() as u64)
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TraceEvent {
    pub crate_name: String,
    pub kind: String,
    pub start_ms: u64,
    pub wall_ms: u64,
    pub cache_hit: bool,
    pub build_script_ms: u64,
    pub parse_ms: u64,
    pub front_ms: u64,
    pub codegen_ms: u64,
    pub link_ms: u64,
    pub bytes_out: u64,
    pub priority_ms: u64,
    pub pid: u32,
}

impl TraceEvent {
    pub fn to_json_line(&self) -> String {
        let mut out = String::with_capacity(256);
        out.push_str("{\"crate_name\":\"");
        push_json_escaped(&mut out, &self.crate_name);
        out.push_str("\",\"kind\":\"");
        push_json_escaped(&mut out, &self.kind);
        out.push_str("\",\"start_ms\":");
        out.push_str(&self.start_ms.to_string());
        out.push_str(",\"wall_ms\":");
        out.push_str(&self.wall_ms.to_string());
        out.push_str(",\"cache_hit\":");
        out.push_str(if self.cache_hit { "true" } else { "false" });
        out.push_str(",\"build_script_ms\":");
        out.push_str(&self.build_script_ms.to_string());
        out.push_str(",\"parse_ms\":");
        out.push_str(&self.parse_ms.to_string());
        out.push_str(",\"front_ms\":");
        out.push_str(&self.front_ms.to_string());
        out.push_str(",\"codegen_ms\":");
        out.push_str(&self.codegen_ms.to_string());
        out.push_str(",\"link_ms\":");
        out.push_str(&self.link_ms.to_string());
        out.push_str(",\"bytes_out\":");
        out.push_str(&self.bytes_out.to_string());
        out.push_str(",\"priority_ms\":");
        out.push_str(&self.priority_ms.to_string());
        out.push_str(",\"pid\":");
        out.push_str(&self.pid.to_string());
        out.push_str("}\n");
        out
    }
}

pub fn append_trace_event(path: &Path, event: &TraceEvent) -> io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let line = event.to_json_line();
    let mut file = OpenOptions::new().create(true).append(true).open(path)?;
    file.write_all(line.as_bytes())
}

#[derive(Clone, Debug, Default)]
pub struct TraceAnalysis {
    pub trace_file: String,
    pub total_events: usize,
    pub cache_hits: usize,
    pub cache_misses: usize,
    pub cache_hit_rate_pct: f64,
    pub total_wall_span_ms: u64,
    pub sum_wall_ms: u64,
    pub parallelism: f64,
    pub critical_path_ms: u64,
    pub critical_path_crates: Vec<String>,
    pub sum_build_script_ms: u64,
    pub sum_parse_ms: u64,
    pub sum_front_ms: u64,
    pub sum_codegen_ms: u64,
    pub sum_link_ms: u64,
    pub total_bytes_out: u64,
    pub top_slowest: Vec<TraceEvent>,
}

impl TraceAnalysis {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512 + self.top_slowest.len() * 160);
        out.push_str("{\"trace_file\":\"");
        push_json_escaped(&mut out, &self.trace_file);
        out.push_str("\",\"total_events\":");
        out.push_str(&self.total_events.to_string());
        out.push_str(",\"cache_hits\":");
        out.push_str(&self.cache_hits.to_string());
        out.push_str(",\"cache_misses\":");
        out.push_str(&self.cache_misses.to_string());
        out.push_str(",\"cache_hit_rate_pct\":");
        out.push_str(&format!("{:.2}", self.cache_hit_rate_pct));
        out.push_str(",\"total_wall_span_ms\":");
        out.push_str(&self.total_wall_span_ms.to_string());
        out.push_str(",\"sum_wall_ms\":");
        out.push_str(&self.sum_wall_ms.to_string());
        out.push_str(",\"parallelism\":");
        out.push_str(&format!("{:.2}", self.parallelism));
        out.push_str(",\"critical_path_ms\":");
        out.push_str(&self.critical_path_ms.to_string());
        out.push_str(",\"critical_path_crates\":[");
        for (i, c) in self.critical_path_crates.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push('"');
            push_json_escaped(&mut out, c);
            out.push('"');
        }
        out.push_str("],\"sum_build_script_ms\":");
        out.push_str(&self.sum_build_script_ms.to_string());
        out.push_str(",\"sum_parse_ms\":");
        out.push_str(&self.sum_parse_ms.to_string());
        out.push_str(",\"sum_front_ms\":");
        out.push_str(&self.sum_front_ms.to_string());
        out.push_str(",\"sum_codegen_ms\":");
        out.push_str(&self.sum_codegen_ms.to_string());
        out.push_str(",\"sum_link_ms\":");
        out.push_str(&self.sum_link_ms.to_string());
        out.push_str(",\"total_bytes_out\":");
        out.push_str(&self.total_bytes_out.to_string());
        out.push_str(",\"top_slowest\":[");
        for (i, ev) in self.top_slowest.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let line = ev.to_json_line();
            out.push_str(line.trim_end());
        }
        out.push_str("]}");
        out
    }
}

fn json_u64(val: &Value) -> Option<u64> {
    match val {
        Value::Number(s) => s.parse::<u64>().ok(),
        _ => None,
    }
}

fn json_bool(val: &Value) -> Option<bool> {
    match val {
        Value::Bool(b) => Some(*b),
        _ => None,
    }
}

pub fn parse_trace_line(line: &str) -> Result<TraceEvent, String> {
    let val = json::parse(line)?;
    Ok(TraceEvent {
        crate_name: val.get("crate_name").and_then(Value::text).unwrap_or("").to_string(),
        kind: val.get("kind").and_then(Value::text).unwrap_or("").to_string(),
        start_ms: val.get("start_ms").and_then(json_u64).unwrap_or(0),
        wall_ms: val.get("wall_ms").and_then(json_u64).unwrap_or(0),
        cache_hit: val.get("cache_hit").and_then(json_bool).unwrap_or(false),
        build_script_ms: val.get("build_script_ms").and_then(json_u64).unwrap_or(0),
        parse_ms: val.get("parse_ms").and_then(json_u64).unwrap_or(0),
        front_ms: val.get("front_ms").and_then(json_u64).unwrap_or(0),
        codegen_ms: val.get("codegen_ms").and_then(json_u64).unwrap_or(0),
        link_ms: val.get("link_ms").and_then(json_u64).unwrap_or(0),
        bytes_out: val.get("bytes_out").and_then(json_u64).unwrap_or(0),
        priority_ms: val.get("priority_ms").and_then(json_u64).unwrap_or(0),
        pid: val.get("pid").and_then(json_u64).unwrap_or(0) as u32,
    })
}

pub fn analyze_trace_file(path: &Path) -> Result<TraceAnalysis, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let mut events = Vec::new();
    for (idx, raw_line) in text.lines().enumerate() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let ev = parse_trace_line(trimmed).map_err(|e| format!("line {}: {e}", idx + 1))?;
        events.push(ev);
    }
    let mut analysis = TraceAnalysis {
        trace_file: path.display().to_string(),
        total_events: events.len(),
        ..TraceAnalysis::default()
    };
    if events.is_empty() {
        return Ok(analysis);
    }
    let mut min_start = u64::MAX;
    let mut max_end = 0u64;
    for ev in &events {
        if ev.cache_hit {
            analysis.cache_hits += 1;
        } else {
            analysis.cache_misses += 1;
        }
        if ev.start_ms < min_start {
            min_start = ev.start_ms;
        }
        let end = ev.start_ms.saturating_add(ev.wall_ms);
        if end > max_end {
            max_end = end;
        }
        analysis.sum_wall_ms = analysis.sum_wall_ms.saturating_add(ev.wall_ms);
        analysis.sum_build_script_ms = analysis.sum_build_script_ms.saturating_add(ev.build_script_ms);
        analysis.sum_parse_ms = analysis.sum_parse_ms.saturating_add(ev.parse_ms);
        analysis.sum_front_ms = analysis.sum_front_ms.saturating_add(ev.front_ms);
        analysis.sum_codegen_ms = analysis.sum_codegen_ms.saturating_add(ev.codegen_ms);
        analysis.sum_link_ms = analysis.sum_link_ms.saturating_add(ev.link_ms);
        analysis.total_bytes_out = analysis.total_bytes_out.saturating_add(ev.bytes_out);
    }
    analysis.total_wall_span_ms = max_end.saturating_sub(min_start);
    analysis.cache_hit_rate_pct = (analysis.cache_hits as f64) * 100.0 / (analysis.total_events as f64);
    analysis.parallelism = if analysis.total_wall_span_ms > 0 {
        (analysis.sum_wall_ms as f64) / (analysis.total_wall_span_ms as f64)
    } else {
        1.0
    };

    let mut ordered = events.clone();
    ordered.sort_by(|a, b| a.start_ms.cmp(&b.start_ms).then_with(|| a.crate_name.cmp(&b.crate_name)));
    let n = ordered.len();
    let mut dp = vec![0u64; n];
    let mut prev: Vec<Option<usize>> = vec![None; n];
    let mut best_idx = 0usize;
    for i in 0..n {
        let w = ordered[i].wall_ms;
        dp[i] = w;
        for j in 0..i {
            let j_end = ordered[j].start_ms.saturating_add(ordered[j].wall_ms);
            if j_end <= ordered[i].start_ms {
                let cand = dp[j].saturating_add(w);
                if cand > dp[i] {
                    dp[i] = cand;
                    prev[i] = Some(j);
                }
            }
        }
        if dp[i] > dp[best_idx] {
            best_idx = i;
        }
    }
    analysis.critical_path_ms = dp[best_idx];
    let mut chain = Vec::new();
    let mut cur = Some(best_idx);
    while let Some(idx) = cur {
        chain.push(format!(
            "{}:{}({}ms)",
            ordered[idx].crate_name, ordered[idx].kind, ordered[idx].wall_ms
        ));
        cur = prev[idx];
    }
    chain.reverse();
    analysis.critical_path_crates = chain;

    let mut slowest = events;
    slowest.sort_by(|a, b| b.wall_ms.cmp(&a.wall_ms).then_with(|| a.crate_name.cmp(&b.crate_name)));
    slowest.truncate(10);
    analysis.top_slowest = slowest;
    Ok(analysis)
}

pub fn push_json_escaped(out: &mut String, text: &str) {
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
}
