use crate::config::Config;
use crate::doctor;
use nanorust::json::{self, Value};
use nanorust::trace::{analyze_trace_file, push_json_escaped};
use std::collections::BTreeMap;
use std::env;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const MCP_PROTOCOL_VERSION: &str = "2024-11-05";
pub const MCP_MAX_MESSAGE_BYTES: usize = 1024 * 1024;
pub const MCP_MAX_STREAM_BYTES: usize = 65_536;
pub const MCP_DEFAULT_TIMEOUT_SECS: u64 = 300;
pub const MCP_MAX_TIMEOUT_SECS: u64 = 1_800;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Framing {
    Ndjson,
    ContentLength,
}

enum NextMessage {
    Eof,
    Frame(Framing, Vec<u8>),
    Error(Framing, &'static str),
}

struct McpContext {
    default_cwd: PathBuf,
    default_timeout_secs: u64,
}

fn read_next_message<R: BufRead>(reader: &mut R) -> io::Result<NextMessage> {
    let mut line = String::new();
    loop {
        line.clear();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            return Ok(NextMessage::Eof);
        }
        if line.len() > MCP_MAX_MESSAGE_BYTES {
            return Ok(NextMessage::Error(Framing::Ndjson, "request line exceeds 1 MiB limit"));
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some((key, val)) = trimmed.split_once(':')
            && key.trim().eq_ignore_ascii_case("content-length")
        {
            let Ok(content_len) = val.trim().parse::<usize>() else {
                return Ok(NextMessage::Error(Framing::ContentLength, "invalid Content-Length header"));
            };
            loop {
                line.clear();
                let hn = reader.read_line(&mut line)?;
                if hn == 0 || line.trim().is_empty() {
                    break;
                }
            }
            if content_len > MCP_MAX_MESSAGE_BYTES {
                let mut discard = io::sink();
                let _ = io::copy(&mut reader.take(content_len as u64), &mut discard);
                return Ok(NextMessage::Error(Framing::ContentLength, "request body exceeds 1 MiB limit"));
            }
            let mut body = vec![0u8; content_len];
            reader.read_exact(&mut body)?;
            return Ok(NextMessage::Frame(Framing::ContentLength, body));
        }
        return Ok(NextMessage::Frame(Framing::Ndjson, trimmed.as_bytes().to_vec()));
    }
}

fn write_framed<W: Write>(writer: &mut W, framing: Framing, payload: &str) -> io::Result<()> {
    match framing {
        Framing::Ndjson => {
            writer.write_all(payload.as_bytes())?;
            writer.write_all(b"\n")?;
        }
        Framing::ContentLength => {
            let header = format!("Content-Length: {}\r\n\r\n", payload.len());
            writer.write_all(header.as_bytes())?;
            writer.write_all(payload.as_bytes())?;
        }
    }
    writer.flush()
}

fn serialize_json_value(val: &Value, out: &mut String) {
    match val {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => out.push_str(n),
        Value::Text(s) => {
            out.push('"');
            push_json_escaped(out, s);
            out.push('"');
        }
        Value::List(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                serialize_json_value(item, out);
            }
            out.push(']');
        }
        Value::Object(map) => {
            out.push('{');
            for (i, (k, v)) in map.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push('"');
                push_json_escaped(out, k);
                out.push_str("\":");
                serialize_json_value(v, out);
            }
            out.push('}');
        }
    }
}

fn jsonrpc_ok(id: &Value, result_raw_json: &str) -> String {
    let mut id_json = String::new();
    serialize_json_value(id, &mut id_json);
    format!("{{\"jsonrpc\":\"2.0\",\"id\":{id_json},\"result\":{result_raw_json}}}")
}

fn jsonrpc_err(id: &Value, code: i64, message: &str) -> String {
    let mut id_json = String::new();
    serialize_json_value(id, &mut id_json);
    let mut msg = String::new();
    push_json_escaped(&mut msg, message);
    format!("{{\"jsonrpc\":\"2.0\",\"id\":{id_json},\"error\":{{\"code\":{code},\"message\":\"{msg}\"}}}}")
}

fn wrap_tool_text(payload_text: &str, is_error: bool) -> String {
    let mut escaped = String::with_capacity(payload_text.len() + 16);
    push_json_escaped(&mut escaped, payload_text);
    format!(
        "{{\"content\":[{{\"type\":\"text\",\"text\":\"{escaped}\"}}],\"isError\":{}}}",
        if is_error { "true" } else { "false" }
    )
}

fn tools_list_json() -> String {
    concat!(
        r#"{"tools":["#,
        r#"{"name":"nanorust_build","description":"Compile and link a Rust crate or workspace natively via nanorust build with zero cargo and zero rustc.","inputSchema":{"type":"object","properties":{"cwd":{"type":"string"},"manifest_path":{"type":"string"},"target_dir":{"type":"string"},"package":{"type":"string"},"bin":{"type":"string"},"lib":{"type":"boolean"},"release":{"type":"boolean"},"standalone":{"type":"boolean"},"jobs":{"type":"integer","minimum":1},"trace_file":{"type":"string"},"args":{"type":"array","items":{"type":"string"}},"timeout_secs":{"type":"integer","minimum":1,"maximum":1800}},"additionalProperties":false}},"#,
        r#"{"name":"nanorust_check","description":"Type-check and compile a Rust crate or workspace natively via nanorust check without linking binaries.","inputSchema":{"type":"object","properties":{"cwd":{"type":"string"},"manifest_path":{"type":"string"},"target_dir":{"type":"string"},"package":{"type":"string"},"lib":{"type":"boolean"},"standalone":{"type":"boolean"},"jobs":{"type":"integer","minimum":1},"trace_file":{"type":"string"},"args":{"type":"array","items":{"type":"string"}},"timeout_secs":{"type":"integer","minimum":1,"maximum":1800}},"additionalProperties":false}},"#,
        r#"{"name":"nanorust_doctor","description":"Check nanorust sysroot, native tools, store size and health, build cache stats, and available CPU cores and memory.","inputSchema":{"type":"object","properties":{},"additionalProperties":false}},"#,
        r#"{"name":"nanorust_trace_analyze","description":"Analyze a NANORUST_TRACE_FILE JSONL trace and summarize critical path, top slowest crates, phase timings, and cache hit rate.","inputSchema":{"type":"object","properties":{"trace_file":{"type":"string"}},"required":["trace_file"],"additionalProperties":false}}"#,
        r#"]}"#
    )
    .to_string()
}

fn resolve_path(base: &Path, raw: &str) -> PathBuf {
    let p = Path::new(raw);
    if p.is_relative() { base.join(p) } else { p.to_path_buf() }
}

fn cap_bytes(bytes: &[u8]) -> (String, bool, u64) {
    let total = bytes.len() as u64;
    let truncated = bytes.len() > MCP_MAX_STREAM_BYTES;
    let slice = if truncated { &bytes[..MCP_MAX_STREAM_BYTES] } else { bytes };
    let text = String::from_utf8_lossy(slice).into_owned();
    (text, truncated, total)
}

fn arg_str<'a>(map: &'a BTreeMap<String, Value>, key: &str) -> Option<&'a str> {
    map.get(key).and_then(Value::text).filter(|s| !s.is_empty())
}

fn arg_bool(map: &BTreeMap<String, Value>, key: &str) -> bool {
    matches!(map.get(key), Some(Value::Bool(true)))
}

fn arg_u64(map: &BTreeMap<String, Value>, key: &str) -> Option<u64> {
    match map.get(key) {
        Some(Value::Number(s)) => s.parse::<u64>().ok(),
        _ => None,
    }
}

fn run_nanorust_subcommand(subcmd: &str, args_map: &BTreeMap<String, Value>, ctx: &McpContext) -> (String, bool) {
    let cwd = match arg_str(args_map, "cwd") {
        Some(p) => resolve_path(&ctx.default_cwd, p),
        None => ctx.default_cwd.clone(),
    };
    if !cwd.is_dir() {
        let mut msg = String::new();
        push_json_escaped(&mut msg, &format!("cwd does not exist: {}", cwd.display()));
        return (format!("{{\"ok\":false,\"error\":\"{msg}\"}}"), true);
    }
    let Ok(exe) = env::current_exe() else {
        return (
            "{\"ok\":false,\"error\":\"failed to locate nanorust executable\"}".to_string(),
            true,
        );
    };
    let mut cli_args: Vec<String> = vec![subcmd.to_string()];
    if let Some(mp) = arg_str(args_map, "manifest_path") {
        cli_args.push("--manifest-path".to_string());
        cli_args.push(resolve_path(&cwd, mp).display().to_string());
    }
    if let Some(td) = arg_str(args_map, "target_dir") {
        cli_args.push("--target-dir".to_string());
        cli_args.push(resolve_path(&cwd, td).display().to_string());
    }
    if let Some(pkg) = arg_str(args_map, "package") {
        cli_args.push("-p".to_string());
        cli_args.push(pkg.to_string());
    }
    if subcmd == "build"
        && let Some(bin) = arg_str(args_map, "bin")
    {
        cli_args.push("--bin".to_string());
        cli_args.push(bin.to_string());
    }
    if arg_bool(args_map, "lib") {
        cli_args.push("--lib".to_string());
    }
    if subcmd == "build" && arg_bool(args_map, "release") {
        cli_args.push("--release".to_string());
    }
    if arg_bool(args_map, "standalone") {
        cli_args.push("--standalone".to_string());
    }
    if let Some(jobs) = arg_u64(args_map, "jobs") {
        cli_args.push("-j".to_string());
        cli_args.push(jobs.max(1).to_string());
    }
    if let Some(Value::List(extra)) = args_map.get("args") {
        for item in extra {
            if let Some(s) = item.text() {
                cli_args.push(s.to_string());
            }
        }
    }

    let timeout_secs = arg_u64(args_map, "timeout_secs")
        .unwrap_or(ctx.default_timeout_secs)
        .clamp(1, MCP_MAX_TIMEOUT_SECS);
    let mut cmd = Command::new(&exe);
    cmd.args(&cli_args)
        .current_dir(&cwd)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(tf) = arg_str(args_map, "trace_file") {
        cmd.env("NANORUST_TRACE_FILE", resolve_path(&cwd, tf));
    }

    let started = Instant::now();
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            let mut msg = String::new();
            push_json_escaped(&mut msg, &format!("spawn failed: {e}"));
            return (format!("{{\"ok\":false,\"error\":\"{msg}\"}}"), true);
        }
    };

    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let out_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut p) = stdout_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });
    let err_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut p) = stderr_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });

    let deadline = Instant::now() + Duration::from_secs(timeout_secs);
    let mut timed_out = false;
    let exit_code = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status.code(),
            Ok(None) => {
                if Instant::now() >= deadline {
                    timed_out = true;
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(_) => break None,
        }
    };
    let stdout_raw = out_handle.join().unwrap_or_default();
    let stderr_raw = err_handle.join().unwrap_or_default();
    let (stdout, stdout_trunc, stdout_total) = cap_bytes(&stdout_raw);
    let (stderr, stderr_trunc, stderr_total) = cap_bytes(&stderr_raw);
    let duration_ms = started.elapsed().as_millis() as u64;
    let ok = !timed_out && exit_code == Some(0);

    let mut out = String::with_capacity(256 + stdout.len() + stderr.len());
    out.push_str("{\"ok\":");
    out.push_str(if ok { "true" } else { "false" });
    out.push_str(",\"timed_out\":");
    out.push_str(if timed_out { "true" } else { "false" });
    out.push_str(",\"exit_code\":");
    match exit_code {
        Some(c) => out.push_str(&c.to_string()),
        None => out.push_str("null"),
    }
    out.push_str(",\"duration_ms\":");
    out.push_str(&duration_ms.to_string());
    out.push_str(",\"cwd\":\"");
    push_json_escaped(&mut out, &cwd.display().to_string());
    out.push_str("\",\"stdout\":\"");
    push_json_escaped(&mut out, &stdout);
    out.push_str("\",\"stderr\":\"");
    push_json_escaped(&mut out, &stderr);
    out.push_str("\",\"stdout_truncated\":");
    out.push_str(if stdout_trunc { "true" } else { "false" });
    out.push_str(",\"stderr_truncated\":");
    out.push_str(if stderr_trunc { "true" } else { "false" });
    out.push_str(",\"stdout_total_bytes\":");
    out.push_str(&stdout_total.to_string());
    out.push_str(",\"stderr_total_bytes\":");
    out.push_str(&stderr_total.to_string());
    out.push('}');
    (out, !ok)
}

fn handle_tools_call(params: Option<&Value>, ctx: &McpContext) -> Result<String, (i64, String)> {
    let Some(Value::Object(map)) = params else {
        return Err((-32602, "params must be a JSON object".to_string()));
    };
    let Some(name) = map.get("name").and_then(Value::text) else {
        return Err((-32602, "missing tool name".to_string()));
    };
    let empty_args = BTreeMap::new();
    let args_map = match map.get("arguments") {
        None | Some(Value::Null) => &empty_args,
        Some(Value::Object(obj)) => obj,
        Some(_) => return Err((-32602, "arguments must be an object".to_string())),
    };

    match name {
        "nanorust_doctor" => {
            let config = Config::from_env();
            let report = doctor::collect_report(&config);
            let is_err = report.worst == doctor::Verdict::Fail;
            Ok(wrap_tool_text(&report.to_json(), is_err))
        }
        "nanorust_build" => {
            let (payload, is_err) = run_nanorust_subcommand("build", args_map, ctx);
            Ok(wrap_tool_text(&payload, is_err))
        }
        "nanorust_check" => {
            let (payload, is_err) = run_nanorust_subcommand("check", args_map, ctx);
            Ok(wrap_tool_text(&payload, is_err))
        }
        "nanorust_trace_analyze" => {
            let Some(tf) = arg_str(args_map, "trace_file") else {
                return Err((-32602, "missing required argument trace_file".to_string()));
            };
            let resolved = resolve_path(&ctx.default_cwd, tf);
            match analyze_trace_file(&resolved) {
                Ok(analysis) => Ok(wrap_tool_text(&analysis.to_json(), false)),
                Err(err) => {
                    let mut escaped = String::new();
                    push_json_escaped(&mut escaped, &err);
                    Ok(wrap_tool_text(&format!("{{\"error\":\"{escaped}\"}}"), true))
                }
            }
        }
        other => Err((-32602, format!("unknown tool: {other}"))),
    }
}

fn handle_request_bytes(body: &[u8], ctx: &McpContext) -> Option<String> {
    let Ok(text) = std::str::from_utf8(body) else {
        return Some(jsonrpc_err(&Value::Null, -32700, "Parse error"));
    };
    let val = match json::parse(text) {
        Ok(v) => v,
        Err(_) => return Some(jsonrpc_err(&Value::Null, -32700, "Parse error")),
    };
    let Value::Object(obj) = val else {
        return Some(jsonrpc_err(&Value::Null, -32600, "Invalid Request"));
    };
    let has_id = obj.contains_key("id");
    let id = obj.get("id").cloned().unwrap_or(Value::Null);
    let jsonrpc_ok_ver = obj.get("jsonrpc").and_then(Value::text) == Some("2.0");
    let Some(method) = obj.get("method").and_then(Value::text).filter(|_| jsonrpc_ok_ver) else {
        return Some(jsonrpc_err(&id, -32600, "Invalid Request"));
    };
    if !has_id {
        return None;
    }

    let result = match method {
        "initialize" => Ok(format!(
            "{{\"protocolVersion\":\"{MCP_PROTOCOL_VERSION}\",\"capabilities\":{{\"tools\":{{\"listChanged\":false}}}},\"serverInfo\":{{\"name\":\"nanorust\",\"version\":\"{}\"}}}}",
            env!("CARGO_PKG_VERSION")
        )),
        "ping" => Ok("{}".to_string()),
        "tools/list" => Ok(tools_list_json()),
        "tools/call" => handle_tools_call(obj.get("params"), ctx),
        _ => Err((-32601, format!("Method not found: {method}"))),
    };
    Some(match result {
        Ok(raw) => jsonrpc_ok(&id, &raw),
        Err((code, msg)) => jsonrpc_err(&id, code, &msg),
    })
}

pub fn run(args: &[String]) -> i32 {
    let mut default_cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut default_timeout_secs = MCP_DEFAULT_TIMEOUT_SECS;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--cwd" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("nanorust mcp: --cwd requires a value");
                    return 2;
                };
                default_cwd = PathBuf::from(val);
                i += 2;
            }
            "--timeout" => {
                let Some(val) = args.get(i + 1).and_then(|v| v.parse::<u64>().ok()) else {
                    eprintln!("nanorust mcp: --timeout requires integer seconds");
                    return 2;
                };
                default_timeout_secs = val.clamp(1, MCP_MAX_TIMEOUT_SECS);
                i += 2;
            }
            other => {
                eprintln!("nanorust mcp: unknown option '{other}'");
                return 2;
            }
        }
    }
    let ctx = McpContext {
        default_cwd,
        default_timeout_secs,
    };
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = stdout.lock();
    loop {
        match read_next_message(&mut reader) {
            Ok(NextMessage::Eof) => return 0,
            Ok(NextMessage::Error(framing, msg)) => {
                let resp = jsonrpc_err(&Value::Null, -32600, msg);
                if write_framed(&mut writer, framing, &resp).is_err() {
                    return 1;
                }
            }
            Ok(NextMessage::Frame(framing, body)) => {
                if let Some(resp) = handle_request_bytes(&body, &ctx)
                    && write_framed(&mut writer, framing, &resp).is_err()
                {
                    return 1;
                }
            }
            Err(_) => return 1,
        }
    }
}
