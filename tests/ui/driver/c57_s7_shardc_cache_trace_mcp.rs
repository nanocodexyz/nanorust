// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: BUILD_RS_CACHE_OK
// CHECK: CC_WRAP_CACHE_OK
// CHECK: TRACE_AND_LPT_OK
// CHECK: MCP_AND_DOCTOR_OK

#if 0
# PY_START
import json
import os
import pathlib
import shutil
import subprocess
import sys

nanorust = pathlib.Path(sys.argv[2]).resolve()
root = pathlib.Path(sys.argv[3]).resolve()
home = os.environ.get("HOME", "")
nr_home = root / "nr_home"
nr_store = root / "nr_store"
nr_home.mkdir(parents=True, exist_ok=True)
nr_store.mkdir(parents=True, exist_ok=True)

base_env = {
    "HOME": home,
    "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
    "NANORUST_HOME": str(nr_home),
    "NANORUST_STORE": str(nr_store),
    "NANORUST_REMOTE": "off",
}
for k in ("NANORUST_SYSROOT_EXPORT", "NANORUST_SYSROOT_NRX", "RUSTUP_HOME", "RUSTUP_TOOLCHAIN", "CARGO_HOME"):
    if k in os.environ:
        base_env[k] = os.environ[k]

def run(cmd, cwd, env):
    r = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}")
    return r

# 1. Content-addressed build.rs cache: miss -> hit across clean target dirs,
#    OUT_DIR hygiene, relocatable path rewriting, ZERO_AR_DATE=1, and invalidation
ws_bs = root / "ws_bs"
(ws_bs / "src").mkdir(parents=True)
(ws_bs / "Cargo.toml").write_text('[package]\nname = "bs_cache_probe"\nversion = "0.1.0"\nedition = "2024"\n')
(ws_bs / "input.txt").write_text("alpha")
counter_file = root / "bs_counter.txt"
(ws_bs / "build.rs").write_text(
    "use std::env;\n"
    "use std::fs;\n"
    "fn main() {\n"
    "    let zad = env::var(\"ZERO_AR_DATE\").unwrap();\n"
    "    assert!(zad == \"1\");\n"
    "    println!(\"cargo:rerun-if-changed=input.txt\");\n"
    "    println!(\"cargo:rerun-if-env-changed=TEST_BS_MODE\");\n"
    "    let counter = env::var(\"BS_COUNTER_PATH\").unwrap();\n"
    "    let prev = match fs::read_to_string(&counter) { Ok(s) => s, Err(_) => String::new() };\n"
    "    fs::write(&counter, format!(\"{prev}ran\\n\")).unwrap();\n"
    "    let val = fs::read_to_string(\"input.txt\").unwrap();\n"
    "    let mode = match env::var(\"TEST_BS_MODE\") { Ok(s) => s, Err(_) => String::from(\"default\") };\n"
    "    let out_dir = env::var(\"OUT_DIR\").unwrap();\n"
    "    let data_file = format!(\"{out_dir}/data.txt\");\n"
    "    fs::write(&data_file, \"PAYLOAD_OK\").unwrap();\n"
    "    fs::write(format!(\"{out_dir}/junk.o\"), \"OBJ_INTERMEDIATE\").unwrap();\n"
    "    fs::write(format!(\"{out_dir}/junk.d\"), \"DEP_INTERMEDIATE\").unwrap();\n"
    "    let code = format!(\n"
    "        \"pub const VAL: &str = \\\"{val}|{mode}\\\";\\npub const OUT_DATA: &str = \\\"{data_file}\\\";\\n\"\n"
    "    );\n"
    "    fs::write(format!(\"{out_dir}/gen.rs\"), code).unwrap();\n"
    "    println!(\"cargo:rustc-env=MY_OUT_FILE={data_file}\");\n"
    "}\n"
)
(ws_bs / "src" / "main.rs").write_text(
    "include!(concat!(env!(\"OUT_DIR\"), \"/gen.rs\"));\n"
    "fn main() {\n"
    "    let body = std::fs::read_to_string(OUT_DATA).unwrap();\n"
    "    let env_body = std::fs::read_to_string(env!(\"MY_OUT_FILE\")).unwrap();\n"
    "    assert!(body == \"PAYLOAD_OK\");\n"
    "    assert!(env_body == \"PAYLOAD_OK\");\n"
    "    println!(\"VAL={VAL}|PATH={OUT_DATA}|ENV={}\", env!(\"MY_OUT_FILE\"));\n"
    "}\n"
)

bs_env = {**base_env, "BS_COUNTER_PATH": str(counter_file), "TEST_BS_MODE": "v1"}
t1 = root / "bs_t1"
r1 = run([str(nanorust), "build", "--target-dir", str(t1)], ws_bs, bs_env)
assert "1 build-scripts" in r1.stderr, r1.stderr
assert len(counter_file.read_text().splitlines()) == 1
out1 = run([str(t1 / "debug" / "bs_cache_probe")], ws_bs, bs_env).stdout.strip()
assert "VAL=alpha|v1|" in out1 and "bs_t1" in out1, out1

# Delete t1 completely so t2 cannot accidentally reference t1's OUT_DIR
shutil.rmtree(t1)

t2 = root / "bs_t2"
r2 = run([str(nanorust), "build", "--target-dir", str(t2)], ws_bs, bs_env)
assert "0 build-scripts" in r2.stderr, r2.stderr
assert len(counter_file.read_text().splitlines()) == 1, "build.rs should NOT re-run on cache hit"
out2 = run([str(t2 / "debug" / "bs_cache_probe")], ws_bs, bs_env).stdout.strip()
assert "VAL=alpha|v1|" in out2 and "bs_t2" in out2 and "bs_t1" not in out2, out2
# Verify OUT_DIR hygiene excluded junk.o and CMakeFiles/
out_dirs = list((t2 / "native" / "debug" / "build").glob("bs_cache_probe-*/out"))
assert len(out_dirs) == 1, out_dirs
assert not (out_dirs[0] / "junk.o").exists(), "junk.o should be excluded by OUT_DIR hygiene"
assert not (out_dirs[0] / "junk.d").exists(), "junk.d should be excluded by OUT_DIR hygiene"

# Invalidate via rerun-if-changed file edit
(ws_bs / "input.txt").write_text("beta")
t3 = root / "bs_t3"
r3 = run([str(nanorust), "build", "--target-dir", str(t3)], ws_bs, bs_env)
assert "1 build-scripts" in r3.stderr, r3.stderr
assert len(counter_file.read_text().splitlines()) == 2
out3 = run([str(t3 / "debug" / "bs_cache_probe")], ws_bs, bs_env).stdout.strip()
assert "VAL=beta|v1|" in out3 and "bs_t3" in out3, out3

# Invalidate via rerun-if-env-changed
t4 = root / "bs_t4"
r4 = run([str(nanorust), "build", "--target-dir", str(t4)], ws_bs, {**bs_env, "TEST_BS_MODE": "v2"})
assert "1 build-scripts" in r4.stderr, r4.stderr
assert len(counter_file.read_text().splitlines()) == 3
out4 = run([str(t4 / "debug" / "bs_cache_probe")], ws_bs, bs_env).stdout.strip()
assert "VAL=beta|v2|" in out4, out4
print("BUILD_RS_CACHE_OK")

# 2. nanorust cc-wrap C compilation cache miss -> hit + identical .o bytes + invalidation
cc_dir = root / "cc_test"
cc_dir.mkdir(parents=True)
(cc_dir / "vals.h").write_text("#define ADD_OFFSET 7\n")
(cc_dir / "unit.c").write_text('#include "vals.h"\nint add_off(int x) { return x + ADD_OFFSET; }\n')
cc_env = {**base_env, "NANORUST_DEBUG": "1"}

obj1 = cc_dir / "u1.o"
c1 = run([str(nanorust), "cc-wrap", "cc", "-c", "-O2", "-fPIC", "unit.c", "-o", str(obj1)], cc_dir, cc_env)
assert "cc-wrap: miss" in c1.stderr, c1.stderr
assert obj1.is_file() and obj1.stat().st_size > 0

obj2 = cc_dir / "u2.o"
c2 = run([str(nanorust), "cc-wrap", "cc", "-c", "-O2", "-fPIC", "unit.c", "-o", str(obj2)], cc_dir, cc_env)
assert "cc-wrap: hit" in c2.stderr, c2.stderr
assert obj1.read_bytes() == obj2.read_bytes(), "cached .o bytes must be identical"

# Changing header must miss and produce updated object
(cc_dir / "vals.h").write_text("#define ADD_OFFSET 99\n")
obj3 = cc_dir / "u3.o"
c3 = run([str(nanorust), "cc-wrap", "cc", "-c", "-O2", "-fPIC", "unit.c", "-o", str(obj3)], cc_dir, cc_env)
assert "cc-wrap: miss" in c3.stderr, c3.stderr
assert obj3.read_bytes() != obj1.read_bytes()

# Pass-through on --version
cv = run([str(nanorust), "cc-wrap", "cc", "--version"], cc_dir, base_env)
assert cv.returncode == 0
print("CC_WRAP_CACHE_OK")

# 3. NANORUST_TRACE_FILE JSONL profiler + LPT critical-path ordering + crate_times.json
ws_lpt = root / "ws_lpt"
for sub in ["a_tiny/src", "z_heavy/src", "app/src"]:
    (ws_lpt / sub).mkdir(parents=True)
(ws_lpt / "Cargo.toml").write_text('[workspace]\nmembers = ["a_tiny", "z_heavy", "app"]\nresolver = "2"\n')
(ws_lpt / "a_tiny" / "Cargo.toml").write_text('[package]\nname = "a_tiny"\nversion = "0.1.0"\nedition = "2024"\n')
(ws_lpt / "a_tiny" / "src" / "lib.rs").write_text("pub fn tiny() -> u64 { 1 }\n")
(ws_lpt / "z_heavy" / "Cargo.toml").write_text('[package]\nname = "z_heavy"\nversion = "0.1.0"\nedition = "2024"\n')
heavy_fns = "\n".join(f"pub fn h_{i}(x: u64) -> u64 {{ x.wrapping_add({i}) }}" for i in range(400))
(ws_lpt / "z_heavy" / "src" / "lib.rs").write_text(heavy_fns + "\n")
(ws_lpt / "app" / "Cargo.toml").write_text(
    '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n'
    '[dependencies]\na_tiny = { path = "../a_tiny" }\nz_heavy = { path = "../z_heavy" }\n'
)
(ws_lpt / "app" / "src" / "main.rs").write_text(
    "fn main() { println!(\"{}\", a_tiny::tiny() + z_heavy::h_10(31)); }\n"
)

trace_path = root / "trace.jsonl"
run(
    [str(nanorust), "build", "-p", "app", "-j", "1", "--target-dir", str(root / "lpt_t1")],
    ws_lpt,
    {**base_env, "NANORUST_TRACE_FILE": str(trace_path)},
)
assert trace_path.is_file(), "trace.jsonl not created"
events = [json.loads(line) for line in trace_path.read_text().splitlines() if line.strip()]
assert len(events) >= 3, events
required_keys = {
    "crate_name", "kind", "start_ms", "wall_ms", "cache_hit",
    "build_script_ms", "parse_ms", "front_ms", "codegen_ms", "link_ms", "bytes_out"
}
for ev in events:
    assert required_keys.issubset(ev.keys()), ev
lib_order = [ev["crate_name"] for ev in events if ev["kind"] == "lib"]
assert "z_heavy" in lib_order and "a_tiny" in lib_order, lib_order
assert lib_order.index("z_heavy") < lib_order.index("a_tiny"), f"LPT must schedule heavy leaf before tiny leaf: {lib_order}"
heavy_ev = [ev for ev in events if ev["crate_name"] == "z_heavy"][0]
tiny_ev = [ev for ev in events if ev["crate_name"] == "a_tiny"][0]
assert heavy_ev["priority_ms"] > tiny_ev["priority_ms"], (heavy_ev, tiny_ev)

times_file = nr_home / "crate_times.json"
assert times_file.is_file(), "crate_times.json not persisted"
times_data = json.loads(times_file.read_text())
assert times_data["version"] == 2
assert "z_heavy" in times_data["crates"] and "a_tiny" in times_data["crates"], times_data
print("TRACE_AND_LPT_OK")

# 4. Upgraded doctor + Zero-dep stdio JSON-RPC 2.0 MCP server (NDJSON + Content-Length)
doc_res = run([str(nanorust), "doctor", "--json"], ws_lpt, base_env)
doc_json = json.loads(doc_res.stdout)
assert doc_json["ok"] is True, doc_json
assert doc_json["cores"] >= 1
assert doc_json["build_cache_bs_entries"] >= 1
assert doc_json["build_cache_cc_entries"] >= 1
assert doc_json["crate_times_entries"] >= 2

# Send NDJSON + Content-Length framed JSON-RPC 2.0 requests to nanorust mcp
req1 = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}) + "\n"
notif = json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}) + "\n"
req2 = json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/list"}) + "\n"
req3 = json.dumps({"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "nanorust_doctor", "arguments": {}}}) + "\n"
req4_body = json.dumps({
    "jsonrpc": "2.0",
    "id": 4,
    "method": "tools/call",
    "params": {"name": "nanorust_trace_analyze", "arguments": {"trace_file": str(trace_path)}},
})
req4 = f"Content-Length: {len(req4_body.encode())}\r\n\r\n{req4_body}"
req5 = json.dumps({
    "jsonrpc": "2.0",
    "id": 5,
    "method": "tools/call",
    "params": {"name": "nanorust_check", "arguments": {"package": "app", "target_dir": str(root / "mcp_t")}},
}) + "\n"

mcp_proc = subprocess.run(
    [str(nanorust), "mcp", "--cwd", str(ws_lpt)],
    input=(req1 + notif + req2 + req3 + req4 + req5).encode(),
    env=base_env,
    capture_output=True,
)
assert mcp_proc.returncode == 0, mcp_proc.stderr.decode(errors="replace")

# Parse mixed NDJSON and Content-Length responses
raw = mcp_proc.stdout
pos = 0
responses = []
while pos < len(raw):
    while pos < len(raw) and raw[pos:pos+1] in (b"\r", b"\n"):
        pos += 1
    if pos >= len(raw):
        break
    if raw[pos:].startswith(b"Content-Length:"):
        hdr_end = raw.index(b"\r\n\r\n", pos)
        cl = int(raw[pos:hdr_end].decode().split(":", 1)[1].strip())
        body_start = hdr_end + 4
        responses.append(json.loads(raw[body_start:body_start + cl].decode()))
        pos = body_start + cl
    else:
        nl = raw.find(b"\n", pos)
        if nl == -1:
            nl = len(raw)
        responses.append(json.loads(raw[pos:nl].decode()))
        pos = nl + 1

assert len(responses) == 5, responses
assert responses[0]["id"] == 1 and responses[0]["result"]["protocolVersion"] == "2024-11-05"
assert responses[0]["result"]["serverInfo"]["name"] == "nanorust"

tool_names = {t["name"] for t in responses[1]["result"]["tools"]}
assert tool_names == {"nanorust_build", "nanorust_check", "nanorust_doctor", "nanorust_trace_analyze"}, tool_names

doc_call = responses[2]["result"]
assert doc_call["isError"] is False
doc_payload = json.loads(doc_call["content"][0]["text"])
assert doc_payload["ok"] is True and doc_payload["cores"] >= 1

trace_call = responses[3]["result"]
assert trace_call["isError"] is False
trace_payload = json.loads(trace_call["content"][0]["text"])
assert trace_payload["total_events"] >= 3
assert len(trace_payload["top_slowest"]) >= 3
assert "critical_path_ms" in trace_payload and "cache_hit_rate_pct" in trace_payload

check_call = responses[4]["result"]
assert check_call["isError"] is False, check_call
check_payload = json.loads(check_call["content"][0]["text"])
assert check_payload["ok"] is True, check_payload
print("MCP_AND_DOCTOR_OK")
# PY_END
#endif
