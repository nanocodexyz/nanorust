// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/fakebin"
// RUN: printf '[package]\nname = "c34_cas_probe"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sed -n 's|^// PY: ||p' "%s" > "%t.dir/run.py"
// RUN: python3 "%t.dir/run.py" %nanorust-ir "%t.dir" | %FileCheck "%s"
// CHECK: C34_STORE_SERVE_AUTH_WARM_OK
// PY: import hashlib, http.client, json, os, re, subprocess, sys
// PY: 
// PY: bin_dir = os.path.dirname(sys.argv[1])
// PY: work = sys.argv[2]
// PY: nanorust = os.path.join(bin_dir, "nanorust")
// PY: backend = os.path.join(bin_dir, "librustc_codegen_nanorust.so")
// PY: manifest = os.path.join(work, "crate", "Cargo.toml")
// PY: 
// PY: def req(port, method, path, body=b"", token=None):
// PY:     conn = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
// PY:     headers = {}
// PY:     if token is not None:
// PY:         headers["Authorization"] = f"Bearer {token}"
// PY:     conn.request(method, path, body=body, headers=headers)
// PY:     resp = conn.getresponse()
// PY:     data = resp.read()
// PY:     conn.close()
// PY:     return resp.status, data
// PY: 
// PY: def start_server(store_dir, extra_args, extra_env=None):
// PY:     env = os.environ.copy()
// PY:     for k in ("NANORUST_REMOTE", "NANORUST_REMOTE_TOKEN", "NANORUST_REMOTE_TOKEN_FILE", "NANORUST_WRITE_TOKENS", "NANORUST_READ_TOKENS"):
// PY:         env.pop(k, None)
// PY:     env["NANORUST_HOME"] = os.path.join(store_dir, "home")
// PY:     env["NANORUST_STORE"] = os.path.join(store_dir, "store")
// PY:     if extra_env:
// PY:         env.update(extra_env)
// PY:     proc = subprocess.Popen(
// PY:         [nanorust, "store", "serve", "--listen", "127.0.0.1:0", *extra_args],
// PY:         stdout=subprocess.PIPE,
// PY:         stderr=subprocess.PIPE,
// PY:         text=True,
// PY:         env=env,
// PY:     )
// PY:     line = proc.stdout.readline()
// PY:     m = re.search(r"http://127\.0\.0\.1:(\d+)", line)
// PY:     assert m, f"server failed to report bound port: stdout={line!r} stderr={proc.stderr.read()!r}"
// PY:     return proc, int(m.group(1))
// PY: 
// PY: def stop_server(proc):
// PY:     if proc is not None:
// PY:         proc.terminate()
// PY:         try:
// PY:             proc.wait(timeout=5)
// PY:         except subprocess.TimeoutExpired:
// PY:             proc.kill()
// PY:             proc.wait(timeout=5)
// PY: 
// PY: srv1 = None
// PY: srv2 = None
// PY: try:
// PY:     wf = os.path.join(work, "write_tokens.txt")
// PY:     rf = os.path.join(work, "read_tokens.txt")
// PY:     with open(wf, "w") as fh:
// PY:         fh.write("wtok-rot-1\n")
// PY:     with open(rf, "w") as fh:
// PY:         fh.write("rtok-rot-1\n")
// PY: 
// PY:     srv1, port1 = start_server(
// PY:         os.path.join(work, "srv1"),
// PY:         ["--token", "legacy-tok", "--write-token", "wtok-static", "--read-token", "rtok-static", "--write-tokens-file", wf, "--read-tokens-file", rf],
// PY:         {"NANORUST_WRITE_TOKENS": "env-w1, env-w2", "NANORUST_READ_TOKENS": "env-r1,env-r2"},
// PY:     )
// PY: 
// PY:     st, body = req(port1, "GET", "/healthz")
// PY:     assert st == 200 and body == b"ok\n", (st, body)
// PY: 
// PY:     st, _ = req(port1, "GET", "/v1/stats")
// PY:     assert st == 401, st
// PY:     st, _ = req(port1, "GET", "/v1/stats", token="wrong-token")
// PY:     assert st == 401, st
// PY: 
// PY:     st, body = req(port1, "GET", "/v1/stats", token="rtok-static")
// PY:     assert st == 200, (st, body)
// PY:     stats1 = json.loads(body.decode())
// PY:     expected_keys = {"entries", "bytes", "hits", "misses", "uploads_accepted", "uploads_rejected", "quarantine_uploads", "uptime_secs"}
// PY:     assert set(stats1.keys()) == expected_keys, stats1
// PY: 
// PY:     blob_a = b"trusted-payload-alpha"
// PY:     dig_a = hashlib.sha256(blob_a).hexdigest()
// PY:     path_a = f"/v1/blobs/{dig_a[:2]}/{dig_a}"
// PY: 
// PY:     st, _ = req(port1, "PUT", path_a, body=blob_a, token="rtok-static")
// PY:     assert st == 403, f"expected 403 for read-token PUT without quarantine, got {st}"
// PY:     st, _ = req(port1, "PUT", path_a, body=blob_a, token="env-r2")
// PY:     assert st == 403, f"expected 403 for env read-token PUT, got {st}"
// PY:     st, _ = req(port1, "POST", f"/v1/batch/upload/{dig_a[:2]}/{dig_a}", body=b"batch 1\n", token="rtok-static")
// PY:     assert st == 403, f"expected 403 for read-token batch upload, got {st}"
// PY: 
// PY:     st, _ = req(port1, "PUT", path_a, body=blob_a, token="wtok-rot-1")
// PY:     assert st == 201, st
// PY:     st, body = req(port1, "GET", path_a, token="rtok-rot-1")
// PY:     assert st == 200 and body == blob_a, (st, body)
// PY:     st, body = req(port1, "GET", path_a, token="env-w2")
// PY:     assert st == 200 and body == blob_a, (st, body)
// PY:     st, body = req(port1, "GET", path_a, token="legacy-tok")
// PY:     assert st == 200 and body == blob_a, (st, body)
// PY: 
// PY:     wf_tmp = wf + ".new"
// PY:     with open(wf_tmp, "w") as fh:
// PY:         fh.write("wtok-rot-2\n")
// PY:     os.replace(wf_tmp, wf)
// PY: 
// PY:     st, _ = req(port1, "GET", "/v1/stats", token="wtok-rot-1")
// PY:     assert st == 401, f"old rotated write token should be rejected, got {st}"
// PY:     st, _ = req(port1, "GET", "/v1/stats", token="wtok-rot-2")
// PY:     assert st == 200, f"new rotated write token should succeed, got {st}"
// PY: 
// PY:     stop_server(srv1)
// PY:     srv1 = None
// PY: 
// PY:     qdir = os.path.join(work, "srv2", "quarantine")
// PY:     srv2, port2 = start_server(
// PY:         os.path.join(work, "srv2"),
// PY:         ["--write-token", "wtok-main", "--read-token", "rtok-worker", "--quarantine-dir", qdir],
// PY:     )
// PY: 
// PY:     st, body = req(port2, "GET", "/healthz")
// PY:     assert st == 200 and body == b"ok\n", (st, body)
// PY:     st, _ = req(port2, "GET", "/v1/stats")
// PY:     assert st == 401, st
// PY: 
// PY:     good_bytes = b"integrity-verified-blob"
// PY:     good_dig = hashlib.sha256(good_bytes).hexdigest()
// PY:     good_path = f"/v1/blobs/{good_dig[:2]}/{good_dig}"
// PY:     st, _ = req(port2, "PUT", good_path, body=b"corrupted-bytes-mismatch", token="wtok-main")
// PY:     assert st == 400, f"corrupted blob PUT must return 400, got {st}"
// PY: 
// PY:     poison_bytes = b"untrusted-worker-poison-blob"
// PY:     poison_dig = hashlib.sha256(poison_bytes).hexdigest()
// PY:     poison_path = f"/v1/blobs/{poison_dig[:2]}/{poison_dig}"
// PY:     st, _ = req(port2, "PUT", poison_path, body=poison_bytes, token="rtok-worker")
// PY:     assert st == 201, f"quarantined PUT should return 201, got {st}"
// PY:     st, _ = req(port2, "GET", poison_path, token="wtok-main")
// PY:     assert st == 404, f"quarantined object must never be visible to trusted GET, got {st}"
// PY:     st, _ = req(port2, "GET", poison_path, token="rtok-worker")
// PY:     assert st == 404, f"quarantined object must never be visible to worker GET, got {st}"
// PY:     assert os.path.isfile(os.path.join(qdir, "blobs", poison_dig[:2], poison_dig))
// PY: 
// PY:     st, body = req(port2, "GET", "/v1/stats", token="wtok-main")
// PY:     assert st == 200
// PY:     stats2 = json.loads(body.decode())
// PY:     assert stats2["uploads_rejected"] >= 1, stats2
// PY:     assert stats2["quarantine_uploads"] >= 1, stats2
// PY: 
// PY:     write_tok_file = os.path.join(work, "client_write.tok")
// PY:     read_tok_file = os.path.join(work, "client_read.tok")
// PY:     with open(write_tok_file, "w") as fh:
// PY:         fh.write("  wtok-main  \n")
// PY:     with open(read_tok_file, "w") as fh:
// PY:         fh.write("rtok-worker\n")
// PY: 
// PY:     warm_env = os.environ.copy()
// PY:     warm_env.pop("NANORUST_REMOTE_TOKEN", None)
// PY:     warm_env["NANORUST_HOME"] = os.path.join(work, "warm-home")
// PY:     warm_env["NANORUST_BACKEND"] = backend
// PY:     warm_env["NANORUST_BACKEND_BY_PATH"] = "1"
// PY:     warm_env["NANORUST_NODE_TIER"] = "0"
// PY:     warm_env["NANORUST_REMOTE"] = f"http://127.0.0.1:{port2}"
// PY:     warm_env["NANORUST_REMOTE_TOKEN_FILE"] = write_tok_file
// PY:     warm_proc = subprocess.run(
// PY:         [nanorust, "store", "warm", "--push", "--locked", "--json", "--manifest-path", manifest, "--target-dir", os.path.join(work, "td-warm")],
// PY:         env=warm_env,
// PY:         capture_output=True,
// PY:         text=True,
// PY:         check=True,
// PY:     )
// PY:     warm_out = json.loads(warm_proc.stdout.strip().splitlines()[-1])
// PY:     assert warm_out["manifests"] == 1, warm_out
// PY:     assert warm_out["compiled"] >= 1, warm_out
// PY:     assert warm_out["uploaded"] >= 1, warm_out
// PY:     assert warm_out["elapsed_ms"] >= 0, warm_out
// PY: 
// PY:     warm_plain = subprocess.run(
// PY:         [nanorust, "store", "warm", "--locked", "--manifest-path", manifest, "--target-dir", os.path.join(work, "td-warm2")],
// PY:         env=warm_env,
// PY:         capture_output=True,
// PY:         text=True,
// PY:         check=True,
// PY:     )
// PY:     plain_line = warm_plain.stdout.strip().splitlines()[-1]
// PY:     assert "nanorust store warm: manifests=1 " in plain_line and "restored=" in plain_line and "uploaded=0 " in plain_line, plain_line
// PY: 
// PY:     worker_tel = os.path.join(work, "worker-telemetry.jsonl")
// PY:     worker_env = os.environ.copy()
// PY:     worker_env.pop("NANORUST_REMOTE_TOKEN", None)
// PY:     worker_env["NANORUST_HOME"] = os.path.join(work, "worker-home")
// PY:     worker_env["NANORUST_BACKEND"] = backend
// PY:     worker_env["NANORUST_BACKEND_BY_PATH"] = "1"
// PY:     worker_env["NANORUST_NODE_TIER"] = "0"
// PY:     worker_env["NANORUST_REMOTE"] = f"http://127.0.0.1:{port2}"
// PY:     worker_env["NANORUST_REMOTE_TOKEN_FILE"] = read_tok_file
// PY:     worker_env["NANORUST_REMOTE_PUSH"] = "0"
// PY:     worker_env["NANORUST_TELEMETRY_JSON"] = worker_tel
// PY:     subprocess.run(
// PY:         [nanorust, "build", "--locked", "--manifest-path", manifest, "--target-dir", os.path.join(work, "td-worker")],
// PY:         env=worker_env,
// PY:         check=True,
// PY:     )
// PY:     probe_out = subprocess.check_output([os.path.join(work, "td-worker", "debug", "c34_cas_probe")], text=True).strip()
// PY:     assert probe_out == "C34_CAS_PROBE_OK", probe_out
// PY: 
// PY:     worker_rows = [json.loads(line) for line in open(worker_tel).read().splitlines() if line.strip()]
// PY:     assert len(worker_rows) == 1, worker_rows
// PY:     assert worker_rows[0]["restored_remote"] >= 1, worker_rows[0]
// PY:     assert worker_rows[0]["compiled"] == 0, worker_rows[0]
// PY: 
// PY:     st, body = req(port2, "GET", "/v1/stats", token="rtok-worker")
// PY:     assert st == 200
// PY:     stats_after = json.loads(body.decode())
// PY:     assert stats_after["entries"] >= 1, stats_after
// PY:     assert stats_after["bytes"] >= 1, stats_after
// PY:     assert stats_after["hits"] >= 1, stats_after
// PY:     assert stats_after["uploads_accepted"] >= 1, stats_after
// PY: 
// PY:     fake_nextest = os.path.join(work, "fakebin", "cargo-nextest")
// PY:     with open(fake_nextest, "w") as fh:
// PY:         fh.write("#!/bin/sh\n")
// PY:         fh.write("echo \"ARGS=$*\" >> \"$NEXTEST_LOG\"\n")
// PY:         fh.write("echo \"WRAP=${RUSTC_WRAPPER:-}\" >> \"$NEXTEST_LOG\"\n")
// PY:         fh.write("echo \"NO_STORE=${NANORUST_NO_STORE:-}\" >> \"$NEXTEST_LOG\"\n")
// PY:         fh.write("echo \"LLVM_LINKER=${NANORUST_LLVM_LINKER:-}\" >> \"$NEXTEST_LOG\"\n")
// PY:         fh.write("if [ \"$2\" = \"run\" ] && [ -n \"${NANORUST_BUILD_LOG:-}\" ] && [ ! -f \"$NEXTEST_RETRIED\" ]; then\n")
// PY:         fh.write("  echo 1 > \"$NEXTEST_RETRIED\"\n")
// PY:         fh.write("  echo \"failed c34_cas_probe nanorust 1 fallback: synthetic unit=u1\" >> \"$NANORUST_BUILD_LOG\"\n")
// PY:         fh.write("  exit 1\n")
// PY:         fh.write("fi\n")
// PY:         fh.write("exit 0\n")
// PY:     os.chmod(fake_nextest, 0o755)
// PY: 
// PY:     nextest_log = os.path.join(work, "nextest.log")
// PY:     nextest_retried = os.path.join(work, "nextest.retried")
// PY:     nextest_tel = os.path.join(work, "nextest-telemetry.jsonl")
// PY:     nx_env = os.environ.copy()
// PY:     nx_env["PATH"] = os.path.join(work, "fakebin") + ":" + nx_env.get("PATH", "")
// PY:     nx_env["NANORUST_HOME"] = os.path.join(work, "warm-home")
// PY:     nx_env["NANORUST_BACKEND"] = backend
// PY:     nx_env["NANORUST_BACKEND_BY_PATH"] = "1"
// PY:     nx_env["NANORUST_TELEMETRY_JSON"] = nextest_tel
// PY:     nx_env["NEXTEST_LOG"] = nextest_log
// PY:     nx_env["NEXTEST_RETRIED"] = nextest_retried
// PY:     subprocess.run(
// PY:         [nanorust, "nextest", "run", "--locked", "-E", "test(smoke)", "--shard", "1/2", "--manifest-path", manifest, "--build-jobs", "4"],
// PY:         env=nx_env,
// PY:         check=True,
// PY:     )
// PY:     subprocess.run(
// PY:         [nanorust, "nextest", "list", "--locked", "-E", "all()", "--shard", "1/2", "--manifest-path", manifest, "--build-jobs", "2"],
// PY:         env=nx_env,
// PY:         check=True,
// PY:     )
// PY:     nx_text = open(nextest_log).read()
// PY:     assert "--keep-going" not in nx_text, nx_text
// PY:     assert f"ARGS=nextest run --locked -E test(smoke) --shard 1/2 --manifest-path {manifest} --build-jobs 4" in nx_text, nx_text
// PY:     assert f"ARGS=nextest list --locked -E all() --shard 1/2 --manifest-path {manifest} --build-jobs 2" in nx_text, nx_text
// PY:     assert "NO_STORE=\n" in nx_text, nx_text
// PY:     assert "LLVM_LINKER=\n" in nx_text, nx_text
// PY:     assert os.path.isfile(nextest_retried)
// PY: 
// PY:     nx_rows = [json.loads(line) for line in open(nextest_tel).read().splitlines() if line.strip()]
// PY:     assert len(nx_rows) == 2, nx_rows
// PY:     assert all(r["subcommand"] == "nextest" and r["mode"] == "nanorust" for r in nx_rows), nx_rows
// PY: 
// PY:     print("C34_STORE_SERVE_AUTH_WARM_OK")
// PY: finally:
// PY:     stop_server(srv1)
// PY:     stop_server(srv2)

fn main() {
    println!("C34_CAS_PROBE_OK");
}
