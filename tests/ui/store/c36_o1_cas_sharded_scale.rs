// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: sed -n 's|^// PY: ||p' "%s" > "%t.dir/run.py"
// RUN: python3 "%t.dir/run.py" %nanorust-ir "%t.dir" | %FileCheck "%s"
// CHECK: C36_O1_CAS_SHARDED_SCALE_OK
// PY: import concurrent.futures, hashlib, hmac, http.client, http.server, json, os, re, struct, subprocess, sys, threading, urllib.parse
// PY:
// PY: bin_dir = os.path.dirname(sys.argv[1])
// PY: work = sys.argv[2]
// PY: nanorust = os.path.join(bin_dir, "nanorust")
// PY:
// PY: class KeepAliveClient:
// PY:     def __init__(self, port, timeout=15):
// PY:         self.port = port
// PY:         self.timeout = timeout
// PY:         self.conn = None
// PY:     def req(self, method, path, body=b"", token=None):
// PY:         headers = {}
// PY:         if token is not None:
// PY:             headers["Authorization"] = f"Bearer {token}"
// PY:         for attempt in range(2):
// PY:             if self.conn is None:
// PY:                 self.conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=self.timeout)
// PY:             try:
// PY:                 self.conn.request(method, path, body=body, headers=headers)
// PY:                 resp = self.conn.getresponse()
// PY:                 data = resp.read()
// PY:                 if resp.will_close:
// PY:                     self.conn.close()
// PY:                     self.conn = None
// PY:                 return resp.status, data
// PY:             except (http.client.HTTPException, ConnectionError, OSError):
// PY:                 try:
// PY:                     self.conn.close()
// PY:                 except Exception:
// PY:                     pass
// PY:                 self.conn = None
// PY:                 if attempt == 1:
// PY:                     raise
// PY:     def close(self):
// PY:         if self.conn is not None:
// PY:             try:
// PY:                 self.conn.close()
// PY:             except Exception:
// PY:                 pass
// PY:             self.conn = None
// PY:
// PY: def start_server(store_dir, extra_args, extra_env=None):
// PY:     env = os.environ.copy()
// PY:     for k in ("NANORUST_REMOTE", "NANORUST_REMOTE_TOKEN", "NANORUST_REMOTE_TOKEN_FILE", "NANORUST_WRITE_TOKENS", "NANORUST_READ_TOKENS", "NANORUST_S3_ENDPOINT", "NANORUST_S3_BUCKET", "NANORUST_S3_REGION", "NANORUST_S3_ACCESS_KEY", "NANORUST_S3_SECRET_KEY"):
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
// PY: def sha_field(h, tag, data):
// PY:     tb = tag.encode()
// PY:     h.update(struct.pack("<Q", len(tb)))
// PY:     h.update(tb)
// PY:     h.update(struct.pack("<Q", len(data)))
// PY:     h.update(data)
// PY:
// PY: def action_key_bytes(pre_bytes, manifest_bytes):
// PY:     h = hashlib.sha256()
// PY:     sha_field(h, "schema", b"nanorust-store-v1")
// PY:     sha_field(h, "pre-key", pre_bytes)
// PY:     sha_field(h, "manifest", manifest_bytes)
// PY:     return h.digest()
// PY:
// PY: def encode_object(kind, d1, d2=None):
// PY:     if kind == 3:
// PY:         return bytes([kind]) + d1 + d2
// PY:     return bytes([kind]) + d1
// PY:
// PY: def encode_wants(objs):
// PY:     out = bytearray(b"nrw1")
// PY:     out += struct.pack("<I", len(objs))
// PY:     for obj in objs:
// PY:         out += encode_object(*obj)
// PY:     return bytes(out)
// PY:
// PY: def decode_wants(data):
// PY:     assert data[:4] == b"nrw1", data[:16]
// PY:     (count,) = struct.unpack("<I", data[4:8])
// PY:     at = 8
// PY:     out = []
// PY:     for _ in range(count):
// PY:         kind = data[at]
// PY:         at += 1
// PY:         if kind == 3:
// PY:             d1 = data[at:at + 32]; at += 32
// PY:             d2 = data[at:at + 32]; at += 32
// PY:             out.append((kind, d1, d2))
// PY:         else:
// PY:             d1 = data[at:at + 32]; at += 32
// PY:             out.append((kind, d1, None))
// PY:     assert at == len(data)
// PY:     return out
// PY:
// PY: def encode_records(recs):
// PY:     out = bytearray(b"nrb1")
// PY:     out += struct.pack("<I", len(recs))
// PY:     for obj, payload in recs:
// PY:         out += encode_object(*obj)
// PY:         out.append(0)
// PY:         out += struct.pack("<Q", len(payload))
// PY:         out += payload
// PY:     return bytes(out)
// PY:
// PY: def decode_records(data):
// PY:     assert data[:4] == b"nrb1", data[:16]
// PY:     (count,) = struct.unpack("<I", data[4:8])
// PY:     at = 8
// PY:     out = []
// PY:     for _ in range(count):
// PY:         kind = data[at]; at += 1
// PY:         if kind == 3:
// PY:             d1 = data[at:at + 32]; at += 32
// PY:             d2 = data[at:at + 32]; at += 32
// PY:             obj = (kind, d1, d2)
// PY:         else:
// PY:             d1 = data[at:at + 32]; at += 32
// PY:             obj = (kind, d1, None)
// PY:         status = data[at]; at += 1
// PY:         payload = None
// PY:         if status == 0:
// PY:             (length,) = struct.unpack("<Q", data[at:at + 8]); at += 8
// PY:             payload = data[at:at + length]; at += length
// PY:         out.append((obj, status, payload))
// PY:     assert at == len(data)
// PY:     return out
// PY:
// PY: def make_bundle(tag):
// PY:     blob = f"c36-cas-blob-payload-{tag}".encode() * 4
// PY:     blob_dig = hashlib.sha256(blob).digest()
// PY:     pre_dig = hashlib.sha256(f"c36-pre-key-{tag}".encode()).digest()
// PY:     src_dig = hashlib.sha256(f"c36-src-{tag}".encode()).hexdigest()
// PY:     manifest = f"nanorust-manifest v1\nfile {src_dig} src/lib.rs\n".encode()
// PY:     manifest_dig = hashlib.sha256(manifest).digest()
// PY:     act_dig = action_key_bytes(pre_dig, manifest_dig)
// PY:     action = f"nanorust-action v1\nbackend nanorust\noutput {blob_dig.hex()} {len(blob)} - libdemo.rlib\nstdout 0\n\nstderr 0\n\n".encode()
// PY:     return pre_dig, manifest_dig, act_dig, blob_dig, blob, action, manifest
// PY:
// PY: def verify_sigv4(method, path_with_query, headers, body, region, access_key, secret_key):
// PY:     auth = headers.get("Authorization", "")
// PY:     amz_date = headers.get("x-amz-date", "")
// PY:     payload_hdr = headers.get("x-amz-content-sha256", "")
// PY:     host = headers.get("Host", "")
// PY:     assert amz_date and payload_hdr and auth.startswith("AWS4-HMAC-SHA256 "), (auth, amz_date, payload_hdr)
// PY:     assert payload_hdr == hashlib.sha256(body).hexdigest(), (payload_hdr, hashlib.sha256(body).hexdigest())
// PY:     date_stamp = amz_date[:8]
// PY:     if "?" in path_with_query:
// PY:         uri, query = path_with_query.split("?", 1)
// PY:     else:
// PY:         uri, query = path_with_query, ""
// PY:     canonical_headers = f"host:{host}\nx-amz-content-sha256:{payload_hdr}\nx-amz-date:{amz_date}\n"
// PY:     signed_headers = "host;x-amz-content-sha256;x-amz-date"
// PY:     canonical_req = f"{method}\n{uri}\n{query}\n{canonical_headers}\n{signed_headers}\n{payload_hdr}"
// PY:     scope = f"{date_stamp}/{region}/s3/aws4_request"
// PY:     sts = f"AWS4-HMAC-SHA256\n{amz_date}\n{scope}\n{hashlib.sha256(canonical_req.encode()).hexdigest()}"
// PY:     def h(k, m):
// PY:         return hmac.new(k, m.encode(), hashlib.sha256).digest()
// PY:     k_date = h(("AWS4" + secret_key).encode(), date_stamp)
// PY:     k_region = h(k_date, region)
// PY:     k_service = h(k_region, "s3")
// PY:     k_signing = h(k_service, "aws4_request")
// PY:     sig = hmac.new(k_signing, sts.encode(), hashlib.sha256).hexdigest()
// PY:     expected = f"AWS4-HMAC-SHA256 Credential={access_key}/{scope}, SignedHeaders={signed_headers}, Signature={sig}"
// PY:     assert auth == expected, f"SigV4 mismatch:\ngot:      {auth}\nexpected: {expected}"
// PY:
// PY: procs = []
// PY: s3_httpd = None
// PY: try:
// PY:     qdir = os.path.join(work, "srv1", "quarantine")
// PY:     srv1, port1 = start_server(
// PY:         os.path.join(work, "srv1"),
// PY:         ["--workers", "16", "--write-token", "wtok-scale", "--read-token", "rtok-scale", "--quarantine-dir", qdir],
// PY:     )
// PY:     procs.append(srv1)
// PY:
// PY:     c1 = KeepAliveClient(port1)
// PY:     st, body = c1.req("GET", "/healthz")
// PY:     assert st == 200 and body == b"ok\n", (st, body)
// PY:     st, _ = c1.req("GET", "/v1/stats")
// PY:     assert st == 401, st
// PY:
// PY:     bad_blob = b"corrupted-payload"
// PY:     bad_dig = hashlib.sha256(b"other").hexdigest()
// PY:     st, _ = c1.req("PUT", f"/v1/blobs/{bad_dig[:2]}/{bad_dig}", body=bad_blob, token="wtok-scale")
// PY:     assert st == 400, st
// PY:
// PY:     q_blob = b"quarantined-untrusted-blob"
// PY:     q_dig = hashlib.sha256(q_blob).hexdigest()
// PY:     st, _ = c1.req("PUT", f"/v1/blobs/{q_dig[:2]}/{q_dig}", body=q_blob, token="rtok-scale")
// PY:     assert st == 201, st
// PY:     st, _ = c1.req("GET", f"/v1/blobs/{q_dig[:2]}/{q_dig}", token="wtok-scale")
// PY:     assert st == 404, st
// PY:     assert os.path.isfile(os.path.join(qdir, "blobs", q_dig[:2], q_dig))
// PY:     c1.close()
// PY:
// PY:     def run_client(worker_id):
// PY:         cli = KeepAliveClient(port1)
// PY:         try:
// PY:             for item in range(8):
// PY:                 tag = f"w{worker_id}-i{item}"
// PY:                 pre_dig, manifest_dig, act_dig, blob_dig, blob, action, manifest = make_bundle(tag)
// PY:                 pk_hex = pre_dig.hex()
// PY:                 fan = pk_hex[:2]
// PY:                 objs = [(0, blob_dig, None), (1, act_dig, None), (3, pre_dig, manifest_dig)]
// PY:
// PY:                 st, body = cli.req("POST", f"/v1/batch/missing/{fan}/{pk_hex}", body=encode_wants(objs), token="wtok-scale")
// PY:                 assert st == 200 and len(decode_wants(body)) == 3, (st, len(body))
// PY:
// PY:                 recs = [((0, blob_dig, None), blob), ((1, act_dig, None), action), ((3, pre_dig, manifest_dig), manifest)]
// PY:                 st, body = cli.req("POST", f"/v1/batch/upload/{fan}/{pk_hex}", body=encode_records(recs), token="wtok-scale")
// PY:                 assert st == 200, (st, body)
// PY:
// PY:                 st, body = cli.req("POST", f"/v1/batch/missing/{fan}/{pk_hex}", body=encode_wants(objs), token="wtok-scale")
// PY:                 assert st == 200 and len(decode_wants(body)) == 0, st
// PY:
// PY:                 for _ in range(2):
// PY:                     st, body = cli.req("GET", f"/v1/batch/lookup/{fan}/{pk_hex}", token="rtok-scale")
// PY:                     assert st == 200, st
// PY:                     found = decode_records(body)
// PY:                     assert len(found) == 2, found
// PY:                     assert found[0][0] == (3, pre_dig, manifest_dig) and found[0][1] == 0 and found[0][2] == manifest
// PY:                     assert found[1][0] == (1, act_dig, None) and found[1][1] == 0 and found[1][2] == action
// PY:
// PY:                 st, body = cli.req("POST", f"/v1/batch/fetch/{fan}/{pk_hex}", body=encode_wants([(0, blob_dig, None)]), token="rtok-scale")
// PY:                 assert st == 200, st
// PY:                 fetched = decode_records(body)
// PY:                 assert len(fetched) == 1 and fetched[0][1] == 0 and fetched[0][2] == blob
// PY:
// PY:                 h1 = f"{worker_id * 1000 + item + 1:032x}"
// PY:                 h2 = f"{worker_id * 1000 + item + 50000:032x}"
// PY:                 lease_path = f"/v1/lease/{pk_hex}/{act_dig.hex()}"
// PY:                 st, body = cli.req("POST", lease_path, body=f"claim {h1} 15000\n".encode(), token="wtok-scale")
// PY:                 assert st == 200 and body.startswith(b"granted "), (st, body)
// PY:                 st, body = cli.req("POST", lease_path, body=f"claim {h2} 15000\n".encode(), token="wtok-scale")
// PY:                 assert st == 409 and body.startswith(b"held "), (st, body)
// PY:                 st, body = cli.req("POST", lease_path, body=f"renew {h1} 15000\n".encode(), token="wtok-scale")
// PY:                 assert st == 200 and body.startswith(b"granted "), (st, body)
// PY:                 st, body = cli.req("POST", lease_path, body=f"release {h1} 15000\n".encode(), token="wtok-scale")
// PY:                 assert st == 200 and body == b"released\n", (st, body)
// PY:         finally:
// PY:             cli.close()
// PY:
// PY:     with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
// PY:         futs = [pool.submit(run_client, wid) for wid in range(16)]
// PY:         for fut in futs:
// PY:             fut.result()
// PY:
// PY:     c1 = KeepAliveClient(port1)
// PY:     st, body = c1.req("GET", "/v1/stats", token="rtok-scale")
// PY:     c1.close()
// PY:     assert st == 200
// PY:     stats1 = json.loads(body.decode())
// PY:     assert set(stats1.keys()) == {"entries", "bytes", "hits", "misses", "uploads_accepted", "uploads_rejected", "quarantine_uploads", "uptime_secs"}, stats1
// PY:     assert stats1["entries"] == 128 * 3, stats1
// PY:     assert stats1["bytes"] > 0, stats1
// PY:     assert stats1["hits"] >= 128 * 5, stats1
// PY:     assert stats1["uploads_accepted"] == 128 * 3, stats1
// PY:     assert stats1["uploads_rejected"] >= 1, stats1
// PY:     assert stats1["quarantine_uploads"] == 1, stats1
// PY:
// PY:     srv_lru, port_lru = start_server(
// PY:         os.path.join(work, "srv_lru"),
// PY:         ["--max-size", "16K", "--write-token", "wtok-lru"],
// PY:     )
// PY:     procs.append(srv_lru)
// PY:     c_lru = KeepAliveClient(port_lru)
// PY:     last_dig = None
// PY:     last_blob = None
// PY:     for i in range(40):
// PY:         b = (f"lru-blob-{i:04d}-".encode() + b"x" * 1024)[:1024]
// PY:         d = hashlib.sha256(b).hexdigest()
// PY:         st, _ = c_lru.req("PUT", f"/v1/blobs/{d[:2]}/{d}", body=b, token="wtok-lru")
// PY:         assert st == 201, (i, st)
// PY:         last_dig, last_blob = d, b
// PY:     st, body = c_lru.req("GET", "/v1/stats", token="wtok-lru")
// PY:     assert st == 200
// PY:     stats_lru = json.loads(body.decode())
// PY:     assert stats_lru["bytes"] <= 16384, stats_lru
// PY:     assert stats_lru["entries"] <= 16, stats_lru
// PY:     st, body = c_lru.req("GET", f"/v1/blobs/{last_dig[:2]}/{last_dig}", token="wtok-lru")
// PY:     assert st == 200 and body == last_blob, (st, len(body))
// PY:     c_lru.close()
// PY:
// PY:     s3_lock = threading.Lock()
// PY:     s3_objects = {}
// PY:     s3_counts = {"PUT": 0, "GET": 0, "HEAD": 0, "LIST": 0, "SIGV4_OK": 0}
// PY:     S3_BUCKET = "nanorust-cas"
// PY:     S3_REGION = "us-east-1"
// PY:     S3_AK = "test-access-key"
// PY:     S3_SK = "test-secret-key"
// PY:
// PY:     class MockS3Handler(http.server.BaseHTTPRequestHandler):
// PY:         protocol_version = "HTTP/1.1"
// PY:         def log_message(self, fmt, *args):
// PY:             pass
// PY:         def _send(self, status, body=b"", content_type="application/octet-stream"):
// PY:             self.send_response(status)
// PY:             self.send_header("Content-Length", str(len(body)))
// PY:             self.send_header("Content-Type", content_type)
// PY:             self.end_headers()
// PY:             if body and self.command != "HEAD":
// PY:                 self.wfile.write(body)
// PY:         def do_PUT(self):
// PY:             n = int(self.headers.get("Content-Length", "0"))
// PY:             body = self.rfile.read(n) if n else b""
// PY:             verify_sigv4("PUT", self.path, self.headers, body, S3_REGION, S3_AK, S3_SK)
// PY:             prefix = f"/{S3_BUCKET}/"
// PY:             assert self.path.startswith(prefix), self.path
// PY:             key = self.path[len(prefix):]
// PY:             with s3_lock:
// PY:                 s3_objects[key] = body
// PY:                 s3_counts["PUT"] += 1
// PY:                 s3_counts["SIGV4_OK"] += 1
// PY:             self._send(200)
// PY:         def do_HEAD(self):
// PY:             verify_sigv4("HEAD", self.path, self.headers, b"", S3_REGION, S3_AK, S3_SK)
// PY:             prefix = f"/{S3_BUCKET}/"
// PY:             key = self.path[len(prefix):]
// PY:             with s3_lock:
// PY:                 s3_counts["HEAD"] += 1
// PY:                 s3_counts["SIGV4_OK"] += 1
// PY:                 found = key in s3_objects
// PY:             self._send(200 if found else 404)
// PY:         def do_GET(self):
// PY:             verify_sigv4("GET", self.path, self.headers, b"", S3_REGION, S3_AK, S3_SK)
// PY:             parsed = urllib.parse.urlsplit(self.path)
// PY:             if parsed.path == f"/{S3_BUCKET}":
// PY:                 qs = urllib.parse.parse_qs(parsed.query)
// PY:                 assert qs.get("list-type") == ["2"], qs
// PY:                 pfx = qs.get("prefix", [""])[0]
// PY:                 with s3_lock:
// PY:                     s3_counts["LIST"] += 1
// PY:                     s3_counts["SIGV4_OK"] += 1
// PY:                     matched = sorted(k for k in s3_objects if k.startswith(pfx))
// PY:                 items = "".join(f"<Contents><Key>{k}</Key></Contents>" for k in matched)
// PY:                 xml = f'<?xml version="1.0" encoding="UTF-8"?><ListBucketResult><IsTruncated>false</IsTruncated>{items}</ListBucketResult>'.encode()
// PY:                 self._send(200, xml, "application/xml")
// PY:                 return
// PY:             prefix = f"/{S3_BUCKET}/"
// PY:             key = parsed.path[len(prefix):]
// PY:             with s3_lock:
// PY:                 s3_counts["GET"] += 1
// PY:                 s3_counts["SIGV4_OK"] += 1
// PY:                 data = s3_objects.get(key)
// PY:             if data is None:
// PY:                 self._send(404)
// PY:             else:
// PY:                 self._send(200, data)
// PY:
// PY:     s3_httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), MockS3Handler)
// PY:     s3_port = s3_httpd.server_address[1]
// PY:     threading.Thread(target=s3_httpd.serve_forever, daemon=True).start()
// PY:
// PY:     s3_args = ["--s3-endpoint", f"http://127.0.0.1:{s3_port}", "--s3-bucket", S3_BUCKET, "--s3-region", S3_REGION, "--write-token", "s3-tok"]
// PY:     s3_env = {"NANORUST_S3_ACCESS_KEY": S3_AK, "NANORUST_S3_SECRET_KEY": S3_SK}
// PY:     pod_a, port_a = start_server(os.path.join(work, "pod_a"), s3_args, s3_env)
// PY:     procs.append(pod_a)
// PY:     pod_b, port_b = start_server(os.path.join(work, "pod_b"), s3_args, s3_env)
// PY:     procs.append(pod_b)
// PY:
// PY:     pre_dig, manifest_dig, act_dig, blob_dig, blob, action, manifest = make_bundle("s3-horizontal-1")
// PY:     pk_hex = pre_dig.hex()
// PY:     fan = pk_hex[:2]
// PY:     recs = [((0, blob_dig, None), blob), ((1, act_dig, None), action), ((3, pre_dig, manifest_dig), manifest)]
// PY:     ca = KeepAliveClient(port_a)
// PY:     st, body = ca.req("POST", f"/v1/batch/upload/{fan}/{pk_hex}", body=encode_records(recs), token="s3-tok")
// PY:     ca.close()
// PY:     assert st == 200, (st, body)
// PY:     assert s3_counts["PUT"] == 3, s3_counts
// PY:
// PY:     cb = KeepAliveClient(port_b)
// PY:     b_hex = blob_dig.hex()
// PY:     st, _ = cb.req("HEAD", f"/v1/blobs/{b_hex[:2]}/{b_hex}", token="s3-tok")
// PY:     assert st == 200, st
// PY:
// PY:     st, body = cb.req("GET", f"/v1/batch/lookup/{fan}/{pk_hex}", token="s3-tok")
// PY:     assert st == 200, st
// PY:     found = decode_records(body)
// PY:     assert len(found) == 2 and found[0][2] == manifest and found[1][2] == action, found
// PY:
// PY:     list_before = s3_counts["LIST"]
// PY:     st, body = cb.req("GET", f"/v1/batch/lookup/{fan}/{pk_hex}", token="s3-tok")
// PY:     assert st == 200, st
// PY:     assert s3_counts["LIST"] == list_before, (s3_counts["LIST"], list_before)
// PY:
// PY:     st, body = cb.req("POST", f"/v1/batch/fetch/{fan}/{pk_hex}", body=encode_wants([(0, blob_dig, None)]), token="s3-tok")
// PY:     assert st == 200, st
// PY:     fetched = decode_records(body)
// PY:     assert len(fetched) == 1 and fetched[0][2] == blob, fetched
// PY:     cb.close()
// PY:     assert s3_counts["SIGV4_OK"] >= 7, s3_counts
// PY:
// PY:     print("C36_O1_CAS_SHARDED_SCALE_OK")
// PY: finally:
// PY:     for p in procs:
// PY:         stop_server(p)
// PY:     if s3_httpd is not None:
// PY:         s3_httpd.shutdown()
