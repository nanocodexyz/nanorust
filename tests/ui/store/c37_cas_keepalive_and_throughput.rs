// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: sed -n 's|^// PY: ||p' "%s" > "%t.dir/run.py"
// RUN: python3 "%t.dir/run.py" %nanorust-ir "%t.dir" | %FileCheck "%s"
// CHECK: C37_CAS_KEEPALIVE_AND_THROUGHPUT_OK
// PY: import concurrent.futures, hashlib, http.client, http.server, json, os, re, socket, struct, subprocess, sys, threading, time, urllib.parse
// PY:
// PY: bin_dir = os.path.dirname(sys.argv[1])
// PY: work = sys.argv[2]
// PY: nanorust = os.path.join(bin_dir, "nanorust")
// PY:
// PY: class PersistentClient:
// PY:     def __init__(self, port, timeout=15):
// PY:         self.port = port
// PY:         self.timeout = timeout
// PY:         self.conn = None
// PY:         self.connects = 0
// PY:         self.closes = 0
// PY:     def _connect(self):
// PY:         self.conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=self.timeout)
// PY:         self.conn.connect()
// PY:         self.conn.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
// PY:         self.connects += 1
// PY:     def req(self, method, path, body=b"", token=None):
// PY:         headers = {}
// PY:         if token is not None:
// PY:             headers["Authorization"] = f"Bearer {token}"
// PY:         if self.conn is None:
// PY:             self._connect()
// PY:         self.conn.request(method, path, body=body, headers=headers)
// PY:         resp = self.conn.getresponse()
// PY:         data = resp.read()
// PY:         if resp.will_close:
// PY:             self.conn.close()
// PY:             self.conn = None
// PY:             self.closes += 1
// PY:         return resp.status, data
// PY:     def close(self):
// PY:         if self.conn is not None:
// PY:             try:
// PY:                 self.conn.close()
// PY:             except Exception:
// PY:                 pass
// PY:             self.conn = None
// PY:
// PY: def start_server(store_dir, extra_args=(), extra_env=None):
// PY:     env = {k: v for k, v in os.environ.items() if not k.startswith("NANORUST_")}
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
// PY:     return (bytes([kind]) + d1 + d2) if kind == 3 else (bytes([kind]) + d1)
// PY:
// PY: def encode_wants(objs):
// PY:     out = bytearray(b"nrw1")
// PY:     out += struct.pack("<I", len(objs))
// PY:     for obj in objs:
// PY:         out += encode_object(*obj)
// PY:     return bytes(out)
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
// PY: def make_bundle(tag, blob_size=4096):
// PY:     seed = f"c37-cas-payload-{tag}-".encode()
// PY:     blob = (seed * (blob_size // len(seed) + 1))[:blob_size]
// PY:     blob_dig = hashlib.sha256(blob).digest()
// PY:     pre_dig = hashlib.sha256(f"c37-pre-{tag}".encode()).digest()
// PY:     src_dig = hashlib.sha256(f"c37-src-{tag}".encode()).hexdigest()
// PY:     manifest = f"nanorust-manifest v1\nfile {src_dig} src/lib.rs\n".encode()
// PY:     manifest_dig = hashlib.sha256(manifest).digest()
// PY:     act_dig = action_key_bytes(pre_dig, manifest_dig)
// PY:     action = f"nanorust-action v1\nbackend nanorust\noutput {blob_dig.hex()} {len(blob)} - libdemo.rlib\nstdout 0\n\nstderr 0\n\n".encode()
// PY:     return pre_dig, manifest_dig, act_dig, blob_dig, blob, action, manifest
// PY:
// PY: procs = []
// PY: s3_httpd = None
// PY: try:
// PY:     # 1. Default server (NO --workers override): 64 concurrent keep-alive clients with 0 forced closes!
// PY:     srv1_dir = os.path.join(work, "srv1")
// PY:     srv1, port1 = start_server(srv1_dir)
// PY:     procs.append(srv1)
// PY:
// PY:     bundles = [make_bundle(f"warm-{i}", 8192) for i in range(16)]
// PY:     loader = PersistentClient(port1)
// PY:     for pre_dig, manifest_dig, act_dig, blob_dig, blob, action, manifest in bundles:
// PY:         pk = pre_dig.hex()
// PY:         recs = [((0, blob_dig, None), blob), ((1, act_dig, None), action), ((3, pre_dig, manifest_dig), manifest)]
// PY:         st, _ = loader.req("POST", f"/v1/batch/upload/{pk[:2]}/{pk}", encode_records(recs))
// PY:         assert st == 200, st
// PY:     assert loader.connects == 1 and loader.closes == 0, (loader.connects, loader.closes)
// PY:     loader.close()
// PY:
// PY:     # Verify hot-cache serves RAM hit even if backing file is unlinked (proves zero-disk hot path)
// PY:     probe_blob_dig = bundles[0][3].hex()
// PY:     probe_blob_bytes = bundles[0][4]
// PY:     probe_path = os.path.join(srv1_dir, "store", "blobs", probe_blob_dig[:2], probe_blob_dig)
// PY:     assert os.path.isfile(probe_path)
// PY:     os.remove(probe_path)
// PY:     c_hot = PersistentClient(port1)
// PY:     st, body = c_hot.req("GET", f"/v1/blobs/{probe_blob_dig[:2]}/{probe_blob_dig}")
// PY:     assert st == 200 and body == probe_blob_bytes, (st, len(body))
// PY:     c_hot.close()
// PY:     with open(probe_path, "wb") as f:
// PY:         f.write(probe_blob_bytes)
// PY:
// PY:     # 64 concurrent agents holding persistent keep-alive across think time
// PY:     def run_agent(aid):
// PY:         cli = PersistentClient(port1)
// PY:         ops = 0
// PY:         try:
// PY:             for idx, (pre_dig, manifest_dig, act_dig, blob_dig, blob, action, manifest) in enumerate(bundles):
// PY:                 pk = pre_dig.hex()
// PY:                 st, body = cli.req("GET", f"/v1/batch/lookup/{pk[:2]}/{pk}")
// PY:                 assert st == 200
// PY:                 found = decode_records(body)
// PY:                 assert len(found) == 2 and found[0][2] == manifest and found[1][2] == action
// PY:                 ops += 1
// PY:                 st, body = cli.req("POST", f"/v1/batch/fetch/{pk[:2]}/{pk}", encode_wants([(0, blob_dig, None)]))
// PY:                 assert st == 200
// PY:                 fetched = decode_records(body)
// PY:                 assert len(fetched) == 1 and fetched[0][2] == blob
// PY:                 ops += 1
// PY:                 if idx % 4 == 0:
// PY:                     time.sleep(0.002)
// PY:         finally:
// PY:             connects, closes = cli.connects, cli.closes
// PY:             cli.close()
// PY:         return ops, connects, closes
// PY:
// PY:     t0 = time.perf_counter()
// PY:     with concurrent.futures.ThreadPoolExecutor(max_workers=64) as pool:
// PY:         results = list(pool.map(run_agent, range(64)))
// PY:     wall = time.perf_counter() - t0
// PY:     total_ops = sum(r[0] for r in results)
// PY:     total_connects = sum(r[1] for r in results)
// PY:     total_closes = sum(r[2] for r in results)
// PY:     assert total_ops == 64 * 16 * 2, total_ops
// PY:     assert total_connects == 64, f"expected 1 persistent TCP connect per client, got {total_connects}"
// PY:     assert total_closes == 0, f"expected 0 forced server closes, got {total_closes}"
// PY:     assert wall < 5.0, f"64-client swarm took too long: {wall:.2f}s"
// PY:
// PY:     # 2. HTTP/1.1 pipelining over a single persistent TCP socket
// PY:     s = socket.create_connection(("127.0.0.1", port1), timeout=10)
// PY:     s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
// PY:     pipe_blobs = bundles[:8]
// PY:     wire = bytearray()
// PY:     for _, _, _, bdig, _, _, _ in pipe_blobs:
// PY:         bh = bdig.hex()
// PY:         wire += f"GET /v1/blobs/{bh[:2]}/{bh} HTTP/1.1\r\nHost: 127.0.0.1:{port1}\r\nContent-Length: 0\r\n\r\n".encode()
// PY:     s.sendall(wire)
// PY:     rfile = s.makefile("rb")
// PY:     for _, _, _, _, expected_blob, _, _ in pipe_blobs:
// PY:         status_line = rfile.readline().decode()
// PY:         assert status_line.startswith("HTTP/1.1 200 "), status_line
// PY:         clen = 0
// PY:         conn_hdr = ""
// PY:         while True:
// PY:             hline = rfile.readline().decode()
// PY:             if hline == "\r\n":
// PY:                 break
// PY:             k, v = hline.split(":", 1)
// PY:             if k.lower() == "content-length":
// PY:                 clen = int(v.strip())
// PY:             elif k.lower() == "connection":
// PY:                 conn_hdr = v.strip().lower()
// PY:         body = rfile.read(clen)
// PY:         assert body == expected_blob
// PY:         assert conn_hdr == "keep-alive", conn_hdr
// PY:     rfile.close()
// PY:     s.close()
// PY:
// PY:     # 3. Strict hot-cache invalidation on --max-size LRU eviction (evicted blob must 404, never serve stale RAM)
// PY:     srv_evict, port_evict = start_server(os.path.join(work, "srv_evict"), ["--max-size", "8K"])
// PY:     procs.append(srv_evict)
// PY:     c_ev = PersistentClient(port_evict)
// PY:     uploaded = []
// PY:     for i in range(24):
// PY:         b = (f"evict-hot-{i:04d}-".encode() + b"z" * 1024)[:1024]
// PY:         d = hashlib.sha256(b).hexdigest()
// PY:         st, _ = c_ev.req("PUT", f"/v1/blobs/{d[:2]}/{d}", body=b)
// PY:         assert st == 201, (i, st)
// PY:         uploaded.append((d, b))
// PY:     evicted_count = 0
// PY:     for d, b in uploaded:
// PY:         st, body = c_ev.req("GET", f"/v1/blobs/{d[:2]}/{d}")
// PY:         if st == 404:
// PY:             evicted_count += 1
// PY:         else:
// PY:             assert st == 200 and body == b, (st, len(body))
// PY:     assert evicted_count >= 12, f"expected >=12 evicted blobs to 404 (not stale hot-cache hits), got {evicted_count}"
// PY:     last_d, last_b = uploaded[-1]
// PY:     st, body = c_ev.req("GET", f"/v1/blobs/{last_d[:2]}/{last_d}")
// PY:     assert st == 200 and body == last_b
// PY:     c_ev.close()
// PY:
// PY:     # 4. S3 horizontal tiering + write-through hot cache across pods
// PY:     s3_lock = threading.Lock()
// PY:     s3_objects = {}
// PY:     class MockS3(http.server.BaseHTTPRequestHandler):
// PY:         protocol_version = "HTTP/1.1"
// PY:         def log_message(self, fmt, *args):
// PY:             pass
// PY:         def _send(self, st, body=b"", ctype="application/octet-stream"):
// PY:             self.send_response(st)
// PY:             self.send_header("Content-Length", str(len(body)))
// PY:             self.send_header("Content-Type", ctype)
// PY:             self.end_headers()
// PY:             if body and self.command != "HEAD":
// PY:                 self.wfile.write(body)
// PY:         def do_PUT(self):
// PY:             n = int(self.headers.get("Content-Length", "0"))
// PY:             body = self.rfile.read(n) if n else b""
// PY:             key = self.path.split("/", 2)[2]
// PY:             with s3_lock:
// PY:                 s3_objects[key] = body
// PY:             self._send(200)
// PY:         def do_GET(self):
// PY:             parsed = urllib.parse.urlsplit(self.path)
// PY:             if parsed.path == "/cas-c37":
// PY:                 pfx = urllib.parse.parse_qs(parsed.query).get("prefix", [""])[0]
// PY:                 with s3_lock:
// PY:                     matched = sorted(k for k in s3_objects if k.startswith(pfx))
// PY:                 items = "".join(f"<Contents><Key>{k}</Key></Contents>" for k in matched)
// PY:                 xml = f'<?xml version="1.0" encoding="UTF-8"?><ListBucketResult><IsTruncated>false</IsTruncated>{items}</ListBucketResult>'.encode()
// PY:                 self._send(200, xml, "application/xml")
// PY:                 return
// PY:             key = parsed.path.split("/", 2)[2]
// PY:             with s3_lock:
// PY:                 data = s3_objects.get(key)
// PY:             self._send(200, data) if data is not None else self._send(404)
// PY:
// PY:     s3_httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), MockS3)
// PY:     s3_port = s3_httpd.server_address[1]
// PY:     threading.Thread(target=s3_httpd.serve_forever, daemon=True).start()
// PY:     s3_args = ["--s3-endpoint", f"http://127.0.0.1:{s3_port}", "--s3-bucket", "cas-c37"]
// PY:     pod_a, port_a = start_server(os.path.join(work, "pod_a"), s3_args)
// PY:     procs.append(pod_a)
// PY:     pod_b, port_b = start_server(os.path.join(work, "pod_b"), s3_args)
// PY:     procs.append(pod_b)
// PY:     pre_dig, manifest_dig, act_dig, blob_dig, blob, action, manifest = make_bundle("s3-hot", 2048)
// PY:     pk = pre_dig.hex()
// PY:     ca = PersistentClient(port_a)
// PY:     recs = [((0, blob_dig, None), blob), ((1, act_dig, None), action), ((3, pre_dig, manifest_dig), manifest)]
// PY:     st, _ = ca.req("POST", f"/v1/batch/upload/{pk[:2]}/{pk}", encode_records(recs))
// PY:     assert st == 200
// PY:     ca.close()
// PY:     cb = PersistentClient(port_b)
// PY:     st, body = cb.req("GET", f"/v1/batch/lookup/{pk[:2]}/{pk}")
// PY:     assert st == 200 and len(decode_records(body)) == 2
// PY:     st, body = cb.req("POST", f"/v1/batch/fetch/{pk[:2]}/{pk}", encode_wants([(0, blob_dig, None)]))
// PY:     assert st == 200 and decode_records(body)[0][2] == blob
// PY:     cb.close()
// PY:
// PY:     # 5. Parallel nanorust store push via pooled keep-alive Rust Remote client
// PY:     local_dir = os.path.join(work, "local_push")
// PY:     local_store = os.path.join(local_dir, "store")
// PY:     os.makedirs(os.path.join(local_store, "tmp"), exist_ok=True)
// PY:     with open(os.path.join(local_store, "version"), "w") as f:
// PY:         f.write("1\n")
// PY:     push_bundles = [make_bundle(f"push-{i}", 2048) for i in range(24)]
// PY:     for pre_dig, manifest_dig, act_dig, blob_dig, blob, action, manifest in push_bundles:
// PY:         bh = blob_dig.hex(); ah = act_dig.hex(); pk = pre_dig.hex(); mh = manifest_dig.hex()
// PY:         for sub, data in [
// PY:             (os.path.join("blobs", bh[:2], bh), blob),
// PY:             (os.path.join("actions", ah[:2], ah), action),
// PY:             (os.path.join("manifests", pk[:2], pk, mh), manifest),
// PY:         ]:
// PY:             full = os.path.join(local_store, sub)
// PY:             os.makedirs(os.path.dirname(full), exist_ok=True)
// PY:             with open(full, "wb") as f:
// PY:                 f.write(data)
// PY:     push_env = {k: v for k, v in os.environ.items() if not k.startswith("NANORUST_")}
// PY:     push_env["NANORUST_HOME"] = os.path.join(local_dir, "home")
// PY:     push_env["NANORUST_STORE"] = local_store
// PY:     push_env["NANORUST_REMOTE"] = f"http://127.0.0.1:{port1}"
// PY:     push_res = subprocess.run([nanorust, "store", "push"], env=push_env, capture_output=True, text=True, check=True)
// PY:     assert "24 sent, 0 already there, 0 failed" in push_res.stdout, push_res.stdout
// PY:     c_verify = PersistentClient(port1)
// PY:     for pre_dig, manifest_dig, act_dig, blob_dig, blob, action, manifest in push_bundles:
// PY:         bh = blob_dig.hex()
// PY:         st, body = c_verify.req("GET", f"/v1/blobs/{bh[:2]}/{bh}")
// PY:         assert st == 200 and body == blob
// PY:     c_verify.close()
// PY:
// PY:     print("C37_CAS_KEEPALIVE_AND_THROUGHPUT_OK")
// PY: finally:
// PY:     for p in procs:
// PY:         stop_server(p)
// PY:     if s3_httpd is not None:
// PY:         s3_httpd.shutdown()
