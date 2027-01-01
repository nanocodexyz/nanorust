// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: sed -n 's|^// PY: ||p' "%s" > "%t.dir/run.py"
// RUN: python3 "%t.dir/run.py" %nanorust-ir "%t.dir" | %FileCheck "%s"
// CHECK: C57_S8_SHARDC_THIN_DELTA_WAN_OK
// PY: import hashlib, http.client, json, os, re, shutil, stat, struct, subprocess, sys
// PY:
// PY: bin_dir = os.path.dirname(sys.argv[1])
// PY: work = sys.argv[2]
// PY: nanorust = os.path.join(bin_dir, "nanorust")
// PY:
// PY: def make_env(store_dir, remote=None):
// PY:     env = os.environ.copy()
// PY:     for k in (
// PY:         "NANORUST_REMOTE",
// PY:         "NANORUST_REMOTE_TOKEN",
// PY:         "NANORUST_REMOTE_TOKEN_FILE",
// PY:         "NANORUST_WRITE_TOKENS",
// PY:         "NANORUST_READ_TOKENS",
// PY:         "NANORUST_S3_ENDPOINT",
// PY:         "NANORUST_S3_BUCKET",
// PY:     ):
// PY:         env.pop(k, None)
// PY:     env["NANORUST_HOME"] = os.path.join(store_dir, "home")
// PY:     env["NANORUST_STORE"] = os.path.join(store_dir, "store")
// PY:     if remote is not None:
// PY:         env["NANORUST_REMOTE"] = remote
// PY:     return env
// PY:
// PY: def run_nr(args, env, check=True):
// PY:     res = subprocess.run([nanorust, *args], env=env, capture_output=True, text=True)
// PY:     if check and res.returncode != 0:
// PY:         raise AssertionError(f"command {args} failed ({res.returncode}): stdout={res.stdout!r} stderr={res.stderr!r}")
// PY:     return res
// PY:
// PY: def start_server(store_dir, extra_args=()):
// PY:     env = make_env(store_dir)
// PY:     proc = subprocess.Popen(
// PY:         [nanorust, "store", "serve", "--listen", "127.0.0.1:0", *extra_args],
// PY:         stdout=subprocess.PIPE,
// PY:         stderr=subprocess.PIPE,
// PY:         text=True,
// PY:         env=env,
// PY:     )
// PY:     line = proc.stdout.readline()
// PY:     m = re.search(r"http://127\.0\.0\.1:(\d+)", line)
// PY:     assert m, f"server failed to bind: stdout={line!r} stderr={proc.stderr.read()!r}"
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
// PY: def http_req(port, method, path, body=b""):
// PY:     conn = http.client.HTTPConnection("127.0.0.1", port, timeout=15)
// PY:     try:
// PY:         conn.request(method, path, body=body)
// PY:         resp = conn.getresponse()
// PY:         data = resp.read()
// PY:         return resp.status, data
// PY:     finally:
// PY:         conn.close()
// PY:
// PY: def sha_field(h, tag, data):
// PY:     tb = tag.encode()
// PY:     h.update(struct.pack("<Q", len(tb)))
// PY:     h.update(tb)
// PY:     h.update(struct.pack("<Q", len(data)))
// PY:     h.update(data)
// PY:
// PY: def action_key_hex(pre_hex, manifest_hex):
// PY:     h = hashlib.sha256()
// PY:     sha_field(h, "schema", b"nanorust-store-v1")
// PY:     sha_field(h, "pre-key", bytes.fromhex(pre_hex))
// PY:     sha_field(h, "manifest", bytes.fromhex(manifest_hex))
// PY:     return h.hexdigest()
// PY:
// PY: # 1. NRSTUB01 pointer stub write -> inspect -> corrupt check -> atomic mtime-preserving hydrate
// PY: store1 = os.path.join(work, "store1")
// PY: env1 = make_env(store1)
// PY: real_obj = os.path.join(work, "orig.nrx")
// PY: real_bytes = (b"NANORUST_ARTIFACT_BLOCK_" * 5000) + bytes(range(256)) * 64
// PY: real_digest = hashlib.sha256(real_bytes).hexdigest()
// PY: with open(real_obj, "wb") as f:
// PY:     f.write(real_bytes)
// PY:
// PY: stub_obj = os.path.join(work, "target", "deps", "libdemo.nrx")
// PY: os.makedirs(os.path.dirname(stub_obj), exist_ok=True)
// PY: out = json.loads(run_nr(["stub", "write", stub_obj, "--from", real_obj, "--mode", "pointer", "--kind", "nrx"], env1).stdout)
// PY: assert out["digest"] == real_digest and out["size_bytes"] == len(real_bytes)
// PY:
// PY: with open(stub_obj, "rb") as f:
// PY:     stub_raw = f.read()
// PY: assert len(stub_raw) == 108, f"expected 108-byte NRSTUB01 stub, got {len(stub_raw)}"
// PY: assert stub_raw[:8] == b"NRSTUB01"
// PY: assert stub_raw[16:48] == bytes.fromhex(real_digest)
// PY: assert struct.unpack("<Q", stub_raw[48:56])[0] == len(real_bytes)
// PY:
// PY: target_mtime_ns = 1_700_000_000_123_456_000
// PY: os.utime(stub_obj, ns=(target_mtime_ns, target_mtime_ns))
// PY:
// PY: inspected = json.loads(run_nr(["stub", "inspect", stub_obj], env1).stdout)
// PY: assert inspected["is_stub"] is True
// PY: assert inspected["stub_kind"] == "NRSTUB01"
// PY: assert inspected["digest"] == real_digest
// PY: assert inspected["size_bytes"] == len(real_bytes)
// PY: assert inspected["artifact_kind"] == "nrx"
// PY:
// PY: # Corrupt checksum must reject stub detection
// PY: corrupt_stub = os.path.join(work, "corrupt.nrx")
// PY: bad = bytearray(stub_raw)
// PY: bad[-1] ^= 0xFF
// PY: with open(corrupt_stub, "wb") as f:
// PY:     f.write(bad)
// PY: bad_inspected = json.loads(run_nr(["stub", "inspect", corrupt_stub], env1).stdout)
// PY: assert bad_inspected["is_stub"] is False
// PY:
// PY: # Overlay hydration keeps original stub intact
// PY: overlay_dst = os.path.join(work, "overlay", "libdemo.nrx")
// PY: run_nr(["hydrate", "--overlay", overlay_dst, stub_obj], env1)
// PY: assert open(overlay_dst, "rb").read() == real_bytes
// PY: assert len(open(stub_obj, "rb").read()) == 108
// PY:
// PY: # In-place atomic hydration preserves exact mtime and matches byte-for-byte
// PY: hyd = run_nr(["hydrate", stub_obj], env1).stdout.strip()
// PY: assert hyd == "hydrated 1", hyd
// PY: assert open(stub_obj, "rb").read() == real_bytes
// PY: assert os.stat(stub_obj).st_mtime_ns == target_mtime_ns
// PY: post_inspected = json.loads(run_nr(["stub", "inspect", stub_obj], env1).stdout)
// PY: assert post_inspected["is_stub"] is False and post_inspected["digest"] == real_digest
// PY:
// PY: # 2. NRXSTUB1 self-hydrating executable stub -> execute directly -> hydrates in-place & runs!
// PY: stub_bin_dir = os.path.join(work, "stub-bin")
// PY: link_path = run_nr(["stub", "symlink", stub_bin_dir], env1).stdout.strip()
// PY: assert os.path.basename(link_path) == "nanorust-exec-stub"
// PY: assert os.path.islink(link_path)
// PY:
// PY: real_script = os.path.join(work, "real_tool.sh")
// PY: script_bytes = b"#!/bin/sh\necho \"NRX_EXEC_OK:$*\"\nexit 42\n"
// PY: script_digest = hashlib.sha256(script_bytes).hexdigest()
// PY: with open(real_script, "wb") as f:
// PY:     f.write(script_bytes)
// PY: os.chmod(real_script, 0o755)
// PY:
// PY: exec_stub_path = os.path.join(work, "target", "release", "demo_tool")
// PY: os.makedirs(os.path.dirname(exec_stub_path), exist_ok=True)
// PY: run_nr(["stub", "write", exec_stub_path, "--from", real_script, "--mode", "exec", "--stub-bin", link_path], env1)
// PY: exec_stub_raw = open(exec_stub_path, "rb").read()
// PY: assert exec_stub_raw.startswith(f"#!{link_path}\n# NRXSTUB1\n".encode())
// PY: assert b"http://" not in exec_stub_raw and b"token" not in exec_stub_raw
// PY: exec_mtime_ns = 1_710_000_000_654_321_000
// PY: os.utime(exec_stub_path, ns=(exec_mtime_ns, exec_mtime_ns))
// PY:
// PY: exec_insp = json.loads(run_nr(["stub", "inspect", exec_stub_path], env1).stdout)
// PY: assert exec_insp["is_stub"] is True and exec_insp["stub_kind"] == "NRXSTUB1" and exec_insp["digest"] == script_digest
// PY:
// PY: run1 = subprocess.run([exec_stub_path, "alpha", "beta"], env=env1, capture_output=True, text=True)
// PY: assert run1.returncode == 42, f"expected exit 42, got {run1.returncode} stderr={run1.stderr!r}"
// PY: assert run1.stdout == "NRX_EXEC_OK:alpha beta\n", run1.stdout
// PY: assert open(exec_stub_path, "rb").read() == script_bytes
// PY: assert os.stat(exec_stub_path).st_mtime_ns == exec_mtime_ns
// PY: assert (os.stat(exec_stub_path).st_mode & stat.S_IXUSR) != 0
// PY:
// PY: run2 = subprocess.run([exec_stub_path, "gamma"], env=env1, capture_output=True, text=True)
// PY: assert run2.returncode == 42 and run2.stdout == "NRX_EXEC_OK:gamma\n"
// PY:
// PY: # Also verify NRXSTUB1 with a real ELF binary (nanorust itself!)
// PY: elf_stub = os.path.join(work, "target", "release", "thin_nr")
// PY: run_nr(["stub", "write", elf_stub, "--from", nanorust, "--mode", "exec", "--stub-bin", link_path], env1)
// PY: elf_run = subprocess.run([elf_stub, "--version"], env=env1, capture_output=True, text=True)
// PY: assert elf_run.returncode == 0 and elf_run.stdout.startswith("nanorust "), elf_run
// PY: assert open(elf_stub, "rb").read() == open(nanorust, "rb").read()
// PY:
// PY: # 3. NRBD0001 striped parallel binary delta on multi-MB ELF binary + parallel pread hashing
// PY: base_bin = open(nanorust, "rb").read(8 * 1024 * 1024)
// PY: assert len(base_bin) >= 2 * 1024 * 1024, f"expected multi-MB binary, got {len(base_bin)}"
// PY: mid = len(base_bin) // 2
// PY: target_buf = bytearray(base_bin[:mid]) + b"\x90" * 192 + bytearray(base_bin[mid:])
// PY: for k in range(12):
// PY:     pos = mid + 1024 + k * 4096
// PY:     if pos + 4 < len(target_buf):
// PY:         target_buf[pos:pos + 4] = struct.pack("<I", 0x12345600 + k)
// PY: base_path = os.path.join(work, "base.bin")
// PY: target_path = os.path.join(work, "target.bin")
// PY: delta_t1 = os.path.join(work, "delta_t1.nrbd")
// PY: delta_t4 = os.path.join(work, "delta_t4.nrbd")
// PY: recon_path = os.path.join(work, "recon.bin")
// PY: open(base_path, "wb").write(base_bin)
// PY: open(target_path, "wb").write(target_buf)
// PY:
// PY: enc1 = json.loads(run_nr(["delta", "encode", base_path, target_path, delta_t1, "--stripe-bytes", "524288", "--overlap-bytes", "524288", "--threads", "1"], env1).stdout)
// PY: enc4 = json.loads(run_nr(["delta", "encode", base_path, target_path, delta_t4, "--stripe-bytes", "524288", "--overlap-bytes", "524288", "--threads", "4"], env1).stdout)
// PY: assert open(delta_t1, "rb").read() == open(delta_t4, "rb").read(), "T=1 != T=4 delta determinism violated"
// PY: assert enc4["delta_size"] * 10 < enc4["target_size"], f"expected >90% delta reduction: delta={enc4['delta_size']} target={enc4['target_size']}"
// PY: assert enc4["identical_stripes"] >= 1, enc4
// PY:
// PY: dec = json.loads(run_nr(["delta", "decode", base_path, delta_t4, recon_path, "--threads", "4"], env1).stdout)
// PY: assert open(recon_path, "rb").read() == bytes(target_buf)
// PY: assert dec["target_digest"] == hashlib.sha256(target_buf).hexdigest()
// PY:
// PY: # Verify wrong base is rejected on decode
// PY: bad_dec = run_nr(["delta", "decode", target_path, delta_t4, os.path.join(work, "bad_recon.bin")], env1, check=False)
// PY: assert bad_dec.returncode != 0
// PY:
// PY: # Parallel pread SHA-256 & striped Merkle verification
// PY: h1 = json.loads(run_nr(["hash", base_path, "--threads", "1"], env1).stdout)
// PY: h4 = json.loads(run_nr(["hash", base_path, "--threads", "4"], env1).stdout)
// PY: expected_base_sha = hashlib.sha256(base_bin).hexdigest()
// PY: assert h1["digest"] == expected_base_sha and h4["digest"] == expected_base_sha
// PY: m1 = json.loads(run_nr(["hash", base_path, "--striped", "524288", "--threads", "1"], env1).stdout)
// PY: m4 = json.loads(run_nr(["hash", base_path, "--striped", "524288", "--threads", "4"], env1).stdout)
// PY: assert m1["merkle_root"] == m4["merkle_root"] and m4["stripes"] >= 4
// PY:
// PY: # 4. Live nanorust store serve: durable cache_epoch, 1-RTT PrepareAction, VerifyAndPin, Purge, ShardSelect
// PY: srv_dir = os.path.join(work, "srv")
// PY: proc, port = start_server(srv_dir)
// PY: try:
// PY:     st, raw = http_req(port, "GET", "/v1/status")
// PY:     assert st == 200, (st, raw)
// PY:     status1 = json.loads(raw)
// PY:     epoch1 = status1["cache_epoch"]
// PY:     assert epoch1.startswith("ep-"), epoch1
// PY:     assert status1["namespace"] == "default"
// PY: finally:
// PY:     stop_server(proc)
// PY:
// PY: # Restart server and confirm durable cache_epoch persists
// PY: proc, port = start_server(srv_dir)
// PY: try:
// PY:     st, raw = http_req(port, "GET", "/v1/status")
// PY:     assert st == 200
// PY:     assert json.loads(raw)["cache_epoch"] == epoch1, "cache_epoch was not durable across restart"
// PY:
// PY:     blob1 = b"cached-input-blob-1" * 100
// PY:     blob2 = b"cached-input-blob-2" * 100
// PY:     b1_hex = hashlib.sha256(blob1).hexdigest()
// PY:     b2_hex = hashlib.sha256(blob2).hexdigest()
// PY:     b_missing = hashlib.sha256(b"never-uploaded-blob").hexdigest()
// PY:
// PY:     st, _ = http_req(port, "PUT", f"/v1/blobs/{b1_hex[:2]}/{b1_hex}", blob1)
// PY:     assert st in (200, 201), st
// PY:
// PY:     pre_hex = hashlib.sha256(b"s8-prepare-pre-key").hexdigest()
// PY:     prep_miss_req = json.dumps({
// PY:         "session_id": "sess-s8-1",
// PY:         "namespace": "default",
// PY:         "known_cache_epoch": epoch1,
// PY:         "input_blobs": [b1_hex, b2_hex],
// PY:         "pin_ttl_ms": 60000,
// PY:     }).encode()
// PY:     st, raw = http_req(port, "POST", f"/v1/batch/prepare/{pre_hex[:2]}/{pre_hex}", prep_miss_req)
// PY:     assert st == 200, (st, raw)
// PY:     pm = json.loads(raw)
// PY:     assert pm["hit"] is False
// PY:     assert pm["probed_inputs"] is True
// PY:     assert pm["missing_blobs"] == [b2_hex]
// PY:     assert pm["pinned_count"] == 1
// PY:     assert pm["lease_created"] is True
// PY:     assert pm["epoch_mismatch"] is False
// PY:     assert pm["cache_epoch"] == epoch1
// PY:
// PY:     # Now upload b2, manifest, and action for pre_hex
// PY:     st, _ = http_req(port, "PUT", f"/v1/blobs/{b2_hex[:2]}/{b2_hex}", blob2)
// PY:     assert st in (200, 201), st
// PY:     manifest_body = f"nanorust-manifest v1\nfile {b1_hex} src/lib.rs\n".encode()
// PY:     manifest_hex = hashlib.sha256(manifest_body).hexdigest()
// PY:     act_hex = action_key_hex(pre_hex, manifest_hex)
// PY:     action_body = (
// PY:         f"nanorust-action v1\nbackend nanorust\noutput {b1_hex} {len(blob1)} - libdemo.o\n"
// PY:         f"stdout 0\n\nstderr 0\n\n"
// PY:     ).encode()
// PY:     st, raw = http_req(port, "PUT", f"/v1/actions/{act_hex[:2]}/{act_hex}", action_body)
// PY:     assert st in (200, 201), (st, raw)
// PY:     st, raw = http_req(port, "PUT", f"/v1/manifests/{pre_hex[:2]}/{pre_hex}/{manifest_hex}", manifest_body)
// PY:     assert st in (200, 201), (st, raw)
// PY:
// PY:     # PrepareAction AC HIT must short-circuit without probing input_blobs!
// PY:     prep_hit_req = json.dumps({
// PY:         "session_id": "sess-s8-1",
// PY:         "namespace": "default",
// PY:         "known_cache_epoch": epoch1,
// PY:         "input_blobs": [b_missing],
// PY:         "pin_ttl_ms": 60000,
// PY:     }).encode()
// PY:     st, raw = http_req(port, "POST", f"/v1/batch/prepare/{pre_hex[:2]}/{pre_hex}", prep_hit_req)
// PY:     assert st == 200, (st, raw)
// PY:     ph = json.loads(raw)
// PY:     assert ph["hit"] is True
// PY:     assert ph["probed_inputs"] is False
// PY:     assert ph["missing_blobs"] == []
// PY:     assert ph["matched_action_key"] == act_hex
// PY:     assert bytes.fromhex(ph["action_hex"]) == action_body
// PY:     assert ph["pinned_count"] == 1
// PY:     assert ph["lease_created"] is False
// PY:
// PY:     # Also verify Rust Mirror::prepare_action via CLI
// PY:     wan_env = make_env(os.path.join(work, "wan_cli"), remote=f"http://127.0.0.1:{port}")
// PY:     wan_prep = json.loads(run_nr(["wan", "prepare", pre_hex, prep_hit_req.decode()], wan_env).stdout)
// PY:     assert wan_prep["hit"] is True and wan_prep["matched_action_key"] == act_hex
// PY:
// PY:     # VerifyAndPin: pin present digests + report missing + reject >4096
// PY:     vp_req = json.dumps({
// PY:         "session_id": "sess-s8-vp",
// PY:         "namespace": "default",
// PY:         "known_cache_epoch": epoch1,
// PY:         "digests": [b1_hex, b2_hex, b_missing],
// PY:         "pin_ttl_ms": 60000,
// PY:     }).encode()
// PY:     st, raw = http_req(port, "POST", "/v1/verify-and-pin", vp_req)
// PY:     assert st == 200, (st, raw)
// PY:     vp = json.loads(raw)
// PY:     assert vp["epoch_mismatch"] is False
// PY:     assert vp["cache_epoch"] == epoch1
// PY:     assert vp["pinned_count"] == 2
// PY:     assert vp["missing_digests"] == [b_missing]
// PY:     assert vp["lease_created"] is True
// PY:
// PY:     # Reject >4096 digests
// PY:     too_many = json.dumps({
// PY:         "session_id": "sess-too-many",
// PY:         "digests": [b1_hex] * 4097,
// PY:     }).encode()
// PY:     st, _ = http_req(port, "POST", "/v1/verify-and-pin", too_many)
// PY:     assert st == 400, f"expected 400 for >4096 digests, got {st}"
// PY:
// PY:     # Purge rotates durable cache_epoch -> VerifyAndPin reports epoch_mismatch!
// PY:     st, raw = http_req(port, "POST", "/v1/purge", json.dumps({"namespace": "default"}).encode())
// PY:     assert st == 200, (st, raw)
// PY:     purged = json.loads(raw)
// PY:     epoch2 = purged["cache_epoch"]
// PY:     assert epoch2 != epoch1 and purged["previous_epoch"] == epoch1
// PY:
// PY:     st, raw = http_req(port, "POST", "/v1/verify-and-pin", vp_req)
// PY:     assert st == 200, (st, raw)
// PY:     vp2 = json.loads(raw)
// PY:     assert vp2["epoch_mismatch"] is True
// PY:     assert vp2["cache_epoch"] == epoch2
// PY:     assert vp2["pinned_count"] == 0
// PY:
// PY:     # Verify Rust Mirror::verify_and_pin & remote stub hydration via CLI
// PY:     wan_vp = json.loads(run_nr(["wan", "verify-pin", vp_req.decode()], wan_env).stdout)
// PY:     assert wan_vp["epoch_mismatch"] is True and wan_vp["cache_epoch"] == epoch2
// PY:
// PY:     remote_stub = os.path.join(work, "remote_hydrated.o")
// PY:     run_nr(["stub", "write", remote_stub, "--digest", b1_hex, "--size", str(len(blob1)), "--mode", "pointer"], wan_env)
// PY:     run_nr(["hydrate", remote_stub], wan_env)
// PY:     assert open(remote_stub, "rb").read() == blob1
// PY:
// PY:     # Speed- & RTT-weighted shard selection
// PY:     sel1_req = json.dumps({
// PY:         "estimated_work_ms": 2000,
// PY:         "affinity_key": b1_hex,
// PY:         "workers": [
// PY:             {"id": "w-slow-wan", "speed_score": 800, "rtt_ms": 80, "active_jobs": 0, "max_slots": 8, "healthy": True},
// PY:             {"id": "w-fast-lan", "speed_score": 2000, "rtt_ms": 5, "active_jobs": 0, "max_slots": 8, "healthy": True},
// PY:             {"id": "w-dead-super", "speed_score": 9000, "rtt_ms": 1, "active_jobs": 0, "max_slots": 16, "healthy": False},
// PY:         ],
// PY:     }).encode()
// PY:     st, raw = http_req(port, "POST", "/v1/shard/select", sel1_req)
// PY:     assert st == 200, (st, raw)
// PY:     sel1 = json.loads(raw)
// PY:     assert sel1["selected"] == "w-fast-lan", sel1
// PY:     assert sel1["cas_owner"] in ("w-slow-wan", "w-fast-lan", "w-dead-super")
// PY:     assert all(w["id"] != "w-dead-super" for w in sel1["ranked"])
// PY:
// PY:     # Saturated fast worker yields to lightly loaded medium worker
// PY:     sel2_req = json.dumps({
// PY:         "estimated_work_ms": 2000,
// PY:         "affinity_key": b1_hex,
// PY:         "workers": [
// PY:             {"id": "w-fast-saturated", "speed_score": 2000, "rtt_ms": 5, "active_jobs": 24, "max_slots": 8, "healthy": True},
// PY:             {"id": "w-med-idle", "speed_score": 1400, "rtt_ms": 10, "active_jobs": 0, "max_slots": 8, "healthy": True},
// PY:         ],
// PY:     }).encode()
// PY:     st, raw = http_req(port, "POST", "/v1/shard/select", sel2_req)
// PY:     assert st == 200, (st, raw)
// PY:     sel2 = json.loads(raw)
// PY:     assert sel2["selected"] == "w-med-idle", sel2
// PY: finally:
// PY:     stop_server(proc)
// PY:
// PY: print("C57_S8_SHARDC_THIN_DELTA_WAN_OK")
