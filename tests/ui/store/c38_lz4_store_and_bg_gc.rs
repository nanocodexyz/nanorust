// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: sed -n 's|^// PY: ||p' "%s" > "%t.dir/run.py"
// RUN: python3 "%t.dir/run.py" %nanorust %backend "%t.dir" | %FileCheck "%s"
// CHECK: C38_LZ4_STORE_AND_BG_GC_OK
// PY: import hashlib, http.client, os, re, shutil, socket, struct, subprocess, sys, time
// PY:
// PY: nanorust = sys.argv[1]
// PY: backend_flag = sys.argv[2]
// PY: backend_so = backend_flag.split("=", 1)[1] if "=" in backend_flag else backend_flag
// PY: work = sys.argv[3]
// PY:
// PY: def base_env(home_dir, store_dir, extra=None):
// PY:     env = {k: v for k, v in os.environ.items() if not k.startswith("NANORUST_")}
// PY:     env["NANORUST_HOME"] = home_dir
// PY:     env["NANORUST_STORE"] = store_dir
// PY:     env["NANORUST_BACKEND"] = backend_so
// PY:     env["NANORUST_BACKEND_BY_PATH"] = "1"
// PY:     if extra:
// PY:         env.update(extra)
// PY:     return env
// PY:
// PY: def dir_bytes(path):
// PY:     total = 0
// PY:     if not os.path.isdir(path):
// PY:         return 0
// PY:     for root, _, files in os.walk(path):
// PY:         for name in files:
// PY:             fp = os.path.join(root, name)
// PY:             if os.path.isfile(fp):
// PY:                 total += os.path.getsize(fp)
// PY:     return total
// PY:
// PY: def start_server(base_dir, extra_args=(), extra_env=None):
// PY:     env = base_env(os.path.join(base_dir, "home"), os.path.join(base_dir, "store"), extra_env)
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
// PY:     return proc, int(m.group(1)), env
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
// PY:     conn.request(method, path, body=body)
// PY:     resp = conn.getresponse()
// PY:     data = resp.read()
// PY:     conn.close()
// PY:     return resp.status, data
// PY:
// PY: def make_incompressible(size, seed_tag):
// PY:     out = bytearray()
// PY:     counter = 0
// PY:     while len(out) < size:
// PY:         out.extend(hashlib.sha256(f"{seed_tag}:{counter}".encode()).digest())
// PY:         counter += 1
// PY:     return bytes(out[:size])
// PY:
// PY: procs = []
// PY: try:
// PY:     # (a) LZ4 roundtrip + incompressible bypass + corrupt-input rejection + backward compat
// PY:     srv1_dir = os.path.join(work, "srv_lz4")
// PY:     srv1, port1, env1 = start_server(srv1_dir)
// PY:     procs.append(srv1)
// PY:     store1 = env1["NANORUST_STORE"]
// PY:
// PY:     comp_blob = (b"\x7fELF" + b"\x00" * 60 + b"nanorust_symbol_table_entry_" * 8) * 128
// PY:     comp_dig = hashlib.sha256(comp_blob).hexdigest()
// PY:     st, _ = http_req(port1, "PUT", f"/v1/blobs/{comp_dig[:2]}/{comp_dig}", comp_blob)
// PY:     assert st == 201, st
// PY:     on_disk = open(os.path.join(store1, "blobs", comp_dig[:2], comp_dig), "rb").read()
// PY:     assert on_disk[:4] == b"NRLZ", f"expected NRLZ frame, got {on_disk[:8]!r}"
// PY:     assert len(on_disk) < len(comp_blob) // 2, (len(on_disk), len(comp_blob))
// PY:     st, got = http_req(port1, "GET", f"/v1/blobs/{comp_dig[:2]}/{comp_dig}")
// PY:     assert st == 200 and got == comp_blob, (st, len(got))
// PY:
// PY:     small_blob = b"small-blob-under-256-bytes" * 4
// PY:     assert len(small_blob) < 256
// PY:     small_dig = hashlib.sha256(small_blob).hexdigest()
// PY:     st, _ = http_req(port1, "PUT", f"/v1/blobs/{small_dig[:2]}/{small_dig}", small_blob)
// PY:     assert st == 201, st
// PY:     small_disk = open(os.path.join(store1, "blobs", small_dig[:2], small_dig), "rb").read()
// PY:     assert small_disk == small_blob, "small blob should bypass LZ4"
// PY:     st, got = http_req(port1, "GET", f"/v1/blobs/{small_dig[:2]}/{small_dig}")
// PY:     assert st == 200 and got == small_blob
// PY:
// PY:     incomp_blob = make_incompressible(8192, "incomp-a")
// PY:     incomp_dig = hashlib.sha256(incomp_blob).hexdigest()
// PY:     st, _ = http_req(port1, "PUT", f"/v1/blobs/{incomp_dig[:2]}/{incomp_dig}", incomp_blob)
// PY:     assert st == 201, st
// PY:     incomp_disk = open(os.path.join(store1, "blobs", incomp_dig[:2], incomp_dig), "rb").read()
// PY:     assert incomp_disk == incomp_blob and incomp_disk[:4] != b"NRLZ", "incompressible blob should bypass LZ4"
// PY:     st, got = http_req(port1, "GET", f"/v1/blobs/{incomp_dig[:2]}/{incomp_dig}")
// PY:     assert st == 200 and got == incomp_blob
// PY:
// PY:     magic_blob = b"NRLZ-literal-prefix-payload" * 2
// PY:     magic_dig = hashlib.sha256(magic_blob).hexdigest()
// PY:     st, _ = http_req(port1, "PUT", f"/v1/blobs/{magic_dig[:2]}/{magic_dig}", magic_blob)
// PY:     assert st == 201, st
// PY:     st, got = http_req(port1, "GET", f"/v1/blobs/{magic_dig[:2]}/{magic_dig}")
// PY:     assert st == 200 and got == magic_blob
// PY:
// PY:     # Backward-compat: raw uncompressed blob placed directly on disk
// PY:     legacy_blob = b"legacy-uncompressed-blob-content-" * 32
// PY:     legacy_dig = hashlib.sha256(legacy_blob).hexdigest()
// PY:     legacy_path = os.path.join(store1, "blobs", legacy_dig[:2], legacy_dig)
// PY:     os.makedirs(os.path.dirname(legacy_path), exist_ok=True)
// PY:     open(legacy_path, "wb").write(legacy_blob)
// PY:     st, got = http_req(port1, "GET", f"/v1/blobs/{legacy_dig[:2]}/{legacy_dig}")
// PY:     assert st == 200 and got == legacy_blob
// PY:
// PY:     # store verify succeeds on mixed compressed + raw store
// PY:     v_ok = subprocess.run([nanorust, "store", "verify"], env=env1, capture_output=True, text=True)
// PY:     assert v_ok.returncode == 0 and "0 problems" in v_ok.stdout, (v_ok.returncode, v_ok.stdout, v_ok.stderr)
// PY:
// PY:     # Corrupt LZ4 frames must be rejected cleanly by store verify and serve GET (never panic)
// PY:     stop_server(srv1)
// PY:     procs.remove(srv1)
// PY:     comp_path = os.path.join(store1, "blobs", comp_dig[:2], comp_dig)
// PY:     os.chmod(comp_path, 0o644)
// PY:     bad_frame = bytearray(on_disk)
// PY:     bad_frame[4:12] = struct.pack("<Q", len(comp_blob) + 17)
// PY:     open(comp_path, "wb").write(bad_frame)
// PY:     v_bad = subprocess.run([nanorust, "store", "verify"], env=env1, capture_output=True, text=True)
// PY:     assert v_bad.returncode == 1 and "1 problems" in v_bad.stdout, (v_bad.returncode, v_bad.stdout, v_bad.stderr)
// PY:
// PY:     srv1b, port1b, _ = start_server(srv1_dir)
// PY:     procs.append(srv1b)
// PY:     st, _ = http_req(port1b, "GET", f"/v1/blobs/{comp_dig[:2]}/{comp_dig}")
// PY:     assert st == 404, f"corrupt LZ4 blob must be rejected, got HTTP {st}"
// PY:     stop_server(srv1b)
// PY:     procs.remove(srv1b)
// PY:
// PY:     # NANORUST_STORE_COMPRESS=0 disables compression
// PY:     srv0_dir = os.path.join(work, "srv_raw")
// PY:     srv0, port0, env0 = start_server(srv0_dir, extra_env={"NANORUST_STORE_COMPRESS": "0"})
// PY:     procs.append(srv0)
// PY:     st, _ = http_req(port0, "PUT", f"/v1/blobs/{comp_dig[:2]}/{comp_dig}", comp_blob)
// PY:     assert st == 201, st
// PY:     raw_disk = open(os.path.join(env0["NANORUST_STORE"], "blobs", comp_dig[:2], comp_dig), "rb").read()
// PY:     assert raw_disk == comp_blob and raw_disk[:4] != b"NRLZ"
// PY:     stop_server(srv0)
// PY:     procs.remove(srv0)
// PY:
// PY:     # (b) Disk size savings on real compiler artifacts (.rlib/.rmeta/.o) comparing COMPRESS=0 vs 1
// PY:     crate_dir = os.path.join(work, "demo_crate")
// PY:     os.makedirs(os.path.join(crate_dir, "src"), exist_ok=True)
// PY:     open(os.path.join(crate_dir, "Cargo.toml"), "w").write(
// PY:         '[package]\nname = "c38_demo"\nversion = "0.1.0"\nedition = "2024"\n'
// PY:     )
// PY:     lib_lines = ["#[derive(Clone, Debug, PartialEq, Eq)] pub enum Op { Add(i64), Sub(i64), Mul(i64), Xor(i64) }"]
// PY:     for i in range(40):
// PY:         lib_lines.append(
// PY:             f"#[inline(never)] pub fn calc_{i}(x: i64, op: &Op) -> i64 {{ match *op {{ Op::Add(v) => x.wrapping_add(v + {i}), Op::Sub(v) => x.wrapping_sub(v + {i}), Op::Mul(v) => x.wrapping_mul(v | 1), Op::Xor(v) => x ^ (v + {i}) }} }}"
// PY:         )
// PY:     lib_lines.append(
// PY:         "pub fn run_all(seed: i64) -> i64 { let mut acc = seed; " +
// PY:         " ".join(f"acc = calc_{i}(acc, &Op::Add({i + 1}));" for i in range(40)) +
// PY:         " acc }"
// PY:     )
// PY:     open(os.path.join(crate_dir, "src", "lib.rs"), "w").write("\n".join(lib_lines) + "\n")
// PY:     open(os.path.join(crate_dir, "src", "main.rs"), "w").write(
// PY:         'fn main() { println!("RES={}", c38_demo::run_all(7)); }\n'
// PY:     )
// PY:
// PY:     store_raw = os.path.join(work, "real_store_raw")
// PY:     store_lz4 = os.path.join(work, "real_store_lz4")
// PY:     env_raw = base_env(os.path.join(work, "h_raw"), store_raw, {"NANORUST_STORE_COMPRESS": "0", "NANORUST_BG_GC": "0", "CARGO_INCREMENTAL": "1"})
// PY:     env_lz4 = base_env(os.path.join(work, "h_lz4"), store_lz4, {"NANORUST_STORE_COMPRESS": "1", "NANORUST_BG_GC": "0", "CARGO_INCREMENTAL": "1"})
// PY:
// PY:     t_raw = os.path.join(work, "target_raw")
// PY:     b_raw = subprocess.run([nanorust, "build", "--target-dir", t_raw], cwd=crate_dir, env=env_raw, capture_output=True, text=True)
// PY:     assert b_raw.returncode == 0, (b_raw.stdout, b_raw.stderr)
// PY:
// PY:     t_lz4 = os.path.join(work, "target_lz4")
// PY:     b_lz4 = subprocess.run([nanorust, "build", "--target-dir", t_lz4], cwd=crate_dir, env=env_lz4, capture_output=True, text=True)
// PY:     assert b_lz4.returncode == 0, (b_lz4.stdout, b_lz4.stderr)
// PY:
// PY:     raw_blob_bytes = dir_bytes(os.path.join(store_raw, "blobs"))
// PY:     lz4_blob_bytes = dir_bytes(os.path.join(store_lz4, "blobs"))
// PY:     assert raw_blob_bytes > 50_000, raw_blob_bytes
// PY:     savings_pct = (1.0 - lz4_blob_bytes / raw_blob_bytes) * 100.0
// PY:     assert savings_pct >= 30.0, f"expected >=30% disk savings on real artifacts, got {savings_pct:.1f}% ({lz4_blob_bytes} vs {raw_blob_bytes})"
// PY:
// PY:     # Warm restore from compressed store into a fresh target dir and run binary
// PY:     t_warm = os.path.join(work, "target_warm")
// PY:     b_warm = subprocess.run([nanorust, "build", "--target-dir", t_warm], cwd=crate_dir, env=env_lz4, capture_output=True, text=True)
// PY:     assert b_warm.returncode == 0, (b_warm.stdout, b_warm.stderr)
// PY:     out_raw = subprocess.check_output([os.path.join(t_raw, "debug", "c38_demo")], text=True).strip()
// PY:     out_warm = subprocess.check_output([os.path.join(t_warm, "debug", "c38_demo")], text=True).strip()
// PY:     assert out_raw == out_warm and out_warm.startswith("RES="), (out_raw, out_warm)
// PY:
// PY:     v_real = subprocess.run([nanorust, "store", "verify"], env=env_lz4, capture_output=True, text=True)
// PY:     assert v_real.returncode == 0 and "0 problems" in v_real.stdout, (v_real.stdout, v_real.stderr)
// PY:
// PY:     # (c) Superseded target/*/incremental/*/s-* session dir pruning
// PY:     inc_root = os.path.join(t_lz4, "debug", "incremental")
// PY:     assert os.path.isdir(inc_root), f"missing incremental dir {inc_root}"
// PY:     crate_inc_dirs = [os.path.join(inc_root, d) for d in os.listdir(inc_root) if d.startswith("c38_demo-") and os.path.isdir(os.path.join(inc_root, d))]
// PY:     assert crate_inc_dirs, os.listdir(inc_root)
// PY:     target_inc = crate_inc_dirs[0]
// PY:     stale_names = ["s-1000000000-aaaa-0001", "s-1000000001-bbbb-0002", "s-1000000002-cccc-0003"]
// PY:     old_ts = time.time() - 3600
// PY:     for sname in stale_names:
// PY:         sp = os.path.join(target_inc, sname)
// PY:         os.makedirs(sp, exist_ok=True)
// PY:         open(os.path.join(sp, "dep-graph.bin"), "wb").write(b"stale-session-data" * 32)
// PY:         os.utime(sp, (old_ts, old_ts))
// PY:         parts = sname.split("-")
// PY:         lp = os.path.join(target_inc, f"s-{parts[1]}-{parts[2]}.lock")
// PY:         open(lp, "wb").write(b"")
// PY:         os.utime(lp, (old_ts, old_ts))
// PY:     # Edit lib.rs and rebuild so incremental::begin + finish run
// PY:     with open(os.path.join(crate_dir, "src", "lib.rs"), "a") as f:
// PY:         f.write("pub fn c38_extra_touch() -> i64 { 42 }\n")
// PY:     b_prune = subprocess.run([nanorust, "build", "--target-dir", t_lz4], cwd=crate_dir, env=env_lz4, capture_output=True, text=True)
// PY:     assert b_prune.returncode == 0, (b_prune.stdout, b_prune.stderr)
// PY:     remaining_s = [d for d in os.listdir(target_inc) if d.startswith("s-") and not d.endswith(".lock") and not d.endswith("-working")]
// PY:     for sname in stale_names:
// PY:         assert sname not in remaining_s, f"stale session {sname} was not pruned: {remaining_s}"
// PY:     assert len(remaining_s) == 1, f"expected 1 active session after pruning, got {remaining_s}"
// PY:
// PY:     # (d) Background GC eviction from >85% down to <=75% with lockfile dedup
// PY:     gc_store = os.path.join(work, "bg_gc_store")
// PY:     gc_env = base_env(os.path.join(work, "h_gc"), gc_store, {"NANORUST_STORE_COMPRESS": "0"})
// PY:     os.makedirs(os.path.join(gc_store, "tmp"), exist_ok=True)
// PY:     open(os.path.join(gc_store, "version"), "w").write("1\n")
// PY:     now = time.time()
// PY:     # 24 actions * 16 KiB = 384 KiB inside a 400 KiB budget (96% > 85%; 75% target = 300 KiB)
// PY:     action_paths = []
// PY:     for i in range(24):
// PY:         payload = make_incompressible(16384, f"bg-gc-{i}")
// PY:         bdig = hashlib.sha256(payload).hexdigest()
// PY:         bpath = os.path.join(gc_store, "blobs", bdig[:2], bdig)
// PY:         os.makedirs(os.path.dirname(bpath), exist_ok=True)
// PY:         open(bpath, "wb").write(payload)
// PY:         ts = now - 1000 + i * 10
// PY:         os.utime(bpath, (ts, ts))
// PY:         action_bytes = f"nanorust-action v1\nbackend nanorust\noutput {bdig} {len(payload)} - out_{i}.o\nstdout 0\n\nstderr 0\n\n".encode()
// PY:         adig = hashlib.sha256(f"bg-gc-action-{i}".encode()).hexdigest()
// PY:         apath = os.path.join(gc_store, "actions", adig[:2], adig)
// PY:         os.makedirs(os.path.dirname(apath), exist_ok=True)
// PY:         open(apath, "wb").write(action_bytes)
// PY:         os.utime(apath, (ts, ts))
// PY:         action_paths.append((i, apath, bpath))
// PY:
// PY:     before_bytes = dir_bytes(os.path.join(gc_store, "blobs")) + dir_bytes(os.path.join(gc_store, "actions"))
// PY:     budget = 400 * 1024
// PY:     assert before_bytes > budget * 85 // 100, (before_bytes, budget)
// PY:
// PY:     # Lockfile dedup: while a live PID holds gc-bg.lock, background GC must not run or evict
// PY:     lock_path = os.path.join(gc_store, "gc-bg.lock")
// PY:     open(lock_path, "w").write(f"{os.getpid()}\n")
// PY:     r_dedup = subprocess.run([nanorust, "store", "gc", "--max-size", "400K", "--background"], env=gc_env, capture_output=True, text=True)
// PY:     assert r_dedup.returncode == 0, (r_dedup.returncode, r_dedup.stderr)
// PY:     time.sleep(0.3)
// PY:     mid_bytes = dir_bytes(os.path.join(gc_store, "blobs")) + dir_bytes(os.path.join(gc_store, "actions"))
// PY:     assert mid_bytes == before_bytes, f"lockfile dedup failed: {mid_bytes} != {before_bytes}"
// PY:     os.remove(lock_path)
// PY:
// PY:     # Now spawn detached background GC without lock: returns immediately and evicts <= 75%
// PY:     t0 = time.monotonic()
// PY:     r_bg = subprocess.run([nanorust, "store", "gc", "--max-size", "400K", "--background"], env=gc_env, capture_output=True, text=True)
// PY:     spawn_ms = (time.monotonic() - t0) * 1000.0
// PY:     assert r_bg.returncode == 0, (r_bg.returncode, r_bg.stderr)
// PY:     stamp_path = os.path.join(gc_store, "gc-stamp")
// PY:     deadline = time.monotonic() + 10.0
// PY:     while time.monotonic() < deadline:
// PY:         if os.path.isfile(stamp_path) and not os.path.exists(lock_path):
// PY:             break
// PY:         time.sleep(0.05)
// PY:     assert os.path.isfile(stamp_path), "background GC did not complete within 10s"
// PY:     assert not os.path.exists(lock_path), "gc-bg.lock was not cleaned up"
// PY:     after_bytes = dir_bytes(os.path.join(gc_store, "blobs")) + dir_bytes(os.path.join(gc_store, "actions"))
// PY:     low_watermark = budget * 75 // 100
// PY:     assert after_bytes <= low_watermark, f"expected <= {low_watermark} (75%), got {after_bytes}"
// PY:     assert not os.path.exists(action_paths[0][1]), "oldest action should have been evicted"
// PY:     assert os.path.exists(action_paths[-1][1]) and os.path.exists(action_paths[-1][2]), "newest action/blob should survive"
// PY:
// PY:     print(f"savings_pct={savings_pct:.1f} raw={raw_blob_bytes} lz4={lz4_blob_bytes} bg_before={before_bytes} bg_after={after_bytes} spawn_ms={spawn_ms:.1f}")
// PY:     print("C38_LZ4_STORE_AND_BG_GC_OK")
// PY: finally:
// PY:     for p in procs:
// PY:         stop_server(p)
