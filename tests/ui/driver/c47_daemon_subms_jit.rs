// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: DAEMON_WARM_SUBMS_OK
// CHECK: DAEMON_HOT_PATCH_AND_RELOAD_OK
// CHECK: DAEMON_PANIC_RECOVERY_OK
// CHECK: DAEMON_BIN_RUN_AND_CLI_OK
// CHECK: NON_DAEMON_ZERO_SYSROOT_OK
// CHECK: DAEMON_CLEAN_SHUTDOWN_OK

#if 0
# PY_START
import errno
import os
import pathlib
import socket
import statistics
import struct
import subprocess
import sys
import time

nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
empty_home = root / "empty_home"
empty_home.mkdir(parents=True, exist_ok=True)
sa_env = {"PATH": "/nonexistent", "HOME": str(empty_home)}

def run(cmd, cwd, env, check=True):
    r = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise AssertionError(
            f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}"
        )
    return r

def encode_str(s: str) -> bytes:
    b = s.encode("utf-8")
    return struct.pack("<I", len(b)) + b

def encode_list(lst) -> bytes:
    return struct.pack("<H", len(lst)) + b"".join(encode_str(x) for x in lst)

def encode_run(cwd: str, flags: int = 0, filters=()) -> bytes:
    payload = (
        encode_str(cwd)
        + encode_str("")
        + encode_str("")
        + encode_list([])
        + encode_list([])
        + encode_list([])
        + encode_list(filters)
        + encode_list([])
    )
    return b"NRJD" + struct.pack("<BBHI", 1, 2, flags, len(payload)) + payload

def recv_exact(sock: socket.socket, n: int) -> bytes:
    buf = bytearray()
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise EOFError("short read from jit-daemon")
        buf.extend(chunk)
    return bytes(buf)

def recv_resp(sock: socket.socket):
    hdr = recv_exact(sock, 32)
    assert hdr[:4] == b"NRJR" and hdr[4] == 1, hdr
    status, cache_hit = hdr[5], hdr[6]
    exit_code, compile_us, exec_us, out_len = struct.unpack("<iQQI", hdr[8:32])
    stdout = recv_exact(sock, out_len).decode("utf-8", errors="replace")
    err_len = struct.unpack("<I", recv_exact(sock, 4))[0]
    stderr = recv_exact(sock, err_len).decode("utf-8", errors="replace")
    return status, cache_hit, exit_code, compile_us, exec_us, stdout, stderr

ws = root / "ws_daemon"
(ws / "src").mkdir(parents=True)
(ws / "Cargo.toml").write_text('[package]\nname = "c47_daemon_sa"\nversion = "0.1.0"\nedition = "2024"\n')
base_lib = (
    "pub fn compute(x: i32) -> i32 { x + 1 }\n"
    "#[test]\n"
    "fn test_box_vec_compute() {\n"
    "    let mut v = vec![10i32, 20i32];\n"
    "    v[0] += 11;\n"
    "    let b = Box::new(v[0] + v[1]);\n"
    "    assert_eq!(compute(*b), 42);\n"
    "    b.free(); v.free();\n"
    "}\n"
)
(ws / "src" / "lib.rs").write_text(base_lib)
(ws / "src" / "main.rs").write_text(
    "fn main() {\n"
    "    let b = Box::new(42i32);\n"
    "    println!(\"DAEMON_MAIN={}\", *b);\n"
    "    b.free();\n"
    "}\n"
)

sock_path = root / "jit.sock"
daemon_pid = None
cli = None
try:
    r_start = run([nanorust, "jit-daemon", "start", "--socket", str(sock_path)], ws, sa_env)
    assert "started pid=" in r_start.stdout, r_start.stdout
    for tok in r_start.stdout.split():
        if tok.startswith("pid="):
            daemon_pid = int(tok.split("=", 1)[1])
    assert daemon_pid and daemon_pid > 0, r_start.stdout
    assert sock_path.exists(), "socket file missing after start"

    cli = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    cli.connect(str(sock_path))
    req_test = encode_run(str(ws), flags=0)

    # Cold compile + run via daemon
    cli.sendall(req_test)
    st, ch, rc, c_us, e_us, out, err = recv_resp(cli)
    assert st == 0 and rc == 0 and "1 passed; 0 failed; 0 ignored" in out, (st, ch, rc, out, err)

    # (a) Warm round-trip latency (<1 ms wall in CI/test)
    warm_persist_us = []
    for _ in range(40):
        t0 = time.perf_counter()
        cli.sendall(req_test)
        st, ch, rc, c_us, e_us, out, err = recv_resp(cli)
        warm_persist_us.append((time.perf_counter() - t0) * 1e6)
        assert st == 0 and ch == 1 and rc == 0 and "1 passed; 0 failed" in out
    med_persist_us = statistics.median(warm_persist_us)
    assert med_persist_us < 1000.0, f"expected <1000us warm persistent median, got {med_persist_us:.1f}us"

    warm_fresh_us = []
    for _ in range(20):
        t0 = time.perf_counter()
        s2 = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        s2.connect(str(sock_path))
        s2.sendall(req_test)
        st, ch, rc, c_us, e_us, out, err = recv_resp(s2)
        s2.close()
        warm_fresh_us.append((time.perf_counter() - t0) * 1e6)
        assert st == 0 and ch == 1 and rc == 0 and "1 passed; 0 failed" in out
    med_fresh_us = statistics.median(warm_fresh_us)
    assert med_fresh_us < 1000.0, f"expected <1000us warm fresh-connect median, got {med_fresh_us:.1f}us"
    print(f"DAEMON_WARM_SUBMS_OK persist_med_us={med_persist_us:.1f} fresh_med_us={med_fresh_us:.1f}")

    # Touch mtime without content change -> content hash confirms hot hit
    lib_path = ws / "src" / "lib.rs"
    st_now = lib_path.stat()
    os.utime(lib_path, ns=(st_now.st_atime_ns, st_now.st_mtime_ns + 1_000_000))
    cli.sendall(req_test)
    st, ch, rc, c_us, e_us, out, err = recv_resp(cli)
    assert st == 0 and ch == 1 and rc == 0, (st, ch, rc, err)

    # (b) Pure function-body edit -> function-level hot-patch (cache_hit == 2)
    lib_path.write_text(base_lib.replace("x + 1", "(x * 2) - 40"))
    cli.sendall(req_test)
    st, ch, rc, c_us, e_us, out, err = recv_resp(cli)
    assert st == 0 and ch == 2 and rc == 0 and "1 passed; 0 failed" in out, (st, ch, rc, out, err)

    # Add a new #[test] -> module hot-reload into live arena (cache_hit == 3) with updated output
    lib_path.write_text(base_lib + "\n#[test]\nfn test_added_live() { assert_eq!(6 * 7, 42); }\n")
    cli.sendall(req_test)
    st, ch, rc, c_us, e_us, out, err = recv_resp(cli)
    assert st == 0 and ch == 3 and rc == 0, (st, ch, rc, out, err)
    assert "test test_added_live ... ok" in out and "2 passed; 0 failed" in out, out
    print("DAEMON_HOT_PATCH_AND_RELOAD_OK")

    # Panic/abort recovery without killing daemon
    lib_path.write_text(base_lib.replace("x + 1", "x + 99"))
    cli.sendall(req_test)
    st, ch, rc, c_us, e_us, out, err = recv_resp(cli)
    assert st == 2 and rc == 101, (st, ch, rc, out, err)
    # Daemon stays healthy after panic and serves subsequent edit cleanly
    lib_path.write_text(base_lib)
    cli.sendall(req_test)
    st, ch, rc, c_us, e_us, out, err = recv_resp(cli)
    assert st == 0 and rc == 0 and "1 passed; 0 failed" in out, (st, ch, rc, out, err)
    print("DAEMON_PANIC_RECOVERY_OK")

    # Standalone bin run via daemon + --daemon CLI flag
    req_bin = encode_run(str(ws), flags=1)
    cli.sendall(req_bin)
    st, ch, rc, c_us, e_us, out, err = recv_resp(cli)
    assert st == 0 and rc == 0 and "DAEMON_MAIN=42" in out, (st, ch, rc, out, err)
    cli.sendall(req_bin)
    st, ch, rc, c_us, e_us, out, err = recv_resp(cli)
    assert st == 0 and ch == 1 and rc == 0 and "DAEMON_MAIN=42" in out, (st, ch, rc, out, err)

    r_cli = run([nanorust, "test", "--standalone", "--jit", "--daemon", "--socket", str(sock_path)], ws, sa_env)
    assert "1 passed; 0 failed; 0 ignored" in r_cli.stdout, r_cli.stdout
    r_stat = run([nanorust, "jit-daemon", "status", "--socket", str(sock_path)], ws, sa_env)
    assert "status=running" in r_stat.stdout and "hot_patches=" in r_stat.stdout, r_stat.stdout
    print("DAEMON_BIN_RUN_AND_CLI_OK")

    cli.close()
    cli = None

    # (c) Zero-sysroot non-daemon --standalone --jit test and run
    r_nd_cold = run([nanorust, "test", "--standalone", "--jit"], ws, sa_env)
    assert "1 passed; 0 failed; 0 ignored" in r_nd_cold.stdout, r_nd_cold.stdout
    r_nd_warm = run([nanorust, "test", "--standalone", "--jit"], ws, sa_env)
    assert "1 passed; 0 failed; 0 ignored" in r_nd_warm.stdout, r_nd_warm.stdout
    r_nd_run = run([nanorust, "run", "--standalone", "--jit"], ws, sa_env)
    assert "DAEMON_MAIN=42" in r_nd_run.stdout, r_nd_run.stdout
    r_nd_run_w = run([nanorust, "run", "--standalone", "--jit"], ws, sa_env)
    assert "DAEMON_MAIN=42" in r_nd_run_w.stdout, r_nd_run_w.stdout
    print("NON_DAEMON_ZERO_SYSROOT_OK")

    # (d) Clean daemon shutdown with zero leaked process or socket file
    run([nanorust, "jit-daemon", "stop", "--socket", str(sock_path)], ws, sa_env)
    assert not sock_path.exists(), "daemon socket file leaked after stop"
    dead = False
    for _ in range(100):
        try:
            os.kill(daemon_pid, 0)
        except OSError as e:
            if e.errno == errno.ESRCH:
                dead = True
                break
        time.sleep(0.01)
    assert dead, f"daemon process {daemon_pid} still alive after stop"
    daemon_pid = None
    print("DAEMON_CLEAN_SHUTDOWN_OK")
finally:
    if cli is not None:
        try:
            cli.close()
        except Exception:
            pass
    if sock_path.exists():
        subprocess.run([nanorust, "jit-daemon", "stop", "--socket", str(sock_path)], env=sa_env, capture_output=True)
    if daemon_pid is not None:
        try:
            os.kill(daemon_pid, 15)
        except OSError:
            pass
# PY_END
#endif
