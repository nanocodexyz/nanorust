// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/project/src" "%t.dir/hit/debug"
// RUN: printf '[package]\nname="probe"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/project/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/project/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/project/Cargo.toml"
// RUN: sed -n 's|^// PY: ||p' "%s" > "%t.dir/run.py"
// RUN: python3 "%t.dir/run.py" %nanorust "%t.dir"
// PY: import ctypes, os, struct, subprocess, sys
// PY: from pathlib import Path
// PY: driver, root = sys.argv[1], Path(sys.argv[2])
// PY: env = dict(os.environ, NANORUST_HOME=str(root / "home"), NANORUST_STORE=str(root / "store"), NANORUST_STORE_COMPRESS="0")
// PY: def build(target):
// PY:     proc = subprocess.run([driver, "build", "--llvm", "--target-dir", root / target], cwd=root / "project", env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
// PY:     assert proc.returncode == 0, proc.stdout
// PY:     return proc.stdout
// PY: build("warm")
// PY: output = root / "hit/debug/probe"
// PY: output.write_bytes(b"old")
// PY: libc = ctypes.CDLL(None)
// PY: fd = libc.inotify_init1(os.O_NONBLOCK | os.O_CLOEXEC)
// PY: moved_from, moved_to, deleted = 0x40, 0x80, 0x200
// PY: assert libc.inotify_add_watch(fd, os.fsencode(output.parent), moved_from | moved_to | deleted) >= 0
// PY: log = build("hit")
// PY: assert b"outputs restored from the store" in log and b"no cargo" in log, log
// PY: events = os.read(fd, 65536)
// PY: os.close(fd)
// PY: sources = set()
// PY: published = False
// PY: while events:
// PY:     _, mask, cookie, size = struct.unpack_from("iIII", events)
// PY:     name = events[16:16+size].rstrip(b"\0")
// PY:     events = events[16+size:]
// PY:     if mask & moved_from:
// PY:         sources.add(cookie)
// PY:     if name == b"probe":
// PY:         assert mask == moved_to and cookie in sources
// PY:         published = True
// PY: assert published and output.read_bytes() == (root / "warm/debug/probe").read_bytes()
// PY: assert output.stat().st_mode & 0o777 == 0o755
// PY: assert Path(subprocess.check_output([output], text=True).strip()).resolve() == (root / "project").resolve()

fn main() {
    println!("{}", env!("CARGO_MANIFEST_DIR"));
}
