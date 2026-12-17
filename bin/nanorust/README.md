# nanorust (driver)

`nanorust build|check|test|run|...` runs the pinned toolchain's own cargo with this binary as
`RUSTC_WRAPPER`. Every rustc invocation then passes through `src/wrapper.rs`, which decides the
backend, looks the compilation up in the store, and compiles and stores it on a miss.

## Backend per crate

`policy::choose` picks LLVM for crates that only emit metadata, crates listed in
`NANORUST_LLVM_CRATES`, every crate when no backend is installed for the toolchain being wrapped, and
build scripts and proc macros only with `NANORUST_HOST_UNITS=llvm`. Everything else gets
`-Zcodegen-backend=<librustc_codegen_nanorust.so>`.

Build scripts and proc macros run during the build, so the crates they link are on its critical path.
Before cargo starts, the driver reads `cargo metadata` (cached per workspace and `Cargo.lock`) and
lists every library reachable from a build-dependency edge or a proc macro in `NANORUST_HOST_CRATES`.
Build scripts and proc macros themselves go through nanorust too. A listed crate, build script or
proc macro compiled without optimization and without debuginfo gets `-C opt-level=2` (and
`-C debug-assertions=on` unless the profile set it, so `cfg(debug_assertions)` and overflow checks
stay as they were). `NANORUST_HOST_OPT=0` turns this off.

`-Zcodegen-backend` is a tracked option: it changes the crate's SVH. A nanorust attempt streams its
JSON diagnostics and artifact notifications to cargo as they come, so dependents start on its rmeta
(error-level diagnostics and non-JSON text are held until the outcome is known). A failed attempt is
rerun with the same arguments and `NANORUST_DELEGATE_LLVM=1`, which makes the plugin hand the crate to
rustc's own LLVM backend: same command line, same SVH, so the dependents stay valid.
`NANORUST_PIPELINE=0` buffers each attempt instead (cargo sees nothing until it succeeded). On a
refusal (`nanorust: unsupported: <construct>` in rustc's stderr), a panic, a signal or a failed link the
crate is rebuilt with LLVM, streaming, and exactly one line is printed:

    nanorust: warning: <crate> built with LLVM: <reason>

The refusal is remembered under the backend's sha256, so the next miss of that crate goes straight
to LLVM until a new backend is installed. A plain compile error (exit 1, no marker) is reported as is.

## No-op builds

`nanorust build` (without `--message-format` or `--`) keeps a journal of the last successful build:
every input each unit read (rustc dep-info), every output, each package manifest, the rerun-if-changed
paths of build-script runs (the package tree when there are none), the project files of the cwd and
package ancestors and the directories cargo discovers targets in, each with (size, mtime, ctime, inode).
It is a columnar record under `$NANORUST_HOME/journal`, keyed by cwd, arguments, toolchain and the
environment. When every entry stats the same, the build exits without starting cargo; anything else
runs cargo and rewrites the journal. `NANORUST_JOURNAL=0` turns it off.

A journaled cargo run also records every rustc invocation the wrapper sees (cwd, argv, the variables
cargo set for it, outputs) and how cargo uplifted them, merged with the previous record so units cargo
found fresh keep theirs. When the journal is stale only because sources that units read changed (and
no manifest, project file, directory listing, build-script input or output), the driver reruns exactly
those units and everything that depends on them, through the wrapper in dependency order, renders
rustc's JSON diagnostics itself, places the uplifted outputs and rewrites the journal: an edit never
starts cargo. Directory entries are stamped by the names they hold, so an editor that saves through a
temporary file and a rename does not count as a change. Anything else runs cargo.

## Store

`~/.nanorust/store` (`NANORUST_STORE`), keyed like ccache's direct mode:

| key | hash of | known |
|---|---|---|
| pre-key | `rustc -vV`, backend sha256, arguments and keyed env with roots replaced by placeholders, cwd, sha256 of every `--extern`, the package and workspace Cargo.toml, files named by linker arguments and native search paths, linker and libc for linked outputs | before rustc runs |
| manifest | every file the dep-info names (`-Zbinary-dep-depinfo`: sources, loaded rlibs/rmetas, proc-macros) with its sha256, `env!` variables, and the roots the outputs hold | after rustc ran |
| action key | pre-key and manifest digest | lookup |

Roots are the workspace (git root of the cargo workspace), the target directory (where
`CACHEDIR.TAG` is), cargo's home and the sysroot. The workspace is remapped to `/nanorust/ws` (and a
target directory outside it to `/nanorust/target`) so outputs do not hold the checkout's path; panics in
workspace crates name the same relative paths as before. After a compile, outputs are searched for each
root's bytes; a root that is still there (`env!("CARGO_MANIFEST_DIR")`, a macro that wrote a path) pins
the result to that root's exact path. A bitcode-only rlib is pinned to every root.

Not cached: argument files, `-o`, emits other than link/metadata/dep-info, split debuginfo, profile
inputs, target spec files, crates using proc macros known to read files rustc is not told about
(`policy::UNTRACKED_PROC_MACROS`), native search directories over 4096 files or 2 GiB, linker arguments
naming a directory, and compiles whose inputs changed while rustc ran.

Layout: `blobs/aa/<sha256>` (read-only outputs), `actions/aa/<key>`, `manifests/aa/<pre-key>/<digest>`,
`fallbacks/aa/<key>`, `stat/` (sha256 by device, inode, size and mtime), `tmp/`, `events.log`. Every write
is tmp + rename; restores copy (copy_file_range, a reflink where the file system has them) so cargo
sees fresh mtimes and nothing can write through into a blob.

## Single flight

Builds sharing a store compile each action once. A rustc miss takes a lease keyed by its pre-key and the
token hashes of the workspace sources it reads, a build-script miss one keyed by the run's pre-key: an
exclusive flock on `leases/aa/<key>` holding `nanorust-lease-v1 <pid> <start ms>`. The holder keeps it
through the compile and the detached record, and unlinks it once the manifest is stored. Another build that
misses the same key polls the lease file (2 ms, doubling to 50 ms) while holding its cargo job slot, and when
the lease frees looks the key up again: a matching manifest is restored and logged `coalesced waited=<ms>`,
anything else takes the lease and compiles. The kernel drops a dead holder's flock, so a crash frees the
lease at once; a lease held past 30 minutes is unlinked once as hung; a build waits at most 10 minutes and
at most 3 times in all, then compiles without a lease. Compiles and build scripts running under a held lease
(`NANORUST_LEASE_HELD`) never wait, so no holder waits on another.

With a remote store the flight spans machines. After the local lease is won and the remote lookup misses,
the wrapper claims the same action at the server it would upload to: `POST /v1/lease/<pre-key>/<key>` with
a body `claim|renew|release <holder> <ttl ms>`, the holder a random id per wrapper. The server grants
one holder at a time (200), tells the others it is held (409, with a retry hint) and forgets a lease whose
holder stops renewing: the TTL is 30 s and the holder renews every 10 s from a thread, and the detached
record and push inherit it through `NANORUST_REMOTE_LEASE`. Only a claim can create a lease. A renewal
returns `lost` (410) unless the same holder still has a live lease. The push uploads before it releases, so a
released key is stored. A waiter polls (20 ms, doubling to 250 ms) and on each grant or release looks the
key up again: a matching manifest is restored and logged `coalesced` with detail `remote waited=<ms>`;
otherwise the holder's result does not restore here (it pins another checkout) or the holder died, so the
waiter releases and compiles without the lease, and waiters never queue one behind another. A lease held past 30 minutes is lost to the next claim, and no build
waits more than 10 minutes. A tier forwards claims, renewals and releases to its upstream server, and a
release waits until the holder's uploads have been forwarded; with no upstream answering it decides
locally. A read-only server or a refused connection means no remote
flight, never a wait. Builds under a held lease skip the remote flight too. `NANORUST_SINGLE_FLIGHT=0`
turns both off.

## Build-script runs

When the wrapper compiles or restores a build script it leaves a two-line launcher at the script's path
that runs it through `nanorust __run-build-script`. A run is keyed by the identity of the compilation that
produced the script (its pre-key and its manifest without pins, the same wherever the checkout is), the
toolchain and the variables cargo gives build scripts, plus a manifest of what cargo itself watches: the
`rerun-if-changed` paths (files, trees, or missing), the whole package when the script declares none, and the
`rerun-if-env-changed` variables. Script runs have one more root, the driver's home (`NANORUST_HOME`, where
the `nanorust-cc`, `nanorust-c++` and `nanorust-ar` shims that `CC`, `CXX` and `AR` name live), and OUT_DIR
is its own placeholder, so neither the checkout nor the home reaches the key. A watched directory keeps its
trailing `/` through path cleanup, so a tree under `~/.cargo` matches its stored digest. OUT_DIR is stored
file by file; UTF-8 files, stdout and stderr are relocated between checkouts (`nanorust::relocate`, which
refuses text that already holds a placeholder), binary files that hold a root pin the run. The real script is kept as
`.nanorust-real/<name>` beside the launcher, and a miss runs it from there with `argv[0]` set to the
launcher's path, so its file name and arguments are what cargo gives it. The launcher is never swapped
with the real script, so a run cargo starts at the same moment always reads the launcher.

rustdoc gets the same LTO handling as rustc: the driver points `RUSTDOC` at a `rustdoc` link to itself,
which drops `-C lto` before running the toolchain's rustdoc, since doctests link against crates whose
objects carry no LLVM bitcode.

Every stored output also has an identity: the hash of its compilation's pre-key and manifest computed with
each input's identity in place of its digest, without pins. Compilations of the same sources against
dependencies that differ only by the checkout's path share identities, so a build script that links a pinned
crate still reuses its run in a new checkout. Compiled crates are still keyed by bytes (a crate built against
another checkout's pinned dependency would record that dependency's SVH). `NANORUST_SCRIPTS=0` turns this off.

## Remote store

`nanorust store serve [--listen ADDR] [--read-only] [--max-size SIZE] [--upstream URL[,URL...]]` serves a
store over plain HTTP/1.1 with keep-alive: the store's own layout (`/v1/blobs/..`, `/v1/actions/..`,
`/v1/manifests/<pre-key>/[<manifest>]`) and batch routes under `/v1/batch/`. With
`NANORUST_REMOTE=http://host:port`, a local miss asks the server for the manifests under its pre-key with
their actions in one request, matches them locally as usual, and fetches the blobs of the one that matches
in one more, for rustc compiles and build-script runs alike. After a compile, a detached `nanorust __push`
asks which of its blobs, action and manifest the server lacks and uploads those in one frame
(`NANORUST_REMOTE_PUSH=0` only reads). The server checks every upload: a blob must hash to its name, a
manifest must decode and hash to its name, an action must decode; anything else is refused, and a frame
with one bad record is refused whole. `NANORUST_REMOTE_TOKEN` makes the server require
`Authorization: Bearer <token>` and the client send it. A refused connection makes every wrapper skip the
remote for 60 s (`$NANORUST_HOME/remote-down`). Keys name the backend by digest, so machines share results
when they run the same `librustc_codegen_nanorust.so` bytes and toolchain. There is no TLS: serve on
localhost, a tailnet or an SSH tunnel.

A comma list shards the cache: `NANORUST_REMOTE=http://a:7878,http://b:7878` sends each compile's lookup,
blobs and upload to one server picked by rendezvous hashing of its pre-key (an incremental session by its
lineage). The list's order does not matter, and adding a server moves only the keys it takes. Every client
must use the same list. `--upstream` makes a server a tier in front of others (a per-rack or per-host cache
for an agent swarm): misses are filled from the upstream list, concurrent misses for one object make one
upstream request, lookups go upstream at most once per pre-key every 10 s, and uploads are stored locally
and forwarded upstream in the background (`NANORUST_UPSTREAM_TOKEN`, else `NANORUST_REMOTE_TOKEN`, is sent
upstream) over at most 64 pooled keep-alive connections. Each wrapper is its own process and opens one
connection per compile, so a tier on localhost is how a machine keeps its connections to a distant
server open. `GET /v1/stats` (same token) prints counters: requests, connections, lookups, hits, misses,
coalesced, upstream traffic and connects, bytes, the forward queue and lease claims, grants, held, releases,
lost leases and forwarded claims. Several `serve` processes may share one store
directory: every write is a temporary file renamed into place; give `--max-size` to one of them. `nanorust doctor` probes each server and
says whether it answers batches.

Every build reaches a remote through a node tier it starts itself. Before cargo runs, the driver probes
`~/.nanorust/node/<set>/sock` (one directory per remote list and token, for every `NANORUST_HOME` of the
user) with `GET /v1/stats` and a 200 ms timeout. A daemon that answers with this driver's executable
stamp (device, inode, size and mtime of the binary) is used. Otherwise the driver takes `lock` (an flock,
waited for at most 1.5 s), probes again, and starts `nanorust __node-serve` in its own session: a
`store serve --upstream <list>` on that unix socket with its own `store/` (gc'd to
`NANORUST_NODE_MAX_SIZE`, default 20G). It waits at most 1 s for it to answer; a daemon that does not
start is killed, logged to `log` and not retried for 60 s (`failed`), and builds go to the remote
directly. Each wrapper probes the socket once and sends its requests there, so a machine holds one pool
of keep-alive connections to the remote, shares one copy of each fetched object across its builds and
forwards uploads in the background. A wedged daemon (probe times out), a dead one (refused) or one from
another driver binary is replaced: the new daemon binds `sock.<pid>` and renames it over `sock`. A
daemon exits after `NANORUST_NODE_IDLE_SECONDS` (default 600) without requests, or 5 s once its socket
was replaced or its binary changed, but never while a client is connected or a forward is queued.
`NANORUST_NODE_TIER=0` turns it off; `NANORUST_NODE_DIR` moves it. `nanorust store push` always goes to
the remote directly.

The remote comes from `NANORUST_REMOTE`, else the first line of `$NANORUST_HOME/remote`, else of
`~/.nanorust/remote` (`off` or an empty value turns it off), so one file points every build on a
machine at a server whatever its `NANORUST_HOME`. `scripts/store-server` builds the driver, (re)starts
`store serve --max-size` (gc every 10 minutes, actions served count as used) on the machine's tailnet
address or `NANORUST_SERVE_ADDRESS`, with `--upstream $NANORUST_SERVE_UPSTREAM` when set, and prints the
line to write into `~/.nanorust/remote`. A new machine starts warm by copying an old server's store
directory before starting its server.

## Verify

    nanorust verify [--timeout S] [--bisect] test|run [cargo args] [-- program args]

builds and runs the command twice, every crate with LLVM and then with nanorust (fallbacks allowed), in
`target/nanorust-verify/{llvm,nanorust}`, and compares exit status and timeouts; for `test` every libtest result by
name, otherwise stdout exactly and stderr without cargo's status lines, with measured durations and panic
thread ids masked. One AGREE/DISAGREE line names the crates nanorust compiled and the fallbacks.
With `--bisect`, a disagreement is narrowed by halving the crates nanorust compiled, the rest going to
LLVM through `NANORUST_LLVM_CRATES`, until one crate alone on nanorust still disagrees; the store keeps
each trial to the crates whose backend changed.

## Commands

    nanorust setup [--source DIR]     build crates/rustc_codegen_nanorust, install it and this binary
    nanorust doctor                   pass/warn/FAIL per check, including a probe program per backend
    nanorust store stats|gc|verify    contents and hit rate; LRU eviction to --max-size; rehash everything
    nanorust store serve              serve the store to other machines (see Remote store)
    nanorust store push               upload what the NANORUST_REMOTE server lacks from the local store
    nanorust store warm [--push]      build manifest(s) into the local store and optionally push

Environment: `NANORUST_HOME`, `NANORUST_STORE`, `NANORUST_NO_STORE=1`, `NANORUST_BACKEND`, `NANORUST_LLVM_CRATES`,
`NANORUST_TOOLCHAIN`, `NANORUST_HOST_OPT=0` (host crates unoptimized), `NANORUST_DEBUG=1` (one line per crate),
`NANORUST_QUIET=1` (no summary), `NANORUST_SINGLE_FLIGHT=0` (no local or remote leases), `NANORUST_NODE_TIER=0`,
`NANORUST_NODE_DIR`, `NANORUST_NODE_IDLE_SECONDS`, `NANORUST_NODE_MAX_SIZE`, `NANORUST_COLD_FRONT=1`,
`NANORUST_NO_RUSTC=1`, `NANORUST_TRACE_RUSTC=1`, `NANORUST_TEST_JIT=1`.

## For the simulator

The lib (`nanorust::{sha256, invocation, roots, relocate, depinfo, key, layout, policy, flight, meet, node}`) is pure: no clock,
environment or disk. Build-log lines are `<hit|coalesced|miss|uncacheable|unstored|failed> <crate> <backend> <ms> <detail>`.
`nanorust::flight` is the lease state machine; `nanorust-sim --check keys` runs it for up to 24 builds of
3 keys with crashes, hangs, nested builds and wall-clock jumps of up to 2 hours, and checks that a key has
at most one live holder, no build waits past the bound, a crashed or hung lease is taken over, a build that
wakes to a matching manifest restores it and one that wakes to another compiles.
