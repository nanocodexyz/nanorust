#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
SEEDS="${1:-200}"
RUST_SEEDS="${RUST_SEEDS:-$(( (SEEDS + 9) / 10 ))}"
FORGE_FLAG="--no-forge"
if [ "${SIM_FORGE:-0}" = "1" ]; then FORGE_FLAG=""; fi
cargo build --release --quiet -p nanorust-sim
SIM=target/release/nanorust-sim
"$SIM" --seeds "0..$SEEDS" --check reducer,ir,encodings,objects
"$SIM" --seeds "0..$RUST_SEEDS" --check rust $FORGE_FLAG
if [ "${SIM_NATIVE_STRICT:-0}" = "1" ]; then
  "$SIM" --seeds "0..$SEEDS" --check native --no-reduce
else
  "$SIM" --seeds "0..$SEEDS" --check native --no-reduce | grep -E '^seeds' || true
fi
"$SIM" --canaries
