#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
SEEDS="${1:-200}"
RUST_SEEDS="${RUST_SEEDS:-$(( (SEEDS + 19) / 20 ))}"
NATIVE_SEEDS="${NATIVE_SEEDS:-$(( (SEEDS + 1) / 2 ))}"
INCR_SEEDS="${INCR_SEEDS:-$(( (SEEDS + 99) / 100 ))}"
FORGE_FLAG="--no-forge"
if [ "${SIM_FORGE:-0}" = "1" ]; then FORGE_FLAG=""; fi
SCOREBOARD=()
if [ -n "${SIM_SCOREBOARD:-}" ]; then SCOREBOARD=(--scoreboard "$SIM_SCOREBOARD"); fi
cargo build --release --quiet -p nanorust-sim
SIM=target/release/nanorust-sim
"$SIM" --seeds "0..$SEEDS" --check reducer,ir,opt,encodings,objects,keys,fncache --no-reduce "${SCOREBOARD[@]}"
"$SIM" --seeds "0..$NATIVE_SEEDS" --check native --no-reduce "${SCOREBOARD[@]}"
"$SIM" --seeds "0..$RUST_SEEDS" --check rust $FORGE_FLAG "${SCOREBOARD[@]}"
"$SIM" --seeds "0..$RUST_SEEDS" --check crates --crates-opt "${CRATES_OPT:-seed}" "${SCOREBOARD[@]}"
"$SIM" --seeds "0..$INCR_SEEDS" --check incr "${SCOREBOARD[@]}"
"$SIM" --seeds "0..$RUST_SEEDS" --check syntax "${SCOREBOARD[@]}"
"$SIM" --seeds "0..$RUST_SEEDS" --check export "${SCOREBOARD[@]}"
"$SIM" --seeds "0..$(( RUST_SEEDS * 3 ))" --check front "${SCOREBOARD[@]}"
"$SIM" --seeds "0..${SMT_SEEDS:-$SEEDS}" --check smt "${SCOREBOARD[@]}"
for repo in ${SIM_INCR_CORPUS:-$HOME/corpus/nanoversion $HOME/work/nanoversion}; do
  if [ -f "$repo/Cargo.toml" ]; then
    "$SIM" --incr-corpus "$repo" --seeds "0..${INCR_CORPUS_SEEDS:-2}"
    break
  fi
done
"$SIM" --canaries
