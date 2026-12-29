#!/usr/bin/env bash
set -euo pipefail
if [ $# -lt 2 ]; then
  echo "usage: bench/kernels/run.sh RUINT_DIR NANORUST_DIR [WORK_DIR]" >&2
  exit 2
fi
script_dir=$(cd "$(dirname "$0")" && pwd)
ruint=$(cd "$1" && pwd)
nanorust=$(cd "$2" && pwd)
work_arg=${3:-}
if [ -n "$work_arg" ]; then
  mkdir -p "$work_arg"
  work=$(mktemp -d "$(cd "$work_arg" && pwd)/kernel-bench.XXXXXX")
else
  work=$(mktemp -d "${TMPDIR:-/tmp}/nanorust-kernel-bench.XXXXXX")
fi
case "$work/" in
  "$ruint/"*) echo "bench/kernels/run.sh: work directory must not be inside the ruint source tree" >&2; exit 2 ;;
esac
iterations=${KERNEL_BENCH_ITERATIONS:-100000}
mkdir -p "$work/ruint"
cp -R "$ruint/." "$work/ruint/"
patch -p1 -d "$work/ruint" < "$script_dir/ruint-1.21.1.patch" >/dev/null
python3 - "$work/ruint/Cargo.toml" "$nanorust/crates/kernels" <<'PY'
import sys
from pathlib import Path
manifest = Path(sys.argv[1])
kernels = Path(sys.argv[2]).resolve()
text = manifest.read_text()
if "[dependencies.nanorust-kernels]" not in text:
    text += f'\n[dependencies.nanorust-kernels]\npath = "{kernels}"\noptional = true\n'
if "nanorust-kernels =" not in text:
    text = text.replace("[features]\n", '[features]\nnanorust-kernels = ["dep:nanorust-kernels"]\n', 1)
manifest.write_text(text)
PY
nanorust_bin="$nanorust/target/release/nanorust"
if [ ! -x "$nanorust_bin" ]; then
  echo "bench/kernels/run.sh: build nanorust first: $nanorust_bin missing" >&2
  exit 1
fi
checksum=""
for compiler in llvm nanorust; do
  for kernels in disabled enabled; do
    label="$compiler-$kernels"
    config="$work/configs/$label"
    target="$work/targets/$label"
    mkdir -p "$config/src" "$target"
    features='["std"]'
    if [ "$kernels" = enabled ]; then features='["std", "nanorust-kernels"]'; fi
    cat > "$config/Cargo.toml" <<TOML
[package]
name = "kernel-bench"
version = "0.1.0"
edition = "2024"

[dependencies]
ruint = { path = "$work/ruint", features = $features }
TOML
    cp "$script_dir/bench.rs" "$config/src/main.rs"
    if [ "$compiler" = llvm ]; then
      CARGO_TARGET_DIR="$target" cargo build --release --manifest-path "$config/Cargo.toml" >/dev/null
      exe="$target/release/kernel-bench"
    else
      "$nanorust_bin" build --release --manifest-path "$config/Cargo.toml" --target-dir "$target" >/dev/null
      exe="$target/release/kernel-bench"
    fi
    if [ ! -x "$exe" ]; then
      echo "bench/kernels/run.sh: missing freshly built executable $exe" >&2
      exit 1
    fi
    output=$("$exe" "$iterations")
    echo "$label $output"
    current=$(printf '%s\n' "$output" | sed -n 's/.*checksum=\([0-9a-f]*\).*/\1/p')
    if [ -z "$current" ]; then
      echo "bench/kernels/run.sh: $label produced no checksum" >&2
      exit 1
    fi
    if [ -z "$checksum" ]; then
      checksum="$current"
    elif [ "$current" != "$checksum" ]; then
      echo "bench/kernels/run.sh: checksum mismatch: $label=$current expected=$checksum" >&2
      exit 1
    fi
  done
done
echo "checksum=$checksum"
