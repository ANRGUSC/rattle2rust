#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_PATH="$PWD/build/straight"
mkdir -p "$LEAN_PATH"
for src in programs/Exec programs/Compile programs/Concurrent programs/Segments programs/straight/Model; do
    lean -o "$LEAN_PATH/${src##*/}.olean" "$src.lean"
done
for port in TouchRead SimpleNode SimpleCLI; do
    python programs/straight/emit.py "$port" | diff -u "programs/straight/$port.lean" -
    lean -s 65536 "programs/straight/$port.lean"
done
