#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_PATH="$PWD/build/qbridge"
mkdir -p "$LEAN_PATH"
python programs/rtos/emit.py | diff -u programs/rtos/Source.lean -
for file in programs/Exec programs/Compile programs/Concurrent programs/Segments programs/image/Image programs/image/Open programs/image/Fifo programs/rtos/Source programs/rtos/Pipeline programs/rtos/Bridge; do
    lean -o "$LEAN_PATH/${file##*/}.olean" "$file.lean"
done
