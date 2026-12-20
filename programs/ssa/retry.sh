#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_PATH=$PWD/build/ssa
python3 programs/ssa/retry.py
for file in programs/Exec programs/Compile programs/image/Image programs/io/Agreement programs/io/RV programs/ssa/Retry; do
    lean -o "$LEAN_PATH/$(basename "$file").olean" "$file.lean"
done
lean -s 65536 programs/ssa/RetryCase.lean
