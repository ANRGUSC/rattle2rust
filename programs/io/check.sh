#!/usr/bin/env bash
# Recheck the exact paired ELFs from the direct application study.
set -euo pipefail
cd "$(dirname "$0")/../.."
mkdir -p build/io
export LEAN_PATH=$PWD/build/io
for file in programs/Exec programs/Compile programs/image/Image programs/io/Agreement programs/io/RV; do
  lean -o "$LEAN_PATH/${file##*/}.olean" "$file.lean"
done
python programs/io/produce.py
diff -u programs/io/results.json build/io/results.json
