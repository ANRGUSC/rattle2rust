#!/usr/bin/env bash
# Lean-only protocol check. No cross compiler, emulator or generated model.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_PATH="$PWD/build/retry-proof"
mkdir -p "$LEAN_PATH"
for file in Exec Compile image/Image io/Agreement io/RV ssa/Retry; do
    "${LEAN:-lean}" -j1 -s 65536 -o "$LEAN_PATH/${file##*/}.olean" "programs/$file.lean"
done
"${LEAN:-lean}" -j1 -s 65536 programs/ssa/RetryFixture.lean
