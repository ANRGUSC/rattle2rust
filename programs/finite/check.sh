#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${ARDUINO_CORE:?set ARDUINO_CORE to the 3.2.1 source directory}"
export LEAN_PATH="$PWD/build/imgproof"
mkdir -p "$LEAN_PATH"
echo "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76  programs/frozen.json" | sha256sum -c -
python programs/wake/emit.py | diff -u programs/wake/Trees.lean -
for file in programs/Exec programs/Compile programs/Concurrent programs/Segments \
    programs/finite/Complete programs/wake/Trees programs/wake/Common; do
    lean -o "$LEAN_PATH/${file##*/}.olean" "$file.lean"
done
python programs/finite/explore.py "$ARDUINO_CORE"
diff -u programs/finite/results.json build/finite/results.json
python programs/wake.py "$ARDUINO_CORE"
diff -u programs/wake/states.json build/wake/states.json
for proof in Boot External Touch; do
    lean -s 65536 "programs/wake/$proof.lean"
done
