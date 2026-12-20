#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${ARDUINO_CORE:?set ARDUINO_CORE to the 3.2.1 source directory}"
export LEAN_PATH="$PWD/build/imgproof"
mkdir -p "$LEAN_PATH"
export CLANG="${CLANG:-$(lean --print-prefix)/bin/clang}"
echo "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76  programs/frozen.json" | sha256sum -c -
python programs/wake/source.py | diff -u programs/wake/Source.lean -
python programs/wake/emit.py | diff -u programs/wake/Trees.lean -
for file in programs/Exec programs/Compile programs/Concurrent programs/Segments \
    programs/finite/Complete programs/wake/Trees programs/wake/Common programs/wake/Source programs/wake/TraceIR; do
    lean -o "$LEAN_PATH/${file##*/}.olean" "$file.lean"
done
python programs/finite/explore.py "$ARDUINO_CORE"
diff -u programs/finite/results.json build/finite/results.json
python programs/finite/build.py "$ARDUINO_CORE"
python programs/finite/pairs.py
diff -u programs/finite/pairs.json build/finite/pairs.json
python programs/finite/queue_binary.py "$ARDUINO_CORE"
diff -u programs/finite/queue.json build/finite/queue.json
python programs/wake.py "$ARDUINO_CORE"
diff -u programs/wake/states.json build/wake/states.json
python programs/wake/controls.py
python programs/wake/binary.py
diff -u programs/wake/binary.json build/wake/binary.json
for proof in Boot External Touch; do
    lean -s 65536 -o "$LEAN_PATH/$proof.olean" "programs/wake/$proof.lean"
done
lean -s 65536 programs/wake/Correspondence.lean
