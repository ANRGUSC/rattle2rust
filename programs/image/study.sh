#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${ARDUINO_CORE:?set ARDUINO_CORE to the 3.2.1 source directory}"
: "${IDF_LIBS:?set IDF_LIBS to esp32-arduino-libs}"
export LEAN_PATH="$PWD/build/imgproof"
mkdir -p "$LEAN_PATH"
echo "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76  programs/frozen.json" | sha256sum -c -
python programs/freeze.py "$ARDUINO_CORE" | diff - programs/frozen.json
for file in programs/Exec programs/Compile programs/image/Image programs/image/Observed programs/image/Open programs/image/Fifo programs/image/Queue; do
    lean -o "$LEAN_PATH/${file##*/}.olean" "$file.lean"
done
python programs/image/build.py
python programs/image/symbolic.py
python programs/image/mutants.py
for split in dev held; do
    python programs/image/collect.py "$split"
    python programs/image/link.py "$split"
    python programs/image/check.py "$split"
    python programs/image/certify.py "$split"
    python programs/image/replay.py "$split"
    diff -u "programs/image/$split.json" "build/images/$split.json"
done
python programs/image/ready.py all
diff -u programs/image/ready.json build/images/ready.json
for profile in all ready; do
    python programs/image/observed.py "$profile"
    diff -u "programs/image/$profile-observed.json" "build/images/$profile-observed.json"
done
python programs/image/open_apps.py
diff -u programs/image/open.json build/images/open.json
python programs/image/queue_test.py
diff -u programs/image/interleaved.json build/images/interleaved.json
