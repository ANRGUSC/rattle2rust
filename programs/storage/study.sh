#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${ARDUINO_CORE:?set ARDUINO_CORE to Arduino ESP32 3.2.1}"
echo "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76  programs/frozen.json" | sha256sum -c -
export LEAN_PATH="$PWD/build/storage"
mkdir -p "$LEAN_PATH"
for split in dev held; do
  python programs/storage/prepare.py "$split"
  python programs/storage/study.py "$split"
  cp build/storage/states.json "build/storage/$split.json"
done
for stem in programs/Segments programs/finite/Complete; do
  lean -o "$LEAN_PATH/${stem##*/}.olean" "$stem.lean"
done
python programs/storage/certify.py
diff -u programs/storage/certificates.json build/storage/certificates.json
for port in programs/storage/*.rt; do
  base=$(basename "$port" .rt)
  diff -u "$port" "build/storage/$base/program.rt"
done
