#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
echo "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76  programs/frozen.json" | sha256sum -c -
export LEAN_PATH="$PWD/build/io"
python programs/pulses/study.py
for src in programs/pulses/*.rt; do
    diff -u "$src" "build/pulses/$(basename "$src" .rt)/program.rt"
done
python programs/pulses/proofs.py
diff -u programs/pulses/results.json build/pulses/results.json
lean programs/pulses/Durations.lean
