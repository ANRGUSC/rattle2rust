#!/usr/bin/env bash
# Requires the linked and observed images from programs/image/study.sh.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_PATH="$PWD/build/imgproof"
lean -o "$LEAN_PATH/Dispatch.olean" programs/aot/Dispatch.lean
python programs/aot/prove.py
for split in dev held; do
  python programs/aot/run.py "$split"
  python programs/aot/machine.py "$split"
  python programs/aot/machine.py "$split" --target rv32imc
  python programs/aot/c3.py "$split"
done
python programs/aot/verify.py
python programs/aot/audit.py
python programs/aot/records.py
