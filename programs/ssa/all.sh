#!/usr/bin/env bash
# Replay the full frozen study, including the C3 firmware comparison.
set -euo pipefail
cd "$(dirname "$0")/../.."
bash programs/ssa/study.sh dev held
bash programs/ssa/control.sh
bash programs/ssa/retry.sh
for split in dev held; do
    python3 programs/ssa/board.py "$split"
    diff -u "programs/ssa/$split-c3.json" "build/ssa/$split-c3.json"
done
python3 -m unittest discover -s tests -p test_ssa.py
