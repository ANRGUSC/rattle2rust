#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
python programs/rtos/emit.py | diff -u programs/rtos/Source.lean -
bash programs/rtos/replay.sh
