#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_PATH=$PWD/build/ssa
python3 programs/ssa/control.py
lean -o build/ssa/Control.olean programs/ssa/Control.lean
lean -s 65536 -o build/ssa/Campaign.olean build/ssa/Campaign.lean
