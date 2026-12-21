#!/usr/bin/env bash
# Run after installing the tools and supplying a clean, expendable upstream
# Rattle workspace with build/rattle. Keep the two upstream checkouts separate.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${RATTLE_WORKSPACE:?upstream rattle/ containing the pinned build/rattle}"
: "${PILOT_DEPS:?scratch directory for bootstrapped inputs}"
base=$(mktemp -d "${TMPDIR:-/tmp}/sensor-evidence.XXXXXXXX")
echo "Evidence directory: $base"
export SENSOR_OUT="$base/upstream" TMPDIR="$base/machine"
mkdir "$TMPDIR"
bash "$here/prove.sh"
C3_EXAMPLE=1 C3_PROBE=1 bash "$here/../antt-c3-caller/bootstrap-linux.sh"
python3 -B "$here/combine.py" "$SENSOR_OUT/producer" "$TMPDIR"/weighted-c3-* "$base/combined.json"
ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 python3 -B "$here/certify.py" --run "$TMPDIR"/weighted-c3-* > "$base/application.json"
