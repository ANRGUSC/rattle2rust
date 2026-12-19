#!/usr/bin/env bash
# Run at the repository root. No SDK, QEMU or network access is required.
set -euo pipefail
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
python programs/button.py >"$out/actual"
diff -u programs/Button.lean "$out/actual"
for file in c3/Stateful c3/History c3/Preemption c3/Outputs c3/Persistence programs/Exec programs/Compile programs/Concurrent programs/Network programs/Progress programs/Segments programs/Closure programs/Trace programs/Button programs/Negative programs/Bridge programs/Restart programs/Periodic; do
  lean -s 262144 -o "$out/${file##*/}.olean" "$file.lean"
done
