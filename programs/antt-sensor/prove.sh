#!/usr/bin/env bash
# Run the original producer in a disposable, pinned upstream checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${RATTLE_WORKSPACE:?set RATTLE_WORKSPACE to the upstream rattle/ directory}"
: "${SENSOR_OUT:?set SENSOR_OUT to an empty absolute output directory}"
mkdir -p "$SENSOR_OUT"
out=$(cd "$SENSOR_OUT" && pwd)
test -z "$(ls -A "$out")"
cd "$RATTLE_WORKSPACE"
test "$(git rev-parse HEAD)" = 3237c1496bb7566637d2bacf51c67d8c984d4e56
git diff --quiet HEAD -- .
echo 'f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0  build/rattle' | sha256sum -c -
pkg=examples/sample_integrator
mkdir "$pkg"
mkdir "$pkg/src" "$pkg/proofs"
cp "$here/proofs/Lib.antt" "$pkg/proofs/"
cp "$pkg/proofs/Lib.antt" "$out/"
cp "$here/BUILD.bazel" "$out/"
cp "$here/BUILD.bazel" "$pkg/"
cp "$here/src/lib.rt" "$pkg/src/"
cp "$pkg/src/lib.rt" "$out/"
# Use the default proof-bearing target. A code-only output group would skip proofs.
bazel build --jobs=1 --nokeep_going --verbose_failures "//$pkg:sample_integrator" 2>&1 | tee "$out/build.log"
cmp "$here/src/lib.rt" "$pkg/src/lib.rt"
for suffix in contracts theorem typing; do
  src="bazel-bin/$pkg/sample_integrator.$suffix"
  test -s "$src"
  cp -L "$src" "$out/"
done
(cd "$out" && sha256sum lib.rt Lib.antt BUILD.bazel sample_integrator.{contracts,theorem,typing} | tee SHA256SUMS)
python3 -B "$here/producer.py" --workspace "$RATTLE_WORKSPACE" --out "$out/producer" --checked
python3 -B "$here/producer.py" --verify "$out/producer" --checked
