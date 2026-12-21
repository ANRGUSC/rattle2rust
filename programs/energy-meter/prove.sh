#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${RATTLE_WORKSPACE:?expected disposable upstream rattle workspace}"
test "$(git rev-parse HEAD)" = 3237c1496bb7566637d2bacf51c67d8c984d4e56
git diff --quiet HEAD -- .
echo 'f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0  build/rattle' | sha256sum -c -
mkdir "${METER_OUT:?expected fresh output}"
pkg=examples/certified_energy
mkdir "$pkg" "$pkg/src" "$pkg/proofs"
cp "$here/meter.rt" "$pkg/src/lib.rt"
cp "$here/proofs/Lib.antt" "$pkg/proofs/"
cp "$here/BUILD.bazel" "$pkg/"
cp "$here/meter.rt" "$METER_OUT/lib.rt"
bazel build --jobs=1 --nokeep_going --verbose_failures "//$pkg:energy_meter" 2>&1 | tee "$METER_OUT/build.log"
cmp "$pkg/src/lib.rt" "$METER_OUT/lib.rt"
for stage in contracts theorem typing; do
    f="bazel-bin/$pkg/energy_meter.$stage"
    test -s "$f"
    cp -L "$f" "$METER_OUT/"
done
(cd "$METER_OUT"; sha256sum lib.rt energy_meter.* | tee SHA256SUMS)
